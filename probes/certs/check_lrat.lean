/-
check_lrat.lean

Checks an LRAT refutation of a DIMACS CNF with the LRAT checker of the Lean 4
standard library, `Std.Tactic.BVDecide.LRAT.check`.  That checker comes with the
machine-checked soundness theorem

  Std.Tactic.BVDecide.LRAT.check_sound :
    check lratProof cnf → cnf.Unsat

so the only unverified parts of this script are the DIMACS reader below and the
LRAT parser and proof trimmer of the Lean distribution.  The LRAT parser and the
trimmer do not have to be trusted: whatever they return is handed to `check`
together with the formula.  The DIMACS reader has to be trusted to return the
clauses of the file; it prints the clause count, the literal count and a
checksum of the integer tokens so that the caller can compare them with values
computed independently from the same file.

Usage:  lean --run check_lrat.lean FILE.cnf FILE.lrat
Exit status: 0 = verified, 1 = not verified, 2 = usage or input error.
-/
import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser
import Lean.Meta.Tactic.BVDecide.LRAT.Trim

open Std.Sat
open Std.Tactic.BVDecide

structure Dimacs where
  cnf : CNF Nat
  declVars : Nat
  declClauses : Nat
  maxVar : Nat
  numClauses : Nat
  numLits : Nat
  checksum : Nat

/--
Byte-level DIMACS reader.  DIMACS variable `v` becomes atom `v - 1`, a positive
literal gets polarity `true`; this is the convention of `LRAT.check`.  Clause
`k` of the file (counted from 1) is stored at position `k - 1`, so it gets the
LRAT identifier `k`.

Checksum: `h := (31 * h + 2 * |t| + [t < 0]) mod (2^61 - 1)` over the integer
tokens `t` of the clause lines, in file order, the terminating zeros included.
-/
def readDimacs (b : ByteArray) : Except String Dimacs := Id.run do
  let mut cnf : CNF Nat := CNF.empty
  let mut cur : CNF.Clause Nat := CNF.Clause.empty
  let mut curLen : Nat := 0
  -- mode 0: clause tokens, 1: comment line, 2: the `p cnf V C` line
  let mut mode : Nat := 0
  let mut lineStart : Bool := true
  let mut inNum : Bool := false
  let mut neg : Bool := false
  let mut val : Nat := 0
  let mut hdr : Array Nat := #[]
  let mut maxVar : Nat := 0
  let mut nLits : Nat := 0
  let mut nClauses : Nat := 0
  let mut chk : Nat := 0
  for i in [0:b.size + 1] do
    -- one virtual newline after the last byte
    let c : UInt8 := if i < b.size then b.get! i else 10
    if mode == 1 then
      if c == 10 then
        mode := 0
        lineStart := true
      continue
    if mode == 0 && lineStart && c == 99 then
      mode := 1
      continue
    if mode == 0 && lineStart && c == 112 then
      mode := 2
      lineStart := false
      continue
    if c >= 48 && c <= 57 then
      inNum := true
      val := val * 10 + (c.toNat - 48)
      lineStart := false
    else if c == 45 then
      if inNum || neg || mode != 0 then
        return .error s!"misplaced '-' at byte {i}"
      neg := true
      lineStart := false
    else
      if inNum then
        if mode == 2 then
          hdr := hdr.push val
        else
          chk := (chk * 31 + 2 * val + (if neg then 1 else 0)) % 2305843009213693951
          if val == 0 then
            if neg then
              return .error s!"'-0' at byte {i}"
            cnf := cnf.add cur
            cur := CNF.Clause.empty
            curLen := 0
            nClauses := nClauses + 1
          else
            cur := cur.add (val - 1) (!neg)
            curLen := curLen + 1
            nLits := nLits + 1
            if val > maxVar then
              maxVar := val
        inNum := false
        neg := false
        val := 0
      else if neg then
        return .error s!"dangling '-' at byte {i}"
      if c == 10 then
        if mode == 2 then
          mode := 0
        lineStart := true
      else if c == 32 || c == 9 || c == 13 then
        pure ()
      else if mode == 0 then
        return .error s!"unexpected byte {c} at offset {i}"
  if curLen != 0 then
    return .error "the last clause is not terminated by 0"
  if hdr.size != 2 then
    return .error "missing or malformed 'p cnf' line"
  if hdr[1]! != nClauses then
    return .error s!"the header declares {hdr[1]!} clauses, the file has {nClauses}"
  if maxVar > hdr[0]! then
    return .error s!"variable {maxVar} exceeds the declared count {hdr[0]!}"
  return .ok { cnf := cnf, declVars := hdr[0]!, declClauses := hdr[1]!, maxVar := maxVar,
               numClauses := nClauses, numLits := nLits, checksum := chk }

def countRat (p : Array LRAT.IntAction) : Nat :=
  p.foldl (fun n a => match a with
    | .addRat .. => n + 1
    | _ => n) 0

def main (args : List String) : IO UInt32 := do
  match args with
  | [cnfPath, lratPath] =>
    let t0 ← IO.monoMsNow
    let bytes ← IO.FS.readBinFile cnfPath
    match readDimacs bytes with
    | .error e =>
      IO.eprintln s!"error: {cnfPath}: {e}"
      return 2
    | .ok d =>
      IO.println s!"c cnf declared_vars={d.declVars} max_var={d.maxVar} clauses={d.numClauses} literals={d.numLits} checksum={d.checksum}"
      let proof ← LRAT.loadLRATProof lratPath
      let t1 ← IO.monoMsNow
      IO.println s!"c lrat steps={proof.size} rat_steps={countRat proof} read_ms={t1 - t0}"
      match Lean.Meta.Tactic.BVDecide.LRAT.trim proof with
      | .error e =>
        IO.println s!"c trim failed: {e}"
        IO.println "s NOT VERIFIED"
        return 1
      | .ok trimmed =>
        let t2 ← IO.monoMsNow
        IO.println s!"c trimmed steps={trimmed.size} rat_steps={countRat trimmed} trim_ms={t2 - t1}"
        let ok ← pure (LRAT.check trimmed d.cnf)
        let t3 ← IO.monoMsNow
        IO.println s!"c check_ms={t3 - t2}"
        if ok then
          IO.println "s VERIFIED"
          return 0
        else
          IO.println "s NOT VERIFIED"
          return 1
  | _ =>
    IO.eprintln "usage: lean --run check_lrat.lean FILE.cnf FILE.lrat"
    return 2

#!/usr/bin/env python3
"""Emit the witness modules of lean-counterexample from witness JSON files.

Each generated Lean file proves, for one witness, that the system is valid in
the sense of TokenRing.IsValidSelfStabilizingSystem, and that some list of
alphabet sizes of that length admits a valid system with that product
(∃ ms, ms.length = n ∧ HasValidSystem ms ∧ listProd ms = P).  For a witness on
n >= 9 sites with product below 4 * 3^(n-2) it also proves that
TokenRing.ClaimedLowerBound is false.  Every piece of data in the Lean file
(cycle, movers, rule table, rank table) is produced here from the witness;
nothing is typed by hand.  The proof text is a fixed template, instantiated
for the number of sites.

Before writing, the script re-checks the witness with sat_valid_system.verify
and then evaluates, in Python, the same finite checks that the Lean file
states (with the same conventions and defaults), so a Lean failure points at
the proof text and not at the data.

  gen_lean_counterexample.py
      regenerate lean-counterexample/TokenRing/N9Counterexample.lean and
      N10Counterexample.lean from witnesses/, byte for byte
  gen_lean_counterexample.py --upper-bounds
      regenerate the modules listed in UPPER_BOUND_MODULES (Small3.lean, ...,
      StripClb10.lean), the summary modules UpperBounds*.lean, the challenge
      module Challenge.lean and lean-counterexample/comparator.json, byte for byte
  gen_lean_counterexample.py [--upper-bounds] --out-dir DIR
      the same files, written to DIR/TokenRing/ and DIR/comparator.json
      instead of lean-counterexample/ (to compare with the stored files)
  gen_lean_counterexample.py --witness W.json --out F.lean [--tag T] [--namespace NS]
      one witness; the names in the file end in T (default: number of sites)
      and live in the namespace TokenRing.NS (default: N<T>)
  gen_lean_counterexample.py --witness W.json --out F.lean --big native --prefix 0
      debugging variant: the pass over all configurations by native_decide
      (seconds instead of minutes; adds the axioms Lean.ofReduceBool and
      Lean.trustCompiler)

With the defaults all finite checks run in the Lean kernel on one thread.  The
measured times are in lean-counterexample/README.md.  All paths above are
relative to the repository root; the script finds the root from its own
location and runs from any directory.  The generated files name the generator
`satlab/gen_lean_counterexample.py`; it is this file, probes/satlab/.
"""
import argparse
import itertools
import json
import os
import sys

sys.dont_write_bytecode = True  # importing the sibling modules must not leave .pyc files
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import sat_valid_system as S  # noqa: E402
import seeded_insert as SI  # noqa: E402

ROOT = os.path.normpath(os.path.join(HERE, "..", ".."))  # the repository root
WITNESS_DIR = os.path.join(ROOT, "witnesses")
LEAN_DIR = os.path.join(ROOT, "lean-counterexample", "TokenRing")
DEFAULT_WITNESSES = ["witness_n9_p7776.json", "witness_n10_p23328.json"]

# The upper-bound modules: (witness file, module, kind).  The module name is
# also the namespace inside TokenRing.  make_upper_bound_witnesses.py writes
# the witness files.  The kinds "cup2" and "clb" are the two rules on the
# ternary strip (2, 3, ..., 3, 2).
UPPER_BOUND_MODULES = (
    [("witness_n3_p8.json", "Small3", "small"),
     ("witness_n4_p24.json", "Small4", "small"),
     ("witness_n4_p32.json", "Small4P32", "small"),
     ("witness_n5_p96.json", "Absorber5", "absorber"),
     ("witness_n6_p288.json", "Absorber6", "absorber"),
     ("witness_n7_p864.json", "Absorber7", "absorber"),
     ("witness_n8_p2592.json", "Absorber8", "absorber")]
    + [("strip_cup2_n%d.json" % n, "StripCup2_%d" % n, "cup2") for n in range(4, 11)]
    + [("strip_clb_n%d.json" % n, "StripClb%d" % n, "clb") for n in range(5, 11)])
# The counterexample modules, for the summary: (witness file, module, namespace).
COUNTEREXAMPLE_MODULES = [("witness_n9_p7776.json", "N9Counterexample", "N9"),
                          ("witness_n10_p23328.json", "N10Counterexample", "N10")]

TACTIC = {"kernel": "decide +kernel", "native": "native_decide"}
LEAF_MAX = 64  # configurations per theorem of the pass, with the default --prefix


# ---------------------------------------------------------------- Lean mirror

def getD(l, i, d):
    return l[i] if 0 <= i < len(l) else d


def triple_at(n, c, a):
    """GoodCycle.tripleAt."""
    if n == 0:
        return []
    return [getD(c, (a + n - 1) % n, 0), getD(c, a, 0), getD(c, (a + 1) % n, 0)]


def det(tbl, i, ctx):
    """The generated rule: table lookup, default "keep x" outside the table."""
    if len(ctx) != 3:
        return 0
    a, x, b = ctx
    return getD(getD(getD(getD(tbl, i, []), a, []), x, []), b, x)


def privileged(n, tbl, c):
    """privilegedSites."""
    return [i for i in range(n) if det(tbl, i, triple_at(n, c, i)) != getD(c, i, 0)]


def apply_det(n, tbl, c, i):
    """applyDet (for i < n)."""
    c2 = list(c)
    c2[i] = det(tbl, i, triple_at(n, c, i))
    return c2


def diff_sites(n, c, c2):
    return [i for i in range(n) if getD(c, i, 0) != getD(c2, i, 0)]


# ---------------------------------------------------------------- data

def load(path):
    with open(path) as f:
        d = json.load(f)
    ms = tuple(d["ms"])
    rules = {}
    for i, t in enumerate(d["rules"]):
        for k, y in t.items():
            a, x, b = (int(v) for v in k.split(","))
            rules[(i, a, x, b)] = y
    return d, ms, rules


def build(d, ms, rules):
    n = len(ms)
    P = 1
    for m in ms:
        P *= m
    ok, msg, L = S.verify(ms, rules)
    assert ok, msg
    assert L == d["cycle_length"], (L, d["cycle_length"])
    assert P == d["product"], (P, d["product"])

    # Rule table tbl[i][a][x][b]; it must be total on in-range triples.
    keys = {(i, a, x, b) for i in range(n) for a in range(ms[i - 1])
            for x in range(ms[i]) for b in range(ms[(i + 1) % n])}
    assert keys == set(rules), "rule table is not exactly the in-range triples"
    tbl = [[[[rules[(i, a, x, b)] for b in range(ms[(i + 1) % n])]
             for x in range(ms[i])] for a in range(ms[i - 1])] for i in range(n)]
    assert all(0 <= y < ms[i] for (i, _, _, _), y in rules.items()), "output out of range"

    # Good cycle, rotated to start at the configuration recorded in the witness.
    cyc = SI.cycle(ms, rules)
    start = tuple(d["cycle_start"])
    at = [k for k, (c, _, _) in enumerate(cyc) if c == start]
    assert len(at) == 1, "cycle_start is not on the cycle"
    cyc = cyc[at[0]:] + cyc[:at[0]]
    configs = [list(c) for c, _, _ in cyc]
    movers = [m for _, m, _ in cyc]
    assert len(configs) == L

    # ---- the cycle-only checks, as stated in Lean
    assert L > 0 and n > 0 and len(movers) == L
    assert all(len(c) == n for c in configs)
    for t in range(L):
        c, c2, m = configs[t], configs[(t + 1) % L], movers[t]
        assert m < n and diff_sites(n, c, c2) == [m]                      # WellFormed
        assert det(tbl, m, triple_at(n, c, m)) == getD(c2, m, 0)          # DetExtendsCycle
        assert apply_det(n, tbl, c, m) in configs                         # Closure
    assert all(c[i] < ms[i] for c in configs for i in range(n))           # goodCycleForMs
    assert all(len(privileged(n, tbl, c)) == 1 for c in configs)          # MEAtGood
    assert all(i in movers for i in range(n))                             # Fairness

    # ---- RuleInRange via the table; amax bounds every alphabet size
    amax = max(ms)
    assert all(det(tbl, i, [a, x, b]) < ms[i] for i in range(n) for a in range(amax)
               for x in range(ms[i]) for b in range(amax))

    # ---- rank: H - (longest path that stays off the cycle); cycle gets H + 1
    allc = [tuple(c) for c in itertools.product(*[range(m) for m in ms])]
    assert len(allc) == P
    good = {tuple(c) for c in configs}
    succ = {c: [tuple(apply_det(n, tbl, c, i)) for i in privileged(n, tbl, c)]
            for c in allc}
    assert all(succ[c] for c in allc), "sink"
    assert all(s in succ for c in allc for s in succ[c]), "successor out of range"
    h, on_stack = {}, set()
    sys.setrecursionlimit(max(10000, 4 * P))

    def longest(c):
        if c in h:
            return h[c]
        assert c not in on_stack, "cycle off the good cycle"
        on_stack.add(c)
        best = 0
        for s in succ[c]:
            if s not in good:
                best = max(best, 1 + longest(s))
        on_stack.discard(c)
        h[c] = best
        return best

    bad = [c for c in allc if c not in good]
    for c in bad:
        longest(c)
    H = max(h.values(), default=0)  # default: no configuration off the cycle
    big = H + 1
    rank = {c: (big if c in good else H - h[c]) for c in allc}

    # ---- stepChk, as stated in Lean
    def step_chk(c):
        ps = privileged(n, tbl, c)
        if not ps:
            return False
        if rank[c] == big and list(c) in configs:
            return True
        return all(rank[c] < rank[tuple(apply_det(n, tbl, c, i))] for i in ps)

    assert all(step_chk(c) for c in allc)
    assert all((rank[c] == big) == (c in good) for c in allc)

    stats = {
        "n": n, "P": P, "L": L, "H": H, "amax": amax,
        "edges": sum(len(succ[c]) for c in allc),
        "bad_edges": sum(1 for c in bad for s in succ[c] if s not in good),
    }
    return configs, movers, tbl, rank, big, stats


def split_depth(ms, limit):
    """Smallest number of leading sites to fix so that at most `limit`
    configurations remain."""
    rem = 1
    for m in ms:
        rem *= m
    d = 0
    while rem > limit and d < len(ms) - 1:
        rem //= ms[d]
        d += 1
    return d


# ---------------------------------------------------------------- emission

def lean_list(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"


def emit_tbl(ms, tbl):
    n = len(ms)
    out = []
    for i in range(n):
        rows = ["[" + ", ".join(lean_list(tbl[i][a][x]) for x in range(ms[i])) + "]"
                for a in range(ms[i - 1])]
        out.append("  -- site %d: a < %d, x < %d, b < %d"
                   % (i, ms[i - 1], ms[i], ms[(i + 1) % n]))
        out.append("  [" + ",\n   ".join(rows) + "]" + ("," if i < n - 1 else ""))
    return "\n".join(out)


RANK_PIECE_MAX = 2000  # entries per rank-table definition
RANK_LINE_MAX = 200    # entries per line of a rank-table definition


def emit_rank_defs(ms, rank, H):
    """The rank table `rkTbl`, a list nested once per site.  A table with more
    than RANK_PIECE_MAX entries is cut by the values of the leading sites into
    separate definitions; Lean's compiler runs out of recursion depth on a
    single literal with 23328 entries."""
    n = len(ms)
    d = split_depth(ms, RANK_PIECE_MAX)
    brk = split_depth(ms, RANK_LINE_MAX)

    def lit(prefix):
        k = len(prefix)
        if k == n:
            return str(rank[tuple(prefix)])
        kids = [lit(prefix + [v]) for v in range(ms[k])]
        return "[" + (",\n" if k < brk else ", ").join(kids) + "]"

    def piece(prefix):
        return "rkTbl" + "".join("_%d" % v for v in prefix)

    def top(prefix):
        k = len(prefix)
        if k == d:
            return piece(prefix)
        return "[" + ", ".join(top(prefix + [v]) for v in range(ms[k])) + "]"

    doc = ("/-- Rank table, indexed by the site values.  For a configuration off the cycle\n"
           "    the entry is `%d` minus the length of the longest path that starts there\n"
           "    and stays off the cycle; `%d` is the maximum of these lengths. -/" % (H, H))
    if d == 0:
        return "%s\ndef rkTbl : %s :=\n  %s" % (doc, rank_type(n), lit([]))
    out = []
    for prefix in itertools.product(*[range(m) for m in ms[:d]]):
        out.append("/-- The part of the rank table with values %s at the first %d sites. -/\n"
                   "def %s : %s :=\n  %s\n"
                   % (lean_list(prefix), d, piece(prefix), rank_type(n - d),
                      lit(list(prefix))))
    out.append("%s\ndef rkTbl : %s :=\n  %s" % (doc, rank_type(n), top([])))
    return "\n".join(out)


def rank_type(n):
    return "List (" * (n - 1) + "List Nat" + ")" * (n - 1)


def rank_pattern(n):
    return "[" + ", ".join("a%d" % k for k in range(n)) + "]"


def rank_body(n):
    e = "rkTbl"
    for k in range(n - 1):
        e = "(%s.getD a%d [])" % (e, k)
    return "%s.getD a%d 0" % (e, n - 1)


def split_lemma(m):
    """enumerateConfigs_all_cons for a first site with m values, one
    hypothesis per value."""
    hyps = "\n".join(
        "    (h%d : (enumerateConfigs rest).all (fun t => p (%d :: t)) = true)" % (v, v)
        for v in range(m))
    lines = [
        "theorem split%d (rest : List Nat) (p : List Nat → Bool)" % m,
        hyps + " :",
        "    (enumerateConfigs (%d :: rest)).all p = true := by" % m,
        "  apply enumerateConfigs_all_cons",
        "  intro v hv",
        "  have hcases : %s := by omega" % " ∨ ".join("v = %d" % v for v in range(m)),
        "  rcases hcases with %s" % " | ".join(["rfl"] * m),
    ]
    lines += ["  · exact h%d" % v for v in range(m)]
    return "\n".join(lines) + "\n"


def emit_pass(ms, depth):
    """The pass over all configurations.  With depth > 0 it is split by the
    values of the first `depth` sites: one theorem per value combination, and
    `pass_ok` assembles them with the split lemmas."""
    stmt = "(enumerateConfigs ms@@T@@).all stepChk = true"
    if depth <= 0:
        return "theorem pass_ok : %s := by big_check" % stmt

    def name(prefix):
        return "pass_" + "_".join(str(v) for v in prefix)

    def pred(prefix):
        if not prefix:
            return "stepChk"
        return "(fun t => stepChk (%s :: t))" % " :: ".join(str(v) for v in prefix)

    def term(prefix, pad):
        k = len(prefix)
        if k == depth:
            return name(prefix)
        kids = [term(prefix + (v,), pad + "  ") for v in range(ms[k])]
        return "(split%d %s %s\n%s  %s)" % (
            ms[k], lean_list(ms[k + 1:]), pred(prefix), pad,
            ("\n" + pad + "  ").join(kids))

    out = [split_lemma(m) for m in sorted(set(ms[:depth]))]
    rest = lean_list(ms[depth:])
    for prefix in itertools.product(*[range(m) for m in ms[:depth]]):
        out.append("theorem %s :\n    (enumerateConfigs %s).all %s = true := by big_check"
                   % (name(prefix), rest, pred(prefix)))
    out.append("\ntheorem pass_ok : %s :=\n  %s" % (stmt, term((), "  ")))
    return "\n".join(out)


# The parts of the template that depend on whether the witness refutes
# ClaimedLowerBound (n >= 9 and product below 4 * 3^(n-2)).
INTRO_REFUTES = '''\
  A valid self-stabilizing system on `n = @@N@@` sites that refutes
  `ClaimedLowerBound`, the lower bound `listProd ms ≥ 4 * 3 ^ (n - 2)` for
  `n ≥ 9`.

  Alphabet sizes `ms@@T@@ = @@MS@@`, product @@PRODUCT@@ < @@BOUND@@ = 4 * 3 ^ @@NM2@@.'''

INTRO_VALID = '''\
  A valid self-stabilizing system on `n = @@N@@` sites.

  Alphabet sizes `ms@@T@@ = @@MS@@`, product @@PRODUCT@@@@RELATION@@.'''

STATEMENT_REFUTES = '''
    * `claimedLowerBound_false : ¬ ClaimedLowerBound`'''

THEOREM_REFUTES = '''
/-- The lower bound claimed in paper2 fails at `n = @@N@@`:
    `listProd ms@@T@@ = @@PRODUCT@@ < @@BOUND@@ = 4 * 3 ^ (@@N@@ - 2)`. -/
theorem claimedLowerBound_false : ¬ ClaimedLowerBound := by
  intro h
  unfold ClaimedLowerBound at h
  have h1 : listProd ms@@T@@ ≥ 4 * 3 ^ (@@N@@ - 2) :=
    h @@N@@ (by decide) ms@@T@@ ms@@T@@_length hasValidSystem_ms@@T@@
  exact absurd h1 (by decide)
'''

TEMPLATE = r'''/-
  TokenRing.@@MODULE@@

@@INTRO@@
  Good cycle of length @@L@@.

  Main statements:
    * `n@@T@@_valid : IsValidSelfStabilizingSystem gc@@T@@ ms@@T@@ det@@T@@`
    * `M@@T@@_le_@@PRODUCT@@ :
        ∃ ms, ms.length = @@N@@ ∧ HasValidSystem ms ∧ listProd ms = @@PRODUCT@@`@@STATEMENT_REFUTES@@

  GENERATED FILE.  Data source: `@@SRC@@`.
  Generator: `satlab/gen_lean_counterexample.py` (@@OPTIONS@@).
  Do not edit by hand; change the generator and run it again.

  Shape of the proof.
    * `det@@T@@` is a total `DetFn @@N@@` given by lookup in `tbl@@T@@`.  Outside the
      table it returns the current value of the site.  The predicates only
      evaluate the rule on triples of valid configurations, which are all in
      the table.
    * `WellFormed`, `goodCycleForMs`, `DetExtendsCycle`, `MEAtGood`, `Closure`
      and `Fairness` mention only the cycle; each is a Bool check over the
      @@L@@ cycle configurations.
    * `RuleInRange` follows from a check of the rule table.
    * `Liveness` and `Convergence` use one pass over all @@PRODUCT@@ valid
      configurations (`enumerateConfigs ms@@T@@`, complete by
      `mem_enumerateConfigs_of_valid`).  The pass checks that some site is
      privileged, and that from a configuration off the cycle every move
      strictly increases the rank `rk@@T@@`.  Since `BadStep y x` means that `y`
      moves to `x`, this gives `rk@@T@@ y < rk@@T@@ x`, and `Acc` follows by
      induction on a bound for the rank.
    * Finite checks: the cycle and table checks use `@@SMALL@@`; the pass
      over all configurations uses `@@BIG@@`@@CHUNKNOTE@@.
-/

import TokenRing.Model

-- Check this file on one thread.  By default (`Elab.async true`) Lean runs the
-- proofs of the theorems below in parallel on all cores, and every running
-- kernel check holds its own reduction caches.
set_option Elab.async false

namespace TokenRing
namespace @@NAMESPACE@@

-- Checks over the cycle configurations and over the rule table.
local macro "small_check" : tactic => `(tactic| @@SMALL@@)
-- The pass over all configurations.
local macro "big_check" : tactic => `(tactic| @@BIG@@)

-- `decide (x ∈ l)` takes a proof of `LawfulBEq`.  The proof that Lean 4.36
-- finds for `Nat` (`Std.LawfulBEqOrd.lawfulBEq` with `Nat.instLawfulEqOrd`)
-- depends on `Classical.choice`.  The two instances below are proved from
-- `DecidableEq` and take precedence, so that the checks of this file depend
-- on `propext` and `Quot.sound` only.
local instance (priority := high) lawfulBEqNat : LawfulBEq Nat where
  eq_of_beq := of_decide_eq_true
  rfl := of_decide_eq_self_eq_true _
local instance (priority := high) lawfulBEqListNat : LawfulBEq (List Nat) :=
  List.instLawfulBEq

/-! ## Data (generated from the witness file) -/

/-- Alphabet sizes; the product is @@PRODUCT@@. -/
def ms@@T@@ : List Nat := @@MS@@

/-- The @@L@@ configurations of the good cycle, in cycle order. -/
def cyc@@T@@ : List (List Nat) := [
@@CYC@@
]

/-- `mov@@T@@[t]` is the site that moves between `cyc@@T@@[t]` and `cyc@@T@@[t + 1]`. -/
def mov@@T@@ : List Nat :=
  @@MOV@@

/-- The good cycle. -/
def gc@@T@@ : GoodCycle := { configs := cyc@@T@@, movers := mov@@T@@, n := @@N@@ }

/-- Rule table: `tbl@@T@@[i][a][x][b]` is the new value of site `i` when site
    `i - 1` holds `a`, site `i` holds `x` and site `i + 1` holds `b`
    (indices mod @@N@@).  Site `i` is privileged iff the entry differs from `x`. -/
def tbl@@T@@ : List (List (List (List Nat))) := [
@@TBL@@
]

/-- The rule.  On triples outside the table it keeps the current value `x`. -/
def det@@T@@ : DetFn @@N@@ := fun i ctx =>
  match ctx with
  | [a, x, b] => (((tbl@@T@@.getD i []).getD a []).getD x []).getD b x
  | _ => 0

/-- Rank of the cycle configurations.  It exceeds the rank of every
    configuration off the cycle. -/
def rkBig : Nat := @@RKBIG@@

@@RKDEFS@@

/-- Rank of a configuration. -/
def rk@@T@@ (c : List Nat) : Nat :=
  match c with
  | @@RKPAT@@ =>
    @@RKBODY@@
  | _ => 0

/-! ## Checks over the cycle and the rule table -/

theorem wf_ok : gc@@T@@.WellFormed = true := by small_check

theorem good_ok :
    gc@@T@@.configs.all (fun c =>
      (List.range @@N@@).all (fun i => decide (c.getD i 0 < ms@@T@@.getD i 0))) = true := by
  small_check

theorem detExt_ok :
    (List.range gc@@T@@.configs.length).all (fun t =>
      decide (det@@T@@ (gc@@T@@.movers.getD t 0)
          (GoodCycle.tripleAt gc@@T@@.n (gc@@T@@.configs.getD t []) (gc@@T@@.movers.getD t 0)) =
        (gc@@T@@.configs.getD ((t + 1) % gc@@T@@.configs.length) []).getD
          (gc@@T@@.movers.getD t 0) 0)) = true := by
  small_check

theorem me_ok :
    gc@@T@@.configs.all (fun c =>
      decide ((privilegedSites gc@@T@@.n det@@T@@ c).length = 1)) = true := by
  small_check

theorem closure_ok :
    (List.range gc@@T@@.configs.length).all (fun t =>
      decide (applyDet gc@@T@@.n det@@T@@ (gc@@T@@.configs.getD t []) (gc@@T@@.movers.getD t 0) ∈
        gc@@T@@.configs)) = true := by
  small_check

theorem fair_ok :
    (List.range gc@@T@@.n).all (fun i => decide (i ∈ gc@@T@@.movers)) = true := by
  small_check

theorem msLe_ok :
    (List.range @@N@@).all (fun j => decide (ms@@T@@.getD j 0 ≤ @@AMAX@@)) = true := by
  small_check

theorem tblRange_ok :
    (List.range @@N@@).all (fun i => (List.range @@AMAX@@).all (fun a =>
      (List.range (ms@@T@@.getD i 0)).all (fun x => (List.range @@AMAX@@).all (fun b =>
        decide (det@@T@@ i [a, x, b] < ms@@T@@.getD i 0))))) = true := by
  small_check

/-! ## The pass over all configurations -/

/-- Per-configuration check: some site is privileged, and either the
    configuration is on the cycle or every move from it strictly increases the
    rank. -/
def stepChk (c : List Nat) : Bool :=
  decide (privilegedSites @@N@@ det@@T@@ c ≠ [] ∧
    ((rk@@T@@ c = rkBig ∧ c ∈ cyc@@T@@) ∨
      (privilegedSites @@N@@ det@@T@@ c).all
        (fun i => decide (rk@@T@@ c < rk@@T@@ (applyDet @@N@@ det@@T@@ c i))) = true))

theorem stepChk_spec {c : List Nat} (h : stepChk c = true) :
    privilegedSites @@N@@ det@@T@@ c ≠ [] ∧
    ((rk@@T@@ c = rkBig ∧ c ∈ cyc@@T@@) ∨
      (privilegedSites @@N@@ det@@T@@ c).all
        (fun i => decide (rk@@T@@ c < rk@@T@@ (applyDet @@N@@ det@@T@@ c i))) = true) := by
  unfold stepChk at h
  exact of_decide_eq_true h

@@PASS@@

/-! ## From the checks to the predicates -/

theorem ms@@T@@_length : ms@@T@@.length = @@N@@ := rfl

theorem ms@@T@@_prod : listProd ms@@T@@ = @@PRODUCT@@ := by decide

/-- Every valid configuration is in the enumeration. -/
theorem mem_enum {c : List Nat} (hc : IsValidConfig @@N@@ ms@@T@@ c) :
    c ∈ enumerateConfigs ms@@T@@ := by
  apply mem_enumerateConfigs_of_valid
  rw [ms@@T@@_length]
  exact hc

theorem good@@T@@ : goodCycleForMs gc@@T@@ ms@@T@@ := by
  unfold goodCycleForMs
  refine ⟨rfl, ?_⟩
  intro c hc i hi
  have h1 := List.all_eq_true.mp good_ok c hc
  exact of_decide_eq_true (List.all_eq_true.mp h1 i (List.mem_range.mpr hi))

theorem detExt@@T@@ : DetExtendsCycle gc@@T@@ det@@T@@ := by
  intro t ht
  show det@@T@@ (gc@@T@@.movers.getD t 0)
      (GoodCycle.tripleAt gc@@T@@.n (gc@@T@@.configs.getD t []) (gc@@T@@.movers.getD t 0)) =
    (gc@@T@@.configs.getD ((t + 1) % gc@@T@@.configs.length) []).getD (gc@@T@@.movers.getD t 0) 0
  exact of_decide_eq_true (List.all_eq_true.mp detExt_ok t (List.mem_range.mpr ht))

theorem liveness@@T@@ : Liveness gc@@T@@.n ms@@T@@ det@@T@@ := by
  intro c hc
  exact (stepChk_spec (List.all_eq_true.mp pass_ok c (mem_enum hc))).1

theorem meAtGood@@T@@ : MEAtGood gc@@T@@ det@@T@@ := by
  intro c hc
  exact of_decide_eq_true (List.all_eq_true.mp me_ok c hc)

theorem closure@@T@@ : Closure gc@@T@@ det@@T@@ := by
  intro t ht
  exact of_decide_eq_true (List.all_eq_true.mp closure_ok t (List.mem_range.mpr ht))

theorem fairness@@T@@ : Fairness gc@@T@@ := by
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp fair_ok i (List.mem_range.mpr hi))

/-- A step between two configurations off the cycle strictly increases the rank. -/
theorem rank_step {y x : List Nat} (h : BadStep gc@@T@@ ms@@T@@ det@@T@@ y x) :
    rk@@T@@ y < rk@@T@@ x := by
  obtain ⟨hy, _, hval, i, hi, hx, _⟩ := h
  have hs := (stepChk_spec (List.all_eq_true.mp pass_ok y (mem_enum hval))).2
  rcases hs with ⟨_, hmem⟩ | hall
  · exact absurd hmem hy
  · rw [hx]
    exact of_decide_eq_true (List.all_eq_true.mp hall i hi)

/-- `Acc (BadStep ..) x` asks for all `y` with `BadStep y x`, that is, all
    predecessors of `x`; these have smaller rank. -/
theorem acc_of_rank :
    ∀ (k : Nat) (x : List Nat), rk@@T@@ x < k → Acc (BadStep gc@@T@@ ms@@T@@ det@@T@@) x := by
  intro k
  induction k with
  | zero =>
    intro x hx
    exact absurd hx (Nat.not_lt_zero _)
  | succ k ih =>
    intro x hx
    refine Acc.intro x (fun y hyx => ih y ?_)
    have hlt : rk@@T@@ y < rk@@T@@ x := rank_step hyx
    omega

theorem convergence@@T@@ : Convergence gc@@T@@ ms@@T@@ det@@T@@ := by
  show WellFounded (BadStep gc@@T@@ ms@@T@@ det@@T@@)
  exact WellFounded.intro (fun x => acc_of_rank (rk@@T@@ x + 1) x (Nat.lt_succ_self _))

theorem ruleInRange@@T@@ : RuleInRange gc@@T@@.n ms@@T@@ det@@T@@ := by
  intro c hc i hi
  have hb : ∀ j, j < @@N@@ → c.getD j 0 < ms@@T@@.getD j 0 := hc.2
  have hi' : i < @@N@@ := hi
  have h1 : (i + @@N@@ - 1) % @@N@@ < @@N@@ := Nat.mod_lt _ (by decide)
  have h2 : (i + 1) % @@N@@ < @@N@@ := Nat.mod_lt _ (by decide)
  have hle : ∀ j, j < @@N@@ → ms@@T@@.getD j 0 ≤ @@AMAX@@ := fun j hj =>
    of_decide_eq_true (List.all_eq_true.mp msLe_ok j (List.mem_range.mpr hj))
  have ha : c.getD ((i + @@N@@ - 1) % @@N@@) 0 < @@AMAX@@ :=
    Nat.lt_of_lt_of_le (hb _ h1) (hle _ h1)
  have hx : c.getD i 0 < ms@@T@@.getD i 0 := hb i hi'
  have hr : c.getD ((i + 1) % @@N@@) 0 < @@AMAX@@ :=
    Nat.lt_of_lt_of_le (hb _ h2) (hle _ h2)
  have ht : GoodCycle.tripleAt @@N@@ c i =
      [c.getD ((i + @@N@@ - 1) % @@N@@) 0, c.getD i 0, c.getD ((i + 1) % @@N@@) 0] := rfl
  show det@@T@@ i (GoodCycle.tripleAt @@N@@ c i) < ms@@T@@.getD i 0
  rw [ht]
  have q1 := List.all_eq_true.mp tblRange_ok i (List.mem_range.mpr hi')
  have q2 := List.all_eq_true.mp q1 _ (List.mem_range.mpr ha)
  have q3 := List.all_eq_true.mp q2 _ (List.mem_range.mpr hx)
  have q4 := List.all_eq_true.mp q3 _ (List.mem_range.mpr hr)
  exact of_decide_eq_true q4

/-! ## @@HEADING@@ -/

/-- The witness is a valid self-stabilizing system. -/
theorem n@@T@@_valid : IsValidSelfStabilizingSystem gc@@T@@ ms@@T@@ det@@T@@ := by
  unfold IsValidSelfStabilizingSystem
  exact ⟨wf_ok, good@@T@@, detExt@@T@@, liveness@@T@@, meAtGood@@T@@, closure@@T@@,
    fairness@@T@@, convergence@@T@@, ruleInRange@@T@@⟩

theorem hasValidSystem_ms@@T@@ : HasValidSystem ms@@T@@ := by
  unfold HasValidSystem
  exact ⟨gc@@T@@, det@@T@@, n@@T@@_valid⟩

/-- `M_@@N@@ ≤ @@PRODUCT@@`: some valid system on @@N@@ sites has product @@PRODUCT@@. -/
theorem M@@T@@_le_@@PRODUCT@@ :
    ∃ ms : List Nat, ms.length = @@N@@ ∧ HasValidSystem ms ∧ listProd ms = @@PRODUCT@@ :=
  ⟨ms@@T@@, ms@@T@@_length, hasValidSystem_ms@@T@@, ms@@T@@_prod⟩
@@THEOREM_REFUTES@@
#print axioms n@@T@@_valid
#print axioms M@@T@@_le_@@PRODUCT@@@@AXIOMS_REFUTES@@

end @@NAMESPACE@@
end TokenRing
'''


def generate(src, out, tag, small, big, prefix, namespace=None):
    d, ms, rules = load(src)
    n = len(ms)
    configs, movers, tbl, rank, rk_big, st = build(d, ms, rules)
    bound = 4 * 3 ** (n - 2)
    # ClaimedLowerBound is a statement about n >= 9, so only a witness with
    # n >= 9 and product below the bound refutes it.
    refutes = n >= 9 and st["P"] < bound
    tag = tag or str(n)
    namespace = namespace or "N" + tag
    if prefix is None:
        prefix = split_depth(ms, LEAF_MAX)
    assert 0 <= prefix < n

    chunknote = ""
    if prefix > 0:
        count = 1
        for m in ms[:prefix]:
            count *= m
        chunknote = (",\n      split by the values of the first %d sites into %d theorems, "
                     "so that the\n      kernel releases its reduction caches between them"
                     % (prefix, count))
    rel = os.path.relpath(os.path.abspath(src), ROOT)
    if rel.startswith(".."):
        rel = os.path.basename(src)
    text = TEMPLATE
    for key, val in [
        ("@@INTRO@@", INTRO_REFUTES if refutes else INTRO_VALID),
        ("@@STATEMENT_REFUTES@@", STATEMENT_REFUTES if refutes else ""),
        ("@@THEOREM_REFUTES@@", THEOREM_REFUTES if refutes else ""),
        ("@@AXIOMS_REFUTES@@", "\n#print axioms claimedLowerBound_false" if refutes else ""),
        ("@@HEADING@@", "The counterexample" if refutes else "The system"),
        ("@@RELATION@@", " = 4 * 3 ^ %d" % (n - 2) if st["P"] == bound else ""),
        ("@@NAMESPACE@@", namespace),
        ("@@PASS@@", emit_pass(ms, prefix)),
        ("@@CYC@@", ",\n".join("  " + lean_list(c) for c in configs)),
        ("@@MOV@@", lean_list(movers)),
        ("@@TBL@@", emit_tbl(ms, tbl)),
        ("@@RKDEFS@@", emit_rank_defs(ms, rank, st["H"])),
        ("@@RKPAT@@", rank_pattern(n)),
        ("@@RKBODY@@", rank_body(n)),
        ("@@RKBIG@@", str(rk_big)),
        ("@@H@@", str(st["H"])),
        ("@@MS@@", lean_list(ms)),
        ("@@PRODUCT@@", str(st["P"])),
        ("@@BOUND@@", str(bound)),
        ("@@NM2@@", str(n - 2)),
        ("@@AMAX@@", str(st["amax"])),
        ("@@L@@", str(st["L"])),
        ("@@SRC@@", rel.replace(os.sep, "/")),
        ("@@MODULE@@", os.path.splitext(os.path.basename(out))[0]),
        ("@@OPTIONS@@", ("" if namespace == "N" + tag else "namespace %s, " % namespace)
         + "tag %s, small %s, big %s, prefix %d" % (tag, small, big, prefix)),
        ("@@CHUNKNOTE@@", chunknote),
        ("@@SMALL@@", TACTIC[small]),
        ("@@BIG@@", TACTIC[big]),
        ("@@N@@", str(n)),
        ("@@T@@", tag),
    ]:
        text = text.replace(key, val)
    assert "@@" not in text
    with open(out, "w", encoding="utf-8", newline="\n") as f:
        f.write(text)
    print("witness ok:", st)
    print("wrote", os.path.normpath(out), "(%d bytes)" % len(text.encode("utf-8")))


# ---------------------------------------------------------------- summary module

SUMMARY_HEAD = '''/-
  TokenRing.UpperBounds

  The valid systems of this project, collected as existence statements.  Each
  statement fixes the number of sites `n` and the product `P`:

      ∃ ms : List Nat, ms.length = n ∧ HasValidSystem ms ∧ listProd ms = P

  `HasValidSystem ms` is `∃ gc det, IsValidSelfStabilizingSystem gc ms det`
  (`TokenRing/Model.lean`).  That predicate contains `gc.n = ms.length`, so the
  system has `n` sites, and it contains `Liveness`.

    * `upper_bound_3`, ..., `upper_bound_10`: for each `n` the least product
      among the systems of this project (8, 24, 96, 288, 864, 2592, 7776,
      23328).  `upper_bounds` is their conjunction.
    * `strip_4`, ..., `strip_10`: the product `4 * 3 ^ (n - 2)`, from the CUP-2
      rule on the ternary strip `[2, 3, ..., 3, 2]`.  `strip_all` states them
      for all `n` with `4 ≤ n ≤ 10`; `strip_sizes_4`, ..., `strip_sizes_10`
      name the alphabet sizes.
    * `n4_product_32`: the system on `[2, 2, 2, 4]`.

  `TokenRing/UpperBoundsClb.lean` proves the statements `strip_5`, ...,
  `strip_10` a second time, from the CLB rule on the same alphabet sizes.

  Not formalised: the least product over all valid systems on `n` sites (M_n)
  and every lower bound on it.  A theorem here says that a valid system with
  the stated number of sites and product exists.  Each one is proved from the
  existence theorem of the imported module named in its comment.

  GENERATED FILE.  Generator: `satlab/gen_lean_counterexample.py --upper-bounds`.
  Do not edit by hand; change the generator and run it again.
-/
'''

CHALLENGE_HEAD = '''/-
  TokenRing.Challenge

  The statements that `lake comparator` judges, each with `sorry` for its
  proof.  This file imports `TokenRing.Model` and nothing else.  It holds no
  witness data and no proof.  The root module `TokenRing` does not import it,
  so `lake build` and `lake check` leave it out.

  `comparator.json` names this module as the challenge, the root module
  `TokenRing` as the solution, and the @@COUNT@@ theorems below.
  `lake comparator` accepts the solution if each of these theorems has in the
  solution the statement that it has here, depends on no axiom other than
  `propext` and `Quot.sound`, and is accepted by the kernel.  It also checks
  that every declaration used in a statement is the same on both sides.  Here
  these declarations are the definitions of `TokenRing/Model.lean`, which
  both sides import, and declarations of Lean's core library.

    * `UpperBounds.upper_bound_3`, ..., `UpperBounds.upper_bound_10`: some
      valid system on `n` sites has the stated product.
    * `UpperBounds.strip_4`, ..., `UpperBounds.strip_10`: some valid system
      on `n` sites has product `4 * 3 ^ (n - 2)`.
    * `UpperBounds.strip_clb_5`, ..., `UpperBounds.strip_clb_10`: the
      statements of `strip_5`, ..., `strip_10` again.  The solution proves
      them from a second rule.
    * `N9.claimedLowerBound_false`, `N10.claimedLowerBound_false`: the lower
      bound claimed in paper2 is false.  The solution proves this from the
      system on 9 sites and again from the system on 10 sites.

  GENERATED FILE.  Generator: `satlab/gen_lean_counterexample.py --upper-bounds`.
  Each statement has the text that it has in `UpperBounds.lean`,
  `UpperBoundsClb.lean` or the counterexample modules.
  Do not edit by hand; change the generator and run it again.
-/
'''


def put(path, text):
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        f.write(text)
    print("wrote", os.path.normpath(path), "(%d bytes)" % len(text.encode("utf-8")))


def emit_summary(out):
    """Write the two summary modules, the challenge module and comparator.json.
    Every theorem of the summary modules is an existence statement with the
    number of sites and the product fixed, proved from the existence theorem of
    one witness module."""
    rows = ([(w, m, m, kind) for w, m, kind in UPPER_BOUND_MODULES]
            + [(w, m, ns, "counterexample") for w, m, ns in COUNTEREXAMPLE_MODULES])
    es = []
    for witness, module, namespace, kind in rows:
        d, ms, _ = load(os.path.join(WITNESS_DIR, witness))
        n, P = len(ms), d["product"]
        es.append({"n": n, "ms": ms, "P": P, "module": module, "kind": kind,
                   "namespace": namespace,
                   "exists": "%s.M%d_le_%d" % (namespace, n, P),
                   "sizes": "%s.hasValidSystem_ms%d" % (namespace, n)})
    best = {}
    for e in es:
        if e["n"] not in best or e["P"] < best[e["n"]]["P"]:
            best[e["n"]] = e
    cup2 = {e["n"]: e for e in es if e["kind"] == "cup2"}
    clb = {e["n"]: e for e in es if e["kind"] == "clb"}
    rest = [e for e in es if e["kind"] not in ("cup2", "clb") and best[e["n"]] is not e]
    # SUMMARY_HEAD names these ranges and values.
    assert sorted(best) == list(range(3, 11))
    assert [best[n]["P"] for n in sorted(best)] == [8, 24, 96, 288, 864, 2592, 7776, 23328]
    assert sorted(cup2) == list(range(4, 11)) and sorted(clb) == list(range(5, 11))
    assert [(e["n"], e["P"]) for e in rest] == [(4, 32)]
    for e in list(cup2.values()) + list(clb.values()):
        assert e["ms"] == tuple([2] + [3] * (e["n"] - 2) + [2])
        assert e["P"] == 4 * 3 ** (e["n"] - 2)

    def exists(n, p):
        return ("∃ ms : List Nat, ms.length = %s ∧ HasValidSystem ms ∧ listProd ms = %s"
                % (n, p))

    names, body = [], []
    stmts = {}  # theorem name -> statement; the challenge module takes its statements here

    def direct(name, doc, stmt, proof):
        names.append(name)
        stmts[name] = stmt
        body.append("/-- %s -/\ntheorem %s :\n    %s :=\n  %s\n" % (doc, name, stmt, proof))

    def strip(name, rule, e):
        n = e["n"]
        names.append(name)
        stmts[name] = exists(n, "4 * 3 ^ (%d - 2)" % n)
        body.append(
            "/-- `n = %d`: the %s rule on `%s`, product %d = 4 * 3 ^ %d (`TokenRing.%s`). -/\n"
            "theorem %s :\n    %s := by\n"
            "  obtain ⟨ms, hlen, hvalid, hprod⟩ := %s\n"
            "  exact ⟨ms, hlen, hvalid, hprod.trans (by decide)⟩\n"
            % (n, rule, lean_list(e["ms"]), e["P"], n - 2, e["module"],
               name, stmts[name], e["exists"]))

    body.append("/-! ## For each number of sites, the least product among the systems here -/\n")
    for n in sorted(best):
        e = best[n]
        direct("upper_bound_%d" % n,
               "`n = %d`: alphabet sizes `%s`, product %d (`TokenRing.%s`)."
               % (n, lean_list(e["ms"]), e["P"], e["module"]),
               exists(n, e["P"]), e["exists"])
    refs = ["upper_bound_%d" % n for n in sorted(best)]
    direct("upper_bounds",
           "The statements `upper_bound_3`, ..., `upper_bound_10` together.",
           " ∧\n    ".join("(%s)" % exists(n, best[n]["P"]) for n in sorted(best)),
           "⟨" + ",\n    ".join(", ".join(refs[i:i + 4]) for i in range(0, len(refs), 4)) + "⟩")

    body.append("/-! ## The ternary strip `[2, 3, ..., 3, 2]`: product `4 * 3 ^ (n - 2)` -/\n")
    for n in sorted(cup2):
        strip("strip_%d" % n, "CUP-2", cup2[n])
    names.append("strip_all")
    body.append(
        "/-- The statements `strip_4`, ..., `strip_10` as one statement about `n`. -/\n"
        "theorem strip_all (n : Nat) (hlo : 4 ≤ n) (hhi : n ≤ 10) :\n    %s := by\n"
        "  have h : %s := by omega\n"
        "  rcases h with %s\n%s\n"
        % (exists("n", "4 * 3 ^ (n - 2)"),
           " ∨ ".join("n = %d" % n for n in sorted(cup2)),
           " | ".join(["rfl"] * len(cup2)),
           "\n".join("  · exact strip_%d" % n for n in sorted(cup2))))
    for n in sorted(cup2):
        direct("strip_sizes_%d" % n,
               "The alphabet sizes of the ternary strip on %d sites admit a valid system "
               "(`TokenRing.%s`)." % (n, cup2[n]["module"]),
               "HasValidSystem %s" % lean_list(cup2[n]["ms"]), cup2[n]["sizes"])

    body.append("/-! ## A further system -/\n")
    for e in rest:
        direct("n%d_product_%d" % (e["n"], e["P"]),
               "`n = %d`: alphabet sizes `%s`, product %d (`TokenRing.%s`)."
               % (e["n"], lean_list(e["ms"]), e["P"], e["module"]),
               exists(e["n"], e["P"]), e["exists"])

    def write(path, head, imports):
        text = (head
                + "\n" + "\n".join("import TokenRing.%s" % e["module"] for e in imports)
                + "\n\n-- Check this file on one thread, like the witness modules.\n"
                  "set_option Elab.async false\n"
                + "\nnamespace TokenRing\nnamespace UpperBounds\n\n"
                + "\n".join(body)
                + "\n" + "\n".join("#print axioms %s" % nm for nm in names)
                + "\n\nend UpperBounds\nend TokenRing\n")
        put(path, text)

    write(out, SUMMARY_HEAD, [e for e in es if e["kind"] != "clb"])

    # The CLB rule proves the strip statements a second time.  They go to a
    # module of their own, so that UpperBounds.lean imports one witness module
    # for each of its statements.
    clb_head = '''/-
  TokenRing.UpperBoundsClb

  The statements `strip_5`, ..., `strip_10` of `TokenRing/UpperBounds.lean` a
  second time, proved from the CLB rule on the ternary strip
  `[2, 3, ..., 3, 2]`:

      ∃ ms : List Nat, ms.length = n ∧ HasValidSystem ms ∧ listProd ms = 4 * 3 ^ (n - 2)

  The theorems are `strip_clb_5`, ..., `strip_clb_10`, in the namespace
  `TokenRing.UpperBounds`.  They are in a module of their own, so that
  `UpperBounds.lean` imports one witness module for each of its statements.

  GENERATED FILE.  Generator: `satlab/gen_lean_counterexample.py --upper-bounds`.
  Do not edit by hand; change the generator and run it again.
-/
'''
    names.clear()
    body.clear()
    body.append("/-! ## The CLB rule on the ternary strip `[2, 3, ..., 3, 2]` -/\n")
    for n in sorted(clb):
        strip("strip_clb_%d" % n, "CLB", clb[n])
    write(os.path.join(os.path.dirname(out), "UpperBoundsClb.lean"), clb_head,
          [clb[n] for n in sorted(clb)])

    # The challenge for `lake comparator`: the judged theorems, each with the
    # statement that it has in the solution and with `sorry` for its proof.
    refuted = "¬ ClaimedLowerBound"
    assert "theorem claimedLowerBound_false : %s := by\n" % refuted in THEOREM_REFUTES
    counter = [e for e in es if e["kind"] == "counterexample"]
    for e in counter:  # generate() emits claimedLowerBound_false under this condition
        assert e["n"] >= 9 and e["P"] < 4 * 3 ** (e["n"] - 2)
    sections = [
        ("For each number of sites, the least product among the systems of this project",
         ["upper_bound_%d" % n for n in sorted(best)]),
        ("The ternary strip `[2, 3, ..., 3, 2]`: product `4 * 3 ^ (n - 2)`",
         ["strip_%d" % n for n in sorted(cup2)]),
        ("The strip statements for `n = 5, ..., 10` again, under the names of the CLB proofs",
         ["strip_clb_%d" % n for n in sorted(clb)]),
    ]
    judged = [nm for _, nms in sections for nm in nms]
    falses = ["%s.claimedLowerBound_false" % e["namespace"] for e in counter]

    def sorried(name, stmt):
        return "theorem %s :\n    %s :=\n  sorry\n" % (name, stmt)

    text = (CHALLENGE_HEAD.replace("@@COUNT@@", str(len(judged) + len(falses)))
            + "\nimport TokenRing.Model\n\nnamespace TokenRing\nnamespace UpperBounds\n\n"
            + "\n".join("/-! ## %s -/\n\n%s"
                        % (title, "\n".join(sorried(nm, stmts[nm]) for nm in nms))
                        for title, nms in sections)
            + "\nend UpperBounds\n\n/-! ## The lower bound claimed in paper2 is false -/\n\n"
            + "\n".join(sorried(nm, refuted) for nm in falses)
            + "\nend TokenRing\n")
    put(os.path.join(os.path.dirname(out), "Challenge.lean"), text)

    # The configuration of `lake comparator`, at its default location.
    config = {
        "challenge_module": "TokenRing.Challenge",
        "solution_module": "TokenRing",
        "theorem_names": (["TokenRing.UpperBounds." + nm for nm in judged]
                          + ["TokenRing." + nm for nm in falses]),
        "permitted_axioms": ["propext", "Quot.sound"],
    }
    put(os.path.join(os.path.dirname(out), os.pardir, "comparator.json"),
        json.dumps(config, indent=2) + "\n")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--upper-bounds", action="store_true",
                    help="regenerate the modules of UPPER_BOUND_MODULES, the summary "
                         "modules UpperBounds.lean and UpperBoundsClb.lean, the challenge "
                         "module Challenge.lean and comparator.json")
    ap.add_argument("--namespace",
                    help="namespace of the Lean file inside TokenRing (default: N<tag>)")
    ap.add_argument("--witness",
                    help="witness JSON file; without it, the default witnesses in "
                         "witnesses/ are processed")
    ap.add_argument("--out",
                    help="output .lean file (default: lean-counterexample/TokenRing/"
                         "N<tag>Counterexample.lean)")
    ap.add_argument("--tag",
                    help="suffix of the names in the Lean file: ms<tag>, gc<tag>, det<tag>, "
                         "n<tag>_valid, namespace N<tag> (default: the number of sites)")
    ap.add_argument("--small", choices=sorted(TACTIC), default="kernel",
                    help="tactic for the cycle and table checks")
    ap.add_argument("--big", choices=sorted(TACTIC), default="kernel",
                    help="tactic for the pass over all configurations")
    ap.add_argument("--prefix", type=int, default=None,
                    help="split the pass by the values of this many leading sites, one "
                         "theorem per value combination (0: a single theorem); default: "
                         "the smallest split with at most %d configurations per theorem"
                         % LEAF_MAX)
    ap.add_argument("--out-dir",
                    help="without --witness: write the modules to DIR/TokenRing/ and "
                         "comparator.json to DIR, instead of lean-counterexample/")
    a = ap.parse_args()

    lean_dir = LEAN_DIR
    if a.out_dir:
        if a.witness is not None:
            ap.error("--out-dir takes no --witness (use --out)")
        lean_dir = os.path.join(os.path.abspath(a.out_dir), "TokenRing")
        os.makedirs(lean_dir, exist_ok=True)

    if a.witness is None:
        if a.out or a.tag or a.namespace:
            ap.error("--out, --tag and --namespace need --witness")
        if a.upper_bounds:
            jobs = [(os.path.join(WITNESS_DIR, w), os.path.join(lean_dir, m + ".lean"), None, m)
                    for w, m, _ in UPPER_BOUND_MODULES]
        else:
            jobs = [(os.path.join(WITNESS_DIR, w), None, None, None)
                    for w in DEFAULT_WITNESSES]
    else:
        if a.upper_bounds:
            ap.error("--upper-bounds takes no --witness")
        jobs = [(a.witness, a.out, a.tag, a.namespace)]
    for src, out, tag, namespace in jobs:
        if tag is None:
            tag = str(len(load(src)[1]))
        if out is None:
            out = os.path.join(lean_dir, "N%sCounterexample.lean" % tag)
        generate(src, out, tag, a.small, a.big, a.prefix, namespace)
    if a.upper_bounds:
        emit_summary(os.path.join(lean_dir, "UpperBounds.lean"))


if __name__ == "__main__":
    main()

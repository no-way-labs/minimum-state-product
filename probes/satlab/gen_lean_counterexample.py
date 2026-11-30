#!/usr/bin/env python3
"""Emit the counterexample files of lean-counterexample/ from witness JSON files.

Each generated Lean file proves, for one witness, that the system is valid in
the sense of TokenRing.IsValidSelfStabilizingSystem and that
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
      N10Counterexample.lean from ../../witnesses, byte for byte
  gen_lean_counterexample.py --witness W.json --out F.lean [--tag T]
      one witness; the names in the file end in T (default: number of sites)
  gen_lean_counterexample.py --witness W.json --out F.lean --big native --prefix 0
      debugging variant: the pass over all configurations by native_decide
      (seconds instead of minutes; adds the axioms Lean.ofReduceBool and
      Lean.trustCompiler)

With the defaults all finite checks run in the Lean kernel on one thread:
95 s for the n = 9 file and 318 s for the n = 10 file (one run each, see
lean-counterexample/README.md).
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

ROOT = os.path.normpath(os.path.join(HERE, "..", ".."))
WITNESS_DIR = os.path.join(ROOT, "witnesses")
LEAN_DIR = os.path.join(ROOT, "lean-counterexample", "TokenRing")
DEFAULT_WITNESSES = ["witness_n9_p7776.json", "witness_n10_p23328.json"]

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
    H = max(h.values())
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


TEMPLATE = r'''/-
  TokenRing.@@MODULE@@

  A valid self-stabilizing system on `n = @@N@@` sites that refutes
  `ClaimedLowerBound`, the lower bound `listProd ms ≥ 4 * 3 ^ (n - 2)` for
  `n ≥ 9`.

  Alphabet sizes `ms@@T@@ = @@MS@@`, product @@PRODUCT@@ < @@BOUND@@ = 4 * 3 ^ @@NM2@@.
  Good cycle of length @@L@@.

  Main statements:
    * `n@@T@@_valid : IsValidSelfStabilizingSystem gc@@T@@ ms@@T@@ det@@T@@`
    * `M@@T@@_le_@@PRODUCT@@ :
        ∃ ms, ms.length = @@N@@ ∧ HasValidSystem ms ∧ listProd ms = @@PRODUCT@@`
    * `claimedLowerBound_false : ¬ ClaimedLowerBound`

  GENERATED FILE.  Data source: `@@SRC@@`.
  Generator: `probes/satlab/gen_lean_counterexample.py` (@@OPTIONS@@).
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
namespace N@@T@@

-- Checks over the cycle configurations and over the rule table.
local macro "small_check" : tactic => `(tactic| @@SMALL@@)
-- The pass over all configurations.
local macro "big_check" : tactic => `(tactic| @@BIG@@)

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

/-! ## The counterexample -/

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

/-- The lower bound stated in v1.0 of the paper fails at `n = @@N@@`:
    `listProd ms@@T@@ = @@PRODUCT@@ < @@BOUND@@ = 4 * 3 ^ (@@N@@ - 2)`. -/
theorem claimedLowerBound_false : ¬ ClaimedLowerBound := by
  intro h
  unfold ClaimedLowerBound at h
  have h1 : listProd ms@@T@@ ≥ 4 * 3 ^ (@@N@@ - 2) :=
    h @@N@@ (by decide) ms@@T@@ ms@@T@@_length hasValidSystem_ms@@T@@
  exact absurd h1 (by decide)

#print axioms n@@T@@_valid
#print axioms M@@T@@_le_@@PRODUCT@@
#print axioms claimedLowerBound_false

end N@@T@@
end TokenRing
'''


def generate(src, out, tag, small, big, prefix):
    d, ms, rules = load(src)
    n = len(ms)
    configs, movers, tbl, rank, rk_big, st = build(d, ms, rules)
    bound = 4 * 3 ** (n - 2)
    assert n >= 9 and st["P"] < bound, "the witness does not refute ClaimedLowerBound"
    tag = tag or str(n)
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
        ("@@OPTIONS@@", "tag %s, small %s, big %s, prefix %d" % (tag, small, big, prefix)),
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


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--witness",
                    help="witness JSON file; without it, the default witnesses in "
                         "../../witnesses are processed")
    ap.add_argument("--out",
                    help="output .lean file (default: lean/TokenRing/TokenRing/"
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
    a = ap.parse_args()

    if a.witness is None:
        if a.out or a.tag:
            ap.error("--out and --tag need --witness")
        jobs = [(os.path.join(WITNESS_DIR, w), None, None) for w in DEFAULT_WITNESSES]
    else:
        jobs = [(a.witness, a.out, a.tag)]
    for src, out, tag in jobs:
        if tag is None:
            tag = str(len(load(src)[1]))
        if out is None:
            out = os.path.join(LEAN_DIR, "N%sCounterexample.lean" % tag)
        generate(src, out, tag, a.small, a.big, a.prefix)


if __name__ == "__main__":
    main()

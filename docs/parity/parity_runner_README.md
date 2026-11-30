# Python-Lean parity runner

Correction 2026-11-29 (v1.2). Three things changed in this directory.

1. `parity_runner.py` looked for its inputs three directories above
   `docs/parity/`, outside the repository. In the released v1.1 layout it
   stopped with `ModuleNotFoundError: No module named 'verifier'`. Its three
   paths now point to `probes/`, `docs/` and `lean/` of the repository.
2. The labels `M_6=288 sharp`, `M_7=864 sharp` and `M_8=2592 sharp` in the
   script were v1.0 labels. They now read `product 288; upper bound
   M_6 <= 288`, and likewise for n = 7 and n = 8. `parity_report.json` was
   regenerated. Apart from these labels and the `lake_build` block, its
   content equals the v1.1 report.
3. Earlier versions of this file described an "`IsValid` encoding audit"
   with three layers. The Lean tree has no identifier `IsValid`, and the
   runner does not examine the Lean validity predicate. The text below
   describes what the runner does.

## What the runner checks

The systems behind the Lean theorems of `lean/LeanMn` exist in two copies:
Lean definitions and Python data. The runner checks that the two copies are
equal and that the Python verifier accepts them.

The runner does not check the Lean predicate `LeanMn.valid`. That predicate
has no liveness clause (appendix "Lean formalization details" of the paper).
The Python verifier `verify_system` does check liveness. The parity between
the two copies connects that check to the systems of the Lean theorems.

For each of the six systems `w4`, `w4opt`, `w5`, `w6`, `w7`, `w8`:

1. **lean_parse.** Reads the state counts (`wNM`) and the rule tables
   (`wNP0`, ..., `wNP(n-1)`) from the text of
   `lean/LeanMn/SmallN/Defs.lean`.
2. **py_load.** Loads the state counts and the rule tables from
   `docs/verify_witnesses.py` (`witness_n4`, `witness_n4opt`, `witness_n5`,
   ..., `witness_n8`).
3. **parity.** Compares the two rule tables at every triple of states within
   the state counts. Prints the number of differing entries and a hash of
   each copy: the first 16 hexadecimal digits of a SHA-256 over the state
   counts and the entries.
4. **verify_lean_encoding.** Runs `verify_system` (`docs/verifier.py`) on
   the table read from Lean.
5. **verify_py_encoding.** Runs `verify_system` on the Python table.
6. **negative_control.** Changes one entry of the table read from Lean: the
   first move entry becomes a stay entry. Runs `verify_system` on the
   mutant. The step passes when the verifier rejects the mutant. There is
   one mutant per system, six in all. For all six systems the changed entry
   is the entry of processor 0 at the triple (0,0,0).

For CUP-2:

7. Compares the five rule tables `T_bot`, `T_low`, `T_mid`, `T_high` and
   `T_top` of `probes/cup2_theorem.py` with `TBotVal`, `TLowVal`, `TMidVal`,
   `THighVal` and `TTopVal` of `lean/LeanMn/Tables.lean` (12, 18, 27, 18 and
   12 entries).
8. Runs `verify_system` on `cup2_theorem.build_system(n)` for
   n = 4, ..., 10 and records the cycle length, which is 3n - 2.

With `--lake`:

9. Runs `lake build LeanMn.SmallN.Defs` in `lean/`, the module of the
   theorems `wN_valid`. This step needs the compiled library
   (`cd lean && lake exe cache get && lake build LeanMn`).

The exit status is the number of failed steps.

`w4` is a system on (2,2,2,4) with product 32. `w4opt` is the system on
(2,2,2,3) with product 24 = M_4.

## Running

```
cd docs/parity
python3 parity_runner.py              # steps 1 to 8; standard library only
python3 parity_runner.py --lake       # also step 9
python3 parity_runner.py --skip-cup2  # steps 1 to 6 only
```

## The report

`parity_report.json` holds, for each of the six systems:

- the state vector and the two hashes;
- the number of differing entries and the first 20 differences;
- the result of `verify_system` on each copy: its verdict on liveness,
  mutual exclusion, closure, convergence and fairness, the set that it
  reports as good configurations, the cycle and its length;
- the changed entry and the verdict on the mutant.

It then holds the results of steps 7, 8 and 9 and the total number of
failures. The report holds no rule table and no rank table.

## Run of 2026-11-29

Command, from `docs/parity/`:

```
python3 -u parity_runner.py --output parity_report.json
```

The option names the default report file by a relative path, so that the
printed path does not depend on the location of the clone. Exit status: 0.
Complete output: `probes/audit_v1.2/upper/parity_runner.out`.

| system | state vector | hash of both copies | differing entries | cycle length | mutant |
|---|---|---|---|---|---|
| w4 | (2,2,2,4) | `327e02da2ef38197` | 0 | 12 | rejected |
| w4opt | (2,2,2,3) | `52e6bcde3087ebbb` | 0 | 16 | rejected |
| w5 | (2,2,2,3,4) | `c2e016e7e65a2dc2` | 0 | 18 | rejected |
| w6 | (2,2,2,4,3,3) | `b46e849d6696e5b0` | 0 | 35 | rejected |
| w7 | (3,2,2,2,3,4,3) | `f53ed018fed78c78` | 0 | 52 | rejected |
| w8 | (2,2,3,4,3,3,2,3) | `df172be200cc7dee` | 0 | 55 | rejected |

CUP-2: 0 differing entries in the five tables. `verify_system` accepts the
system for n = 4, ..., 10, with cycle lengths 10, 13, 16, 19, 22, 25, 28.

A second run, `python3 -u parity_runner.py --lake --output /dev/null`, on a
tree with the compiled library, reported `rc=0` for step 9. Its output is
`probes/audit_v1.2/upper/parity_runner_lake.out`.

The hashes depend only on the tables in the repository. If a Python or a
Lean table is edited, its hash changes and the parity step fails; the report
lists the first 20 differing entries.

## What the runner does not cover

- The Lean validity predicate (see above).
- The systems at n = 9 and n = 10. They are checked in
  `lean-counterexample/` and by `probes/satlab/verify_new_witnesses.py`.
- The CLB systems (`probes/clb_generalize_n.py`,
  `probes/clb_fast_generalize.py`). They have no Lean copy.
- CUP-2 for n >= 11. The Lean theorems `cup2Converges4`, ...,
  `cup2Converges10` stop at n = 10.

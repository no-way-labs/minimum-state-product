# Checks for v1.2: upper-bound systems and the Lean statements

Added 2026-11-29. These files back the statements of the paper in the section
"Upper-bound constructions" and in the appendices on the Lean formalization,
the small-n witness data and the systems at n = 9 and n = 10.

All commands start at the repository root. Every `.out` file is the output of
the command given for it, with one line `exit status: N` appended by the
shell (`echo "exit status: $?" >> FILE`). All recorded exit statuses are 0.

Tools of the recorded runs: Lean 4.28.0 with Lake 5.0.0 (the toolchain of
`lean/`, and of `lean-counterexample/` at the time of the runs; that project
now uses Lean 4.36.0), Python 3.15.0 with the standard
library, Python 3.13.2 with numpy 2.4.0 for `clb_fast_generalize.py`, and
kissat 4.0.4. Machine: an Apple-silicon laptop (arm64, macOS 15.8.2) that was
running other jobs. One process at a time.

## 1. What the Mathlib development `lean/LeanMn` proves

Both commands need the compiled library (`cd lean && lake exe cache get &&
lake build LeanMn`). They build nothing. Lake prints warnings about its
package directories on standard error, which the commands discard.

| File | Command | Result |
|---|---|---|
| `leanmn_statements.lean`, `leanmn_statements.out` | `cd lean && lake env lean ../probes/audit_v1.2/upper/leanmn_statements.lean 2>/dev/null > ../probes/audit_v1.2/upper/leanmn_statements.out` | Prints the definitions of `RingSpec`, `System`, `GoodCycle`, `badStep`, `converges` and `valid`; the statements of `M_4_upper`, `M_4_lower`, `M_4_eq_24`, `upper_bound_small`, `upper_bound_cert` and `SK.not_converges_of_SK_nonempty`; their axioms; the state vectors and cycle lengths of the Lean systems; and, for four theorems, the declarations closed by `native_decide` on which they depend. |
| `valid_without_liveness.lean`, `valid_without_liveness.out` | `cd lean && lake env lean ../probes/audit_v1.2/upper/valid_without_liveness.lean 2>/dev/null > ../probes/audit_v1.2/upper/valid_without_liveness.out` | Proves `valid_without_liveness`: some system on 4 processors with product 24 satisfies `LeanMn.valid` and has a configuration with no privileged processor, (0,0,0,1). |

Findings.

- `LeanMn.valid sys` is `∃ gc : GoodCycle sys, converges sys gc`. A
  `GoodCycle` has the fields `configs`, `nonempty`, `unique_privileged`,
  `closed`, `distinct` and `fair`. `converges` is `WellFounded (badStep sys gc)`.
  There is no liveness clause.
- `upper_bound_small : ∀ n, 5 ≤ n → n ≤ 8 → ∃ sys, valid sys ∧ stateProduct sys.rs = 32 * 3 ^ (n - 4)`.
  `upper_bound_cert` has the same shape with `4 ≤ n`, `n ≤ 10` and
  `4 * 3 ^ (n - 2)`. Neither statement mentions `sys.rs.n`.
- `M_4_upper : ∃ sys, valid sys ∧ sys.rs.n = 4 ∧ stateProduct sys.rs = 24` and
  `M_4_lower : ∀ sys, sys.rs.n = 4 → stateProduct sys.rs < 24 → ¬valid sys`.
- The systems of the proofs have the expected numbers of processors
  (`w5System.rs.n = 5`, ..., `(cup2System n h).rs.n = n`, by `rfl`).
- Axioms of the five theorems: `propext`, `Classical.choice`,
  `Lean.ofReduceBool`, `Lean.trustCompiler`, `Quot.sound`.
- `M_4_lower` depends on four declarations closed by `native_decide`: three
  facts on the coding of the 16 configurations (`dec_enc`, `enc_dec`,
  `encCfg_flipCfg`) and
  `hasExplicitBadCycle_of_wordFromChoiceFun4_len15_count4`, an evaluation
  over 16 start configurations, 4 first movers and 2^15 choice sequences. It
  does not depend on the depth-first searches `allQ4CyclesBlocked*` of
  `LB2222.lean`, although the header of that file describes them as the
  proof.

## 2. Parity of the Lean rule tables with the Python witnesses

| File | Command |
|---|---|
| `parity_runner.out` | `cd docs/parity && python3 -u parity_runner.py --output parity_report.json > ../../probes/audit_v1.2/upper/parity_runner.out 2>&1` |
| `parity_runner_lake.out` | `cd docs/parity && python3 -u parity_runner.py --lake --output /dev/null > ../../probes/audit_v1.2/upper/parity_runner_lake.out 2>&1` (needs the compiled library) |

The first command also wrote `docs/parity/parity_report.json`. The option
`--output parity_report.json` names the default report file by a relative
path. `docs/parity/parity_runner_README.md` describes the steps and lists the
hashes.

The script was repaired for v1.2. In a clean export of the v1.1 release
(`git archive`) the unchanged script stopped with
`ModuleNotFoundError: No module named 'verifier'`. The same export with the
repaired script exits with status 0 and prints the same hashes. Changes to
`docs/parity/parity_runner.py`:

- the three path constants point to `probes/`, `docs/` and `lean/` of the
  repository (two directories above the script) and no longer three
  directories above it;
- one path constant is renamed `PROBES_DIR` (4 occurrences);
- the `note` strings of `w6`, `w7` and `w8` read `product 288; upper bound
  M_6 <= 288` and likewise, in place of `M_6=288 sharp`, `M_7=864 sharp` and
  `M_8=2592 sharp`.

## 3. Reruns of the upper-bound systems in Python

| File | Command | Result |
|---|---|---|
| `verify_witnesses.out` | `python3 docs/verify_witnesses.py` | PASS for the stored systems at n = 4 (product 32) and n = 5, 6, 7, 8 (cycle lengths 18, 35, 52, 55); the verifier checks liveness first. Rerun on 2026-11-30 after three printed labels were changed (`product 32 (system on (2,2,2,4))`, `M_7 <= 864`, `M_8 <= 2592` in place of `M_4=32`, `M_7=864`, `M_8=2592`); the program logic and the PASS lines are unchanged |
| `verify_new_witnesses.out` | `python3 probes/satlab/verify_new_witnesses.py` | both systems at n = 9 and n = 10 valid under two verifiers; values equal those of the paper |
| `verifier_main.out` | `python3 docs/verifier.py` | Dijkstra's solutions 1 and 3 valid at small n; Gray-code system at n = 3 valid (product 8, cycle length 8) |
| `strip_cycle_stats_4_12.out` | `python3 probes/strip_cycle_stats.py 4 12 --xcheck` | CLB and CUP-2 for n = 4, ..., 12: no dead configuration, valid under two verifiers, cycle length 3n - 2; entry counts 87, 45, 40, 5 |
| `clb_rerun.py`, `clb_rerun_5_14.out` | `python3 probes/audit_v1.2/upper/clb_rerun.py 5 14` | CLB for n = 5, ..., 14: valid under `verify_system`, cycle length 3n - 2 |
| `clb_fast_generalize_15_16.out` | `python3.13 probes/clb_fast_generalize.py 15 16` | CLB for n = 15, 16: VALID under the checks inside that script (cycle lengths 43 and 46) |
| `verify_sol3v1_extended.out` | `python3 probes/verify_sol3v1_extended.py` | the system on (2,3,...,3) valid for n = 3, ..., 13 with cycle length 3n - 2; the script skips n = 14 |
| `verify_small_n_lower_bounds.out` | `python3 probes/satlab/verify_small_n_lower_bounds.py` | UNSATISFIABLE on (2,2,2,2) and on the six classes with product below 96 at n = 5 (needs kissat) |
| `verify_all_witness_json.py`, `verify_all_witness_json.out` | `python3 -B probes/audit_v1.2/upper/verify_all_witness_json.py > probes/audit_v1.2/upper/verify_all_witness_json.out` (added 2026-11-30) | each of the 22 files of `witnesses/` is accepted by `verify` of `docs/verify_witnesses.py` and by `verify` of `probes/satlab/sat_valid_system.py`; the cycle lengths equal the field `cycle_length` of the files. This is the stored Python check of `witness_n3_p8.json` (cycle length 6), the system of the Lean module `Small3` |

Not rerun: CLB at n = 17 and n = 18. The only record of these two runs is
the list in `exploration_logs/exploration_log_clb.md` (499 s and 1470 s).

## 4. The two-cycle system on (2,2,2,2)

| File | Command |
|---|---|
| `gray_two_cycles_n4.py`, `gray_two_cycles_n4.out` | `python3 probes/audit_v1.2/upper/gray_two_cycles_n4.py` |
| `gray_two_cycles_n4.json` | written once by `python3 probes/audit_v1.2/upper/gray_two_cycles_n4.py --write` |

The 1985 seminar notes (Haddad and Knuth, STAN-CS-85-1055; the scan is
`docs/arg_lcm/sources/stan-cs-85-1055.pdf`) drop the connectedness
requirement on p. 70. On p. 71 they give the cycle
0000, 1000, 1100, 1110, 1111, 0111, 0011, 0001 for n = 4 and suggest that
the other eight configurations form a second cycle.

The script enumerates the 272 rule tables on (2,2,2,2) in which every
configuration has exactly one privileged processor. Eight of them consist of
two cycles of 8 configurations on which every processor moves. The relaxed
verifier (`docs/m5rel/relaxed_verifier.py`) accepts all eight with two
cycles. The connected verifier (`docs/verifier.py`) rejects all 272. One of
the eight contains the cycle of the notes; it is the stored JSON file. Its
second cycle is 0010, 1010, 1011, 1001, 1101, 0101, 0100, 0110.

## 5. Cost of the kernel checks of `lean-counterexample/`

| File | Command | Result |
|---|---|---|
| `tokenring_n9_check.out` | `cd lean-counterexample && lake env /usr/bin/time -l lean TokenRing/N9Counterexample.lean > ../probes/audit_v1.2/upper/tokenring_n9_check.out 2>&1` | 121.32 s real, maximum resident set size 765788160 bytes |
| `tokenring_n10_check.out` | `cd lean-counterexample && lake env /usr/bin/time -l lean TokenRing/N10Counterexample.lean > ../probes/audit_v1.2/upper/tokenring_n10_check.out 2>&1` | 556.93 s real, maximum resident set size 1008271360 bytes |

The two runs used Lean 4.28.0 and the sources as they were before the move
of the project to Lean 4.36.0, which changed two proofs in each witness
module (`lean-counterexample/README.md`, section Axioms). They are not runs
of the source files now in the tree. The build of the present sources with
Lean 4.36.0 is recorded in `lean-counterexample/linux_check_logs/`.

Each command checks one source file without writing build outputs. Both
outputs end with the three `#print axioms` lines of the file: `propext` and
`Quot.sound`. The laptop was running other jobs; the times are longer than
those recorded in `lean-counterexample/README.md` (95 s and 318 s).

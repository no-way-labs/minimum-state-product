# Checks of the SAT encoding and of the lower-bound arguments for v1.2

Scope: the sections of the paper on lower bounds (`sec:lower`), on open
questions (`sec:open`), the appendix on the exhaustive-search procedure
(`app:exhaust`) and the appendix "The SAT encoding" (`app:sat-encoding`).
Date of the runs: 2026-11-29. Every number that v1.2 states in these parts
and that is not copied from an older stored file comes from a script in this
directory. The output of each script is stored next to it.

Run every command from the repository root. Solvers: kissat 4.0.4 and
cadical 3.1.0 on `PATH`. `z3_relaxed.py` needs the Python package z3-solver
(the runs used z3 4.16.0 under Python 3.13.2). The other scripts need the
standard library only (the runs used Python 3.15.0). One solver process runs
at a time.

## Files and commands

| script | command | output | time |
|---|---|---|---|
| `common.py` | (helpers: configuration graph, strong components, validity with and without connectedness, symmetries) | | |
| `n3_bruteforce.c` | `cc -O2 -o "$TMPDIR/n3_bruteforce" probes/audit_v1.2/encoding/n3_bruteforce.c && "$TMPDIR/n3_bruteforce" probes/audit_v1.2/encoding/n3_valid.txt > probes/audit_v1.2/encoding/n3_bruteforce.out` | `n3_bruteforce.out`, `n3_valid.txt` | 4 s |
| `encoding_tests.py` | `python3 probes/audit_v1.2/encoding/encoding_tests.py n3 fixed > probes/audit_v1.2/encoding/encoding_tests.out` | `encoding_tests.out` | 16 s |
| `all_binary.py` | `python3 probes/audit_v1.2/encoding/all_binary.py enum forced sat > probes/audit_v1.2/encoding/all_binary.out` | `all_binary.out` | 30 s |
| `small_n_solvers.py` | `python3 probes/audit_v1.2/encoding/small_n_solvers.py > probes/audit_v1.2/encoding/small_n_solvers.out` | `small_n_solvers.out` | 6 min |
| `relaxed_cnf.py` | `python3 probes/audit_v1.2/encoding/relaxed_cnf.py > probes/audit_v1.2/encoding/relaxed_cnf.out` | `relaxed_cnf.out` | 6 min |
| `z3_relaxed.py` | `python3.13 probes/audit_v1.2/encoding/z3_relaxed.py > probes/audit_v1.2/encoding/z3_relaxed.out` | `z3_relaxed.out` | 3 min |
| `four_binaries.py` | `python3 probes/audit_v1.2/encoding/four_binaries.py n6 p96 > probes/audit_v1.2/encoding/four_binaries.out` | `four_binaries.out` | 16 min (14 of them on one run that reaches its limit) |
| `four_binaries_structure.py` | `python3 probes/audit_v1.2/encoding/four_binaries_structure.py > probes/audit_v1.2/encoding/four_binaries_structure.out` | `four_binaries_structure.out` | 2 min |
| `models_1985.py` | `python3 probes/audit_v1.2/encoding/models_1985.py > probes/audit_v1.2/encoding/models_1985.out` | `models_1985.out` | 5 s |
| `rule_family_counts.py` | `python3 probes/audit_v1.2/encoding/rule_family_counts.py > probes/audit_v1.2/encoding/rule_family_counts.out` | `rule_family_counts.out` | 1 s |

`n3_bruteforce.time` is the timing line of the stored run of the C program.
`encoding_tests.py` reads `n3_valid.txt`, so the C program runs first.

## What each computation shows

All computations are exact (finite enumerations or solver answers on
explicit formulas). A solver answer UNSATISFIABLE in these files is the
output of the solver. No proof of unsatisfiability is produced or checked
here.

1. **Graph criterion against the six properties** (`n3_bruteforce.out`). All
   2^24 = 16777216 rule families on (2,2,2). Of the 5764801 families without a
   sink, 1196 are valid by the literal properties (some set G among the 256
   sets of configurations satisfies (1) to (6)), and the same 1196 are valid
   by the criterion "exactly one directed cycle, and every site moves on it".
   No family has two admissible sets G; G is the vertex set of the cycle in
   all 1196 cases. Cycle length 6 in 1184 families and 8 in 12. Without
   property (6): 1196 by the literal properties (1) to (5) and 1196 by the
   criterion "every configuration on a directed cycle has one privileged
   site, every directed cycle moves every site"; no disagreement.

2. **The CNF against brute force at n = 3** (`encoding_tests.out`, part n3).
   For rank width B = 3 and each root site, the rule families that have a
   model are the 300 families of item 1 with 000 on the cycle and the root
   as the mover there. For B = 2 and B = 1 there is no model (a good cycle on
   (2,2,2) has at least 6 configurations, hence a path of 5 moves none of
   which enters 000).

3. **The CNF with every rule fixed** (`encoding_tests.out`, part fixed). Nine
   valid systems on state vectors with n = 3, 4, 5 (two stored witnesses and
   seven models of `decide`). 371 instances: 45 relabelled copies with the
   root at the mover (all SAT), the same 45 with another root (all UNSAT),
   250 copies with one rule entry changed (67 SAT, 183 UNSAT), 31 copies with
   a bad configuration that has one privileged site moved to 0^n (all UNSAT).
   The answers agree in all 371 instances with the independent decision of
   `common.classify` plus the base conditions. Rotation by one site and
   reflection keep all nine systems valid. The sampling uses the seed
   20261129.

4. **All-binary state vectors** (`all_binary.out`).
   - part enum, n = 4, 5, 6, no solver and no bound on the cycle length:
     8, 10 and 12 cycles through 0^n with a single-valued dictionary and all
     sites moving; every one has 2n configurations, fixes 6n rule entries and
     moves the privilege around the ring in one direction; 2048, 10240 and
     49152 completions; none is valid with connectedness; without
     connectedness 8 are valid at n = 4 (two cycles of 8 configurations each)
     and none at n = 5 and n = 6.
   - part forced, n = 4, ..., 12: the closed walk of the proof of the
     proposition on all-binary rings consists of move entries of the
     dictionary, is closed, has 2n distinct configurations, avoids the cycle,
     and for n >= 5 its second configuration has two sites privileged by move
     entries.
   - part sat: `sat_valid_system.decide` at full rank width returns
     UNSATISFIABLE on (2, ..., 2) for n = 4, ..., 10 (at most 2.7 s each) and
     verified systems on the controls (2,2,2) and (2,2,2,3).

5. **The seven formulas behind M_4 >= 24 and M_5 >= 96, two solvers**
   (`small_n_solvers.out`). `probes/satlab/verify_small_n_lower_bounds.py`
   exits with status 0 (7 of 7 UNSATISFIABLE). On the same CNF files, whose
   SHA-256 values are printed, kissat and cadical both return UNSATISFIABLE;
   (2,2,2,2,5) takes 84.6 s with kissat and 127.8 s with cadical, the other
   six at most 3.1 s. On the controls (2,2,2,3) and (2,2,2,3,4) both solvers
   return models, accepted by `sat_valid_system.verify` and by
   `common.classify`.

6. **Independent CNF for the convention without connectedness**
   (`relaxed_cnf.out`). UNSATISFIABLE on the six classes with product below
   96 at n = 5 (0.1, 0.4, 3.6, 9.5, 2.0 and 301.9 s). Controls satisfiable:
   (2,2,2), (2,2,2,2) (two cycles of 8), (2,2,2,3) (two cycles of 10) and
   (2,2,2,3,4) (one cycle of 19).

7. **z3 encoding of the convention without connectedness, rerun**
   (`z3_relaxed.out`). `docs/m5rel/smt_relaxed_n5_n6.py --sym-break`, called
   unchanged: unsat on the six classes below 96 (0.03, 0.13, 8.37, 30.82,
   3.83 and 80.68 s; sum 123.9 s); sat on the control (2,2,2,3,4), whose rule
   table `docs/m5rel/relaxed_verifier.py` accepts; unsat on the n = 6 vectors
   (2,2,2,2,2,2), (2,2,2,2,2,3), (2,2,2,2,2,4), (2,2,2,2,3,3) (0.07, 0.39,
   26.55 and 28.97 s).

8. **Vectors with four cyclically consecutive binary sites**
   (`four_binaries.out`). Complete encoding at full rank width:
   UNSATISFIABLE with kissat and with cadical on (2,2,2,2,2,3), (2,2,2,2,2,4)
   and (2,2,2,2,3,3). With (2,2,2,2,2,2) (item 4) these are all n = 6 classes
   with product at most 128 and one of the three classes with product 144,
   which gives M_6 >= 144 at the status of M_5 >= 96. (2,2,2,2,5) with the
   root at the 5-state site: UNSATISFIABLE in 56.2 s. (2,2,2,2,6), product
   96, root at the 6-state site: UNKNOWN at the limit of 840 s, which decides
   nothing. The part `n6rest` of the script (seven further n = 6 classes,
   100 s each) was not run for the stored output.

9. **Structure of candidate good cycles with four consecutive binary sites**
   (`four_binaries_structure.out`). For the vectors (2,2,2,2,2), (3,2,2,2,2),
   (4,2,2,2,2), (2,2,2,2,2,2), (3,2,2,2,2,2), (3,2,2,2,2,3) and (4,2,2,2,2,2)
   the enumeration of all cycles through 0^n with a single-valued dictionary
   and all sites moving is complete: 10, 116, 5190, 12, 136, 9512 and 5880
   cycles. On every one of them the four statements T, D, R, W of the
   docstring hold. Statement W gives a closed walk of move entries of the
   dictionary through configurations that are not on the cycle; a valid
   system contains the dictionary of its good cycle, so no cycle of these
   lists is the good cycle of a valid system. Because a renaming of states
   moves any configuration of a good cycle to 0^n, this decides the seven
   vectors without a solver, in agreement with items 4, 5 and 8. On
   (5,2,2,2,2) the enumeration stops at its limit of 100 s after 103028
   cycles, on all of which T, D, R, W hold; this is a sample and decides
   nothing. The statements T, D, R, W are the steps of a proof, for every
   n >= 5, that a state vector with four cyclically consecutive binary sites
   carries no valid system. The proof is in the paper (`thm:four-binaries`),
   and it does not depend on these computations.

10. **The systems of the paper under the daemon of the 1985 report**
    (`models_1985.out`). Under the central daemon the stored witnesses on
    (2,2,2,3), (2,2,2,4), (2,2,2,3,4), (2,2,2,4,3,3), (3,2,2,2,3,4,3),
    (2,2,3,4,3,3,2,3) and the two JSON witnesses at n = 9 and n = 10 are
    valid with connectedness (cycle lengths 16, 12, 18, 35, 52, 55, 64, 71).
    Under subset moves none of the eight is valid; a closed walk through a
    configuration with several privileged sites is printed for each (for
    (2,2,2,3,4): 01001 and 01111, sites 2 and 3 moving together). The system
    on (2,2,2,2) with two cycles of 8 good configurations is valid without
    connectedness and under subset moves. Dijkstra's 3-state system is valid
    in all three senses for n = 3, ..., 8.

11. **Numbers of rule families** (`rule_family_counts.out`). 2^40 = 10^12.0
    on (2,2,2,2,2); 10^17.8, 10^24.1, 10^26.8, 10^24.1 and 10^30.8 on
    (2,2,2,2,3), (2,2,2,2,4), (2,2,2,3,3), (2,2,3,2,3) and (2,2,2,2,5).

## Relation to the audit of v1.1

The computations 1 to 6 and 10 repeat, with new scripts, computations of the
audit of v1.1, whose ledger is not part of this repository. The
count of fixed-rule instances is 371 here and 370 in that audit, because the
samples are drawn from the cycle in a different order. Items 7, 9 and 11
are new.

# Result rows of the solver runs

Each line of a `.jsonl` file is one solver run: state vector `ms`, rank width
`bits`, `complete` (true when the rank width is the full one), root site,
numbers of variables and clauses, build and solver times, `status`, and, for a
satisfiable instance, the rule table of the model and the verdict of
`sat_valid_system.verify`. `../README.md` describes the searches. This file
says what produced each file and what the rows record about the solver.

Only `results_lb_n6_rerun.jsonl` and `results_lb_n6_cadical.jsonl` have the
fields `solver` and `solver_version`. The rows of every other file carry no solver field.

In the column "Solver", "by the README" means that `../README.md` states
kissat 4.0.4 for the recorded runs and that the rows do not record it.

| File | Rows | Produced by | Solver |
|---|---|---|---|
| `results_lb_n3_n4_n5.jsonl` | 7, all UNSATISFIABLE | `../verify_small_n_lower_bounds.py`, which calls `kissat` from `PATH` | kissat 4.0.4 by the README |
| `results_control_sat_n4_n5.jsonl` | 2, both SATISFIABLE and verified | the complete encoding of `../sat_valid_system.py` on (2,2,2,3) and (2,2,2,3,4); the command is not recorded | kissat 4.0.4 by the README |
| `results_lb_n6_below_288.jsonl` | 17 with tag `target`, all UNSATISFIABLE; 1 with tag `calibration`, SATISFIABLE | a batch job on a rented machine; see below | see below |
| `results_lb_n6_rerun.jsonl` | 4, all UNSATISFIABLE | `../verify_n6_lower_bound.py` on (2,2,2,3,2,3) and (2,2,3,2,2,3) | kissat 4.0.4 and cadical 3.1.0, recorded in the rows |
| `results_lb_n6_cadical.jsonl` | 11, all UNSATISFIABLE | `../verify_n6_lower_bound.py --solver cadical --time-limit 43200 --out results/results_lb_n6_cadical.jsonl` on the eleven classes without four cyclically consecutive entries equal to 2 | cadical 3.1.0, recorded in the rows |
| `results_n9_p7776_b.jsonl` | 28 with tag `target`, all UNKNOWN at 20 h; 8 with tag `calibration` | rows with the fields `seed` and `tag` of the batch job described below | see below |
| `results_core_n7_n8.jsonl`, `results_core_n8_n9.jsonl`, `results_core_n9_n10.jsonl` | 2, 4 and 2 | `../seeded_core.py`, which calls `kissat` | kissat 4.0.4 by the README |
| `results_insert_n6_n7.jsonl` | 18, all UNSATISFIABLE | `../seeded_insert.py`, which calls `kissat` | kissat 4.0.4 by the README |
| `results_tied_n9.jsonl` | 22, all UNSATISFIABLE | `../seeded_core.py --tie 5,6` | kissat 4.0.4 by the README |

## The batch job behind `results_lb_n6_below_288.jsonl`

The rows of this file come from a job on a rented machine. The job script is
not in the release. It chooses the solver in this order: a `kissat` program on
`PATH` if there is one; otherwise it clones the repository of kissat at the
release tag `rel-4.0.4`, builds it, and uses that program; if the build fails
it prints a message and uses CaDiCaL through the Python package `pysat`. For a
kissat run it passes `--seed=N`, and the field `seed` of each row is that
number. The job wrote the path of the solver to its standard output, and that
output is stored as `results_lb_n6_below_288.log`. Its first line is
`solver: /tmp/kissat-src/build/kissat workers: 32`: the second case applied,
and the solver is the kissat that the job built from the tag `rel-4.0.4`. The
line gives a path and no version, and the statement on the tag rests on the
script, which is not in the release. The same line shows that the job ran 32
solver processes at a time, so that the solve times of the rows are times of
single instances on a shared host. The rows themselves do not record the
solver. The paper and `../README.md` name
kissat 4.0.4 for these rows on the basis of the script and this log line.

Two stored files bear on the same answers. `results_lb_n6_cadical.jsonl`
repeats the eleven classes that the bound uses with cadical 3.1.0, one after
the other on one core of another machine, on 2026-11-30; its solver times sum
to 6517.2 s. `results_lb_n6_rerun.jsonl` repeats
the two classes of product 144 with kissat 4.0.4 and with cadical 3.1.0 and
records both solvers. `python3 probes/satlab/verify_n6_lower_bound.py` repeats
all eleven runs with the `kissat` of the local machine and records the solver
and its version in every row that it writes.

# satlab

SAT search for valid self-stabilizing token rings, and the checks of the v1.1 and v1.2 corrections (`../../CORRECTION.md`). This directory holds the scripts that found
the valid systems at n = 9 (product 7776) and n = 10 (product 23328), the
scripts that verify them, the raw results of the solver runs, and the two
scripts that write the witness files of `witnesses/` and the generated modules
of the Lean project `lean-counterexample/`.

Every command of this file runs from the repository root. The scripts find
the repository from their own location.

## Requirements

- Python 3.11 or newer, standard library only.
- `kissat` on `PATH` for every script that runs a search. The recorded runs
  used kissat 4.0.4.
- `verify_new_witnesses.py`, `make_upper_bound_witnesses.py` and
  `gen_lean_counterexample.py` need no solver and no package.

## The two checks

Run both from the repository root.

```
python3 probes/satlab/verify_new_witnesses.py
```

This script checks `witnesses/witness_n9_p7776.json` and
`witnesses/witness_n10_p23328.json`. For each file it checks that the rule
tables are total and in range, runs the v1.0 verifier
`docs/verify_witnesses.py` (unchanged since v1.0), runs the independent graph
verifier `sat_valid_system.verify`, and prints the quantities below. It also
builds the forced-NG digraph of the Axis C detector of the companion note
(`paper/detector_note.pdf`) from the rule
entries visited on the good cycle and checks that its sink kernel is empty.
The script exits with status 0 only if every check passes and the printed
values equal the values in the paper. It takes a few seconds.

| n | state vector | product | 4·3^(n-2) | cycle length | firings per site |
|---|---|---|---|---|---|
| 9 | (2,2,3,4,3,3,3,3,2) | 7776 | 8748 | 64 | [2,6,14,16,6,6,7,5,2] |
| 10 | (2,2,3,4,3,3,3,3,3,2) | 23328 | 26244 | 71 | [2,6,14,16,6,6,9,7,3,2] |

For n = 9 the script also reports 7712 bad configurations and a longest bad
path of 125 moves. A bad path is a path in the digraph of moves between bad
configurations.

```
python3 probes/satlab/verify_small_n_lower_bounds.py
```

This script reruns the complete SAT check behind M_4 ≥ 24 and M_5 ≥ 96. It
takes every state vector with entries at least 2 and product below the target,
one per class under rotation and reflection: (2,2,2,2) at n = 4, and
(2,2,2,2,2), (2,2,2,2,3), (2,2,2,2,4), (2,2,2,3,3), (2,2,3,2,3), (2,2,2,2,5)
at n = 5. It prints one line per vector and exits with status 0 only if all
seven are UNSATISFIABLE. It stops with a message and status 2 if `kissat` is
not on `PATH`. The recorded run (`results/results_lb_n3_n4_n5.jsonl`) spent
55.0 s of solver time on (2,2,2,2,5) and less than 4 s on the other six
vectors together, on one core.

## The check at n = 6

```
python3 probes/satlab/verify_n6_lower_bound.py --list
python3 probes/satlab/verify_n6_lower_bound.py
```

This script is the complete SAT check behind M_6 ≥ 288. It takes every state
vector on six sites with entries at least 2 and product below 288, one per
class under rotation and reflection. There are 22 classes. Eleven have four
cyclically consecutive entries equal to 2; the four-binaries theorem of the
paper excludes them, and the script runs no solver on them. On each of the
other eleven the script runs the complete encoding (full rank width, root at
the first site with the most states) and appends one row to the file given
by `--out`. The default is `results/results_lb_n6_local.jsonl`, which is not a
stored file, so that a run leaves the stored rows of
`results/results_lb_n6_rerun.jsonl` unchanged. It exits with status 0 only if
every class that it ran is UNSATISFIABLE.

`--list` runs no solver. It prints the 22 classes, the kind of each (`theorem`
or `SAT`) and the stored result from `results/results_lb_n6_below_288.jsonl`,
and it exits with status 0 only if that file holds an UNSATISFIABLE row with a
complete encoding for each of the eleven `SAT` classes. `--classes
"2,2,2,3,2,3;2,2,3,2,2,3"` runs a subset, `--time-limit SEC` sets a solver
limit per class, and `--solver cadical` uses another solver.

| class | product | solver time of the recorded run |
|---|---|---|
| (2,2,2,3,2,3) | 144 | 7.5 s |
| (2,2,3,2,2,3) | 144 | 8.4 s |
| (2,2,2,3,2,4) | 192 | 120.1 s |
| (2,2,3,2,2,4) | 192 | 153.9 s |
| (2,2,2,3,3,3) | 216 | 1787.3 s |
| (2,2,3,2,3,3) | 216 | 176.2 s |
| (2,3,2,3,2,3) | 216 | 59.1 s |
| (2,2,2,3,2,5) | 240 | 4302.3 s |
| (2,2,3,2,2,5) | 240 | 4153.6 s |
| (2,2,2,4,2,4) | 256 | 1941.8 s |
| (2,2,4,2,2,4) | 256 | 1708.0 s |

The recorded run used kissat 4.0.4 and spent 14418.2 s of solver time on the
eleven classes (in a job that ran 32 solver processes in parallel, so that
each time is that of one instance on a shared host), so a full run takes four
hours of solver time on the recorded
host. The classes run one after the other. The recorded run produced no proof
of unsatisfiability. A second solver, cadical 3.1.0, was run on the eleven
classes with `--solver cadical`, one after the other on one core of another
machine: `results/results_lb_n6_cadical.jsonl` holds its eleven
UNSATISFIABLE answers, with 6517.2 s of solver time, on formulas with the
numbers of variables and clauses of the recorded run.
`results/results_lb_n6_rerun.jsonl` holds an earlier run of kissat 4.0.4 and
cadical 3.1.0 on (2,2,2,3,2,3) and (2,2,3,2,2,3).

## One command for each purpose

| Purpose | Command |
|---|---|
| Check the systems at n = 9 and n = 10 | `python3 probes/satlab/verify_new_witnesses.py` |
| Rerun the complete SAT check at n = 4 and n = 5 | `python3 probes/satlab/verify_small_n_lower_bounds.py` |
| Print the 22 classes at n = 6 and their stored results | `python3 probes/satlab/verify_n6_lower_bound.py --list` |
| Rerun the complete SAT check at n = 6 (four hours of solver time) | `python3 probes/satlab/verify_n6_lower_bound.py` |
| Check all 22 files of `witnesses/` and write nothing | `python3 probes/satlab/make_upper_bound_witnesses.py --dry-run` |
| Generate the two counterexample modules of the Lean project into a directory DIR | `python3 probes/satlab/gen_lean_counterexample.py --out-dir DIR` |
| Generate the other 23 generated modules and `comparator.json` into DIR | `python3 probes/satlab/gen_lean_counterexample.py --upper-bounds --out-dir DIR` |
| Compare the files of DIR with the stored ones | `(cd DIR && find . -type f) \| while read f; do cmp "DIR/$f" "lean-counterexample/$f"; done` |
| Decide one state vector | `python3 probes/satlab/sat_valid_system.py 2,2,2,3` |

`make_upper_bound_witnesses.py --dry-run` builds the 20 systems other than the
n = 9 and n = 10 witnesses from `docs/verify_witnesses.py`,
`probes/cup2_theorem.py` and `probes/strip_cycle_stats.py`, checks each with
`sat_valid_system.verify` and with `verify` of `docs/verify_witnesses.py`,
compares the CLB tables with `probes/clb_generalize_n.py` and
`probes/clb_witness_8748.py`, and then reads every JSON file of `witnesses/`
and checks it again. It ends with `all systems valid; 0 files written` and
status 0. Without `--dry-run` it writes the 20 files again.

The two generator commands write 25 `.lean` files to `DIR/TokenRing/` and
`comparator.json` to DIR. On 2026-11-30 the 26 files were byte-identical to the
files in `lean-counterexample/` (the comparison prints nothing). `Model.lean`
and the root module `TokenRing.lean` are written by hand and are not generated.
Without `--out-dir` the generator writes into `lean-counterexample/`. The
generator runs no Lean command. The generated files name their generator
`satlab/gen_lean_counterexample.py`, the path it had in the development tree.

## Scripts

| Script | What it does |
|---|---|
| `verify_new_witnesses.py` | Checks the two systems in `witnesses/` (above). |
| `verify_small_n_lower_bounds.py` | Complete SAT check at n = 4 and n = 5 (above). |
| `verify_n6_lower_bound.py` | Classification of the 22 classes at n = 6 with product below 288 and complete SAT check of the eleven that the four-binaries theorem does not exclude (above). |
| `sat_valid_system.py` | `decide` writes the CNF for "this state vector admits a valid system", calls the solver and decodes a model. `verify` is the independent graph check of a rule table. Command line: `python3 probes/satlab/sat_valid_system.py 2,2,2,3`. |
| `seeded_core.py` | Keeps the rule tables of a block of consecutive sites of a known valid system, places the block in a new ring, and asks SAT for the other sites. |
| `seeded_insert.py` | Inserts one site into a known valid system, frees the rules near the insertion point, and asks SAT for them. Also holds the loaders used by the other scripts. |
| `sat_sweep_orientations.py` | Runs `decide` on every ordering of a multiset, one per class under rotation and reflection, with several solver processes. |
| `save_witness.py` | Takes a verified row of a results file, checks it again with both verifiers and writes a witness JSON file. |
| `make_upper_bound_witnesses.py` | Writes the 20 witness files of the upper bounds other than n = 9 and n = 10 (`witness_n3_p8.json` to `witness_n8_p2592.json`, `strip_cup2_n4.json` to `strip_cup2_n10.json`, `strip_clb_n5.json` to `strip_clb_n10.json`) and checks every file of `witnesses/`. |
| `gen_lean_counterexample.py` | Generates the Lean modules of `lean-counterexample/TokenRing/` from the witness files: `N9Counterexample.lean` and `N10Counterexample.lean` by default; with `--upper-bounds` the other 20 witness modules, `UpperBounds.lean`, `UpperBoundsClb.lean`, `Challenge.lean` and `comparator.json`. |

In `--src paper2:nK` and in the result rows, `paper2` is the working name of
this paper's project. `paper2:nK` selects the system `witness_nK()` of
`docs/verify_witnesses.py`. `--src jsonl:PATH:IDX` selects the verified row
number IDX of a results file, counting from 0.

## The encoding

A rule family is valid if and only if its configuration graph has no sink and
exactly one directed cycle, and every site moves on that cycle. The graph has one edge
for each privileged site of each configuration. `sat_valid_system.py` encodes
this with three groups of variables: one-hot variables for the output of each
rule entry, a marker for each configuration that says it lies on the cycle,
and a rank of B bits for each configuration. The clauses state the following.

- Liveness: every configuration has a privileged site.
- Exclusion: a marked configuration has at most one privileged site.
- Closure: a move from a marked configuration leads to a marked configuration.
- Rank: every move whose result is not the base configuration 0^n decreases
  the rank. The clause is guarded by the rule variable of the move alone, so
  it applies to moves between marked configurations, between unmarked ones,
  and between a marked and an unmarked one. No clause compares ranks along a
  move into 0^n. Every directed cycle therefore passes through 0^n.
- Base: 0^n is marked, and a chosen root site is its only privileged site and
  moves to the value 1.
- Cycle: every marked configuration is the result of a move from a marked
  configuration. Without this clause the marked set could contain
  configurations that lead into the cycle, and the fairness clause would lose
  its meaning.
- Fairness: every site is the mover at some marked configuration.

There are two kinds of auxiliary variables: one for each possible move, which
implies that the source of the move is marked and that the rule makes the
move (used in the cycle and fairness clauses), and the carry variables of the
bitwise rank comparison.

The base clause loses no generality. By fairness the root site moves at some
cycle configuration, and a relabelling of the states of each site sends that
configuration to 0^n and the new value to 1. No rotation or reflection of the
ring is used inside the formula; one state vector per class under rotation
and reflection suffices because both are symmetries of the model (the
reflection exchanges the two neighbour arguments of every rule).

Every model is a valid system for every rank width B, and `decide` checks each
model again with `verify`. The encoding is complete when B is at least
⌈log2 ∏ m_i⌉, which is the default, for each choice of the root site. With a
smaller B, set by `--bits`, an UNSATISFIABLE answer excludes only the systems
whose configuration graph, after the relabelling above and without the moves
into 0^n, has no path of 2^B or more moves.

Appendix "The SAT encoding" of the paper states the formula clause by clause
and proves these statements. `probes/audit_v1.2/encoding/` holds the
computations that compare the program with them: an exhaustive comparison on
all 2^24 rule families on (2,2,2), 371 instances with every rule fixed, the
seven lower-bound formulas with a second solver (cadical), and an independent
CNF for the convention without connectedness.

The module variables `EXTRA_RULES`, `BASE` and `TIES` add fixed rule entries,
replace the base configuration, and force groups of sites to share a rule
table. They are empty by default and in `verify_small_n_lower_bounds.py`; a
caller that sets them changes the formula, and the statements above are for
the formula without them.

The solver runs of this directory produce no proof of unsatisfiability. An
UNSATISFIABLE answer is the answer of the solver.

## How the two systems were found

The unseeded search did not reach n = 9. `results/results_n9_p7776_b.jsonl`
holds one run per class of orderings of {2^3, 3^5, 4} under rotation and
reflection (28 classes, B = 9, root at the quaternary site, limit 20 h each).
All 28 ended UNKNOWN at the limit. The same file holds the control: eight runs
on the n = 8 vector (2,2,3,4,3,3,2,3) of the v1.0 witness, one per root site.
Four of them returned a valid system after 27791 s to 58495 s, and four
reached the limit.

The seeded search fixes the rule tables of the sites of sizes (2,3,4) that end
at the quaternary site, taken from a known system, and solves for the other
sites.

```
# control: seed n = 7, target n = 8 (8 s)
python3 probes/satlab/seeded_core.py --src paper2:n7 --keep 3,4,5 --newms 2,2,3,4,3,3,2,3 --offset 1 --bits 8

# n = 9 from the n = 8 witness (117 s)
python3 probes/satlab/seeded_core.py --src paper2:n8 --keep 1,2,3 --newms 2,2,3,4,3,3,3,3,2 --offset 1 --bits 9

# n = 10 from the n = 9 system, block of five sites (442 s)
python3 probes/satlab/seeded_core.py --src jsonl:probes/satlab/results/results_core_n8_n9.jsonl:0 --keep 8,0,1,2,3 --newms 2,2,3,4,3,3,3,3,3,2 --offset 9 --bits 10
```

The times are the solver times of the recorded runs. A rerun of the three
commands from this layout on 2026-11-29, with kissat 4.0.4, returned the
recorded rule tables; those of the last two commands are the systems in
`witnesses/`. `--keep` lists the sites
of the seed whose tables are kept, and `--offset` is the position of the first
kept site in the new ring. The five-site block at n = 10 consists of the three
binary sites, the ternary site and the quaternary site. Each command prints
`SATISFIABLE` with `'verified': True`. Add `--out FILE.jsonl` to store the rule
table, then write a witness file with

```
python3 probes/satlab/save_witness.py FILE.jsonl 0 OUT.json "provenance text"
```

The solver limit is `--timeout`, 600 s by default. The CNF file is written to
`$TMPDIR` if it is set and to the current directory otherwise, and it is
removed after the run. The n = 9 instance has 1197980 variables and 4028471
clauses. The n = 10 instance has 4456171 variables and 14953773 clauses.

## What a negative answer means

A timeout (status UNKNOWN) decides nothing. A seeded UNSATISFIABLE answer
decides nothing about a multiset or a state vector. It excludes only the
systems that contain the fixed block, pass through the chosen base
configuration with the chosen mover, and fit the rank width B. Only a complete
run (default rank width, no seed) that returns UNSATISFIABLE shows that a
state vector admits no valid system, and this directory holds such runs for
n = 4, n = 5 and n = 6 only.

## Result files

Each line of a file in `results/` is one solver run: state vector, rank width,
`complete` (true when the rank width is the full one), root site, numbers of
variables and clauses, times, status, and for a model the verifier's verdict,
the cycle length and the rule table.

| File | Content |
|---|---|
| `results_lb_n3_n4_n5.jsonl` | The complete runs at n = 4 and n = 5: seven rows, all UNSATISFIABLE. There is no row for n = 3, where no vector has product below 8. |
| `results_lb_n6_below_288.jsonl` | The complete runs at n = 6: 17 rows with tag `target`, all UNSATISFIABLE, for the eleven classes that the four-binaries theorem does not exclude and for six classes that it excludes; one row with tag `calibration`, the control on (2,2,2,4,3,3), which returned a valid system. The rows have no solver field; the solver was kissat 4.0.4. |
| `results_lb_n6_rerun.jsonl` | Rows written by `verify_n6_lower_bound.py`: kissat 4.0.4 and cadical 3.1.0 on (2,2,2,3,2,3) and (2,2,3,2,2,3), all UNSATISFIABLE. |
| `results_lb_n6_cadical.jsonl` | Rows written by `verify_n6_lower_bound.py --solver cadical`: cadical 3.1.0 on the eleven classes that the lower bound at n = 6 uses, all UNSATISFIABLE. |
| `results_n9_p7776_b.jsonl` | Unseeded runs: 28 at n = 9, all UNKNOWN at 20 h, and the eight control runs at n = 8. |
| `results_core_n7_n8.jsonl` | Seeded control, n = 7 to n = 8: a valid system with the three-site block; UNSATISFIABLE with the four-site block 3,4,5,6. |
| `results_core_n8_n9.jsonl` | Seeded search, n = 8 to n = 9, on four target vectors: the valid system on (2,2,3,4,3,3,3,3,2), and UNKNOWN at 130 s on the other three. |
| `results_core_n9_n10.jsonl` | Seeded search, n = 9 to n = 10: UNKNOWN at 1500 s with the three-site block, and the valid system with the five-site block. |
| `results_insert_n6_n7.jsonl` | `seeded_insert.py` on the n = 6 witness: 18 instances, all UNSATISFIABLE. |
| `results_tied_n9.jsonl` | `seeded_core.py --tie 5,6` at n = 9, sites 5 and 6 forced to share one rule table: 22 instances, all UNSATISFIABLE. |

The verified rows of `results_core_n8_n9.jsonl` and `results_core_n9_n10.jsonl`
are the systems stored in `witnesses/`.

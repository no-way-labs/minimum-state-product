# Rejection-certificate stream: schema and replay

Correction 2026-11-29 (v1.1): v1.0 of this file said that the stream backs
the lower bounds of `thm:exact-values` for n = 3, ..., 9, that counts for the
five other orderings at n = 5 are in `summary.json` and `n5/index.json`, and
that the streams for n = 6, ..., 9 are regenerable. None of this holds. The
search was run on three inputs, no count exists for any other input, and the
stored results are not a lower-bound certificate for any n ≥ 5. See
`../../CORRECTION.md`.

This directory's `driver.py` writes one rejection certificate per candidate
under `artifacts/rejections/`. A certificate records a candidate good cycle,
a completion of its rule table, and the validity property that the completed
system fails.

## What is stored

| n | Ordering | Candidate cycles | Certificates | File |
|---|---|---|---|---|
| 3 | none (no state vector has product below 8) | 0 | 0 | `n3/index.json` |
| 4 | (2,2,2,2), product 16 | 16 | 4096 | `n4/ms-16-2-2-2-2.jsonl` |
| 5 | (2,2,2,2,2), product 32 | 32 | 32768 | `n5/ms-32-2-2-2-2-2.jsonl` |

Every stored certificate replays as invalid (see *Replay* below).

Nothing is stored for the five other orderings with product below 96 at
n = 5, at products 48, 64, 72, 72 and 80, or for any ordering at n = 6, 7, 8
or 9. `summary.json` and the `index.json` files hold counts for the three
inputs of the table only. No completed run on another ordering is recorded;
the running time and the output size of the search on them are not known.

The lower bounds M_4 ≥ 24 and M_5 ≥ 96 of the paper rest on other evidence:
a Lean proof at n = 4, and complete SAT runs at n = 4 and n = 5
(`probes/satlab/verify_small_n_lower_bounds.py`).

## Directory layout

```
artifacts/rejections/
  summary.json                     # per-n counts for the three inputs
  n3/
    index.json                     # empty index (no state vector below 8)
  n4/
    index.json                     # counts for (2,2,2,2)
    ms-16-2-2-2-2.jsonl            # 4,096 certificates
  n5/
    index.json                     # counts for (2,2,2,2,2)
    ms-32-2-2-2-2-2.jsonl          # 32,768 certificates and one summary line
```

Each `.jsonl` file has one rejection certificate per line. Lines are
emitted in the deterministic order of the driver's DFS over
(orientation, candidate good cycle, rule-table completion). The n = 5 file
was written by the C worker and ends with one line `{"kind":"summary", ...}`
that holds its counters.

## Certificate schema (v1)

The first certificate of `n4/ms-16-2-2-2-2.jsonl`, with the two rule-table
maps shortened:

```json
{
  "schema_version": 1,
  "n": 4,
  "ms_sorted": [2, 2, 2, 2],
  "orientation": [2, 2, 2, 2],
  "product": 16,
  "cycle":  [[0,0,0,0], [1,0,0,0], [1,1,0,0], [1,1,1,0], [1,1,1,1], [0,1,1,1], [0,0,1,1], [0,0,0,1]],
  "movers": [0, 1, 2, 3, 0, 1, 2, 3],
  "det_forced":  { "0,0,0,0": 1, "0,0,1,0": 1, ... },
  "completion":  { "0,0,0,1": 1, "0,1,1,0": 1, ... },
  "property_failed": "fairness_or_convergence",
  "detail": { "info": "no cycle satisfies both fairness and convergence" }
}
```

Fields:

* `n`, `ms_sorted`, `orientation`, `product`: which orbit representative.
* `cycle`: the candidate good cycle as a list of configurations (the
  lex-min rotation is the canonical form the driver enumerates).
* `movers`: the processor fired at each step; length == `len(cycle)`.
* `det_forced`: the partial rule-table entries that the cycle itself
  *forced* via the Dijkstra convention (mover output + silent neighbours)
  plus any entries filled by the forced-neighbor pruning rule
  (App C.2 proof-critical rule #1). Keys encode `(processor, left,
  self, right)` as a comma-separated string.
* `completion`: the additional rule-table entries the enumeration
  picked to fill every free slot and produce a total rule table. Union
  with `det_forced` gives the total rule table that was handed to
  the verifier.
* `property_failed`: the first of the six validity properties
  that `verify_system` rejected: one of `liveness`,
  `mutual_exclusion`, `mutual_exclusion_closure`, `closure`,
  `convergence`, `fairness`, `fairness_or_convergence`,
  `connectedness`. (The set reported depends on the verifier's
  return-label granularity.)
* `detail`: human-readable context from the verifier for that
  failure; not load-bearing, but useful for triage.

## Replay

A referee verifies the stored streams by running, from the repository root,

```bash
python3 probes/exhaustive_search/driver.py --replay artifacts/rejections/
```

which, for every certificate, reconstructs the total rule table
(`det_forced` ∪ `completion`), re-invokes `verify_system` on the
reconstructed `(ms, fs)`, and checks that the system is indeed
invalid. A certificate whose replay says "valid" would be a valid system
with product below the target. The replay reports it and exits with a
non-zero status.

Replay is ~milliseconds per certificate; a full audit of the stored
streams runs in under a minute on a single core.

Do not run `driver.py` without a flag. That starts the full search for
n = 3, ..., 9 and overwrites the files under `artifacts/rejections/`.

## What the certificates show

A rejection certificate says that one specific pair (cycle, completion) is
not a valid system. It does not say that no valid system exists on the state
vector. That statement needs the conjunction over every cycle and every
completion, together with a proof that the enumeration misses none:

1. C1 + C2: the lists of multisets and orderings (deterministic, checked by
   `generate_manifest.py`).
2. C3: the enumeration of candidate cycles (the driver's DFS with
   forced-neighbor propagation and lex-min start canonicalization).
3. C4: the enumeration of completions (branch-exhaust on free entries).
4. C5: the verifier pass per completion.

Step 2 is not complete as implemented. `driver.py` and `exhaustive.c` cap
the length of a candidate cycle at max(3n, 2P/n), where P is the product of
the state counts: 12 for (2,2,2,2) and 15 for (2,2,2,2,2). The cap is not
among the pruning rules of Appendix B and has no soundness argument. The
stored streams therefore cover the candidate cycles within the cap only.

## Pruning rules (proof-critical vs. optimisation)

The two **proof-critical** pruning rules used during cycle
enumeration are:

* **Forced-neighbor consistency** (App C.2 rule #1): each step's
  non-movers are silent; the corresponding rule-table entries are
  filled in on-the-fly. A conflict kills the branch.
* **Processor-orientation orbit reduction** (App C.2 rule #2 / #3):
  one representative per dihedral orbit at C2, and lex-min starting
  config at C3 as the state-label renaming canonicalization.

The **optimisation-only** rule,

* **Quasi-unidirectionality** (no four cyclically consecutive binary
  processors, `lem:quasi-uni`),

is recorded via the `quasi_uni_optimization_class` field in the
per-orientation index summary, but the driver still
processes those candidates and emits their rejection certificates
normally. The final rejection is by the independent verifier; the
certificates therefore do not depend on trusting `lem:quasi-uni` as a lemma.

The cycle-length cap of the previous section is a third restriction of the
search. It is neither proof-critical by argument nor recorded in the
certificates.

## Running the search on another ordering

The driver is deterministic, and the outer loop is independent across
(n, multiset, orbit representative). To run one ordering with the C worker:

```bash
cd probes/exhaustive_search && make
./exhaustive --n N --ms <sorted> --orient <orient> > out.jsonl     # one certificate per line
./exhaustive --n N --ms <sorted> --orient <orient> --summary-only  # counters only
python3 driver.py --replay out.jsonl
```

A stream has one certificate per (candidate cycle, completion) leaf. For an
ordering with ternary or larger state counts the number of completions is
large. v1.0 estimated 100 GB to 1 TB of JSONL per such ordering at n = 5; no
completed run confirms the estimate. A run of the worker is a search within
the cycle-length cap, and its result is a lower-bound certificate only with
a soundness argument for that cap.

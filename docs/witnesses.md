---
title: "Witnesses for Minimizing the State Product of Self-Stabilizing Token Rings"
author: "K Alexander A-M"
date: "March 2026"
geometry: margin=1in
fontsize: 11pt
---

> **Correction 2026-11-29 (v1.1).** This note dates from March 2026. Its
> summary stated that M_6 = 288 is exact, with all smaller products
> eliminated by exhaustive search. That search was never completed, and
> the claim is withdrawn: 288, 864 and 2592 are upper bounds on M_6, M_7
> and M_8. M_5 = 96 is exact; its lower bound rests on a complete SAT
> search (`probes/satlab/verify_small_n_lower_bounds.py`). Valid systems
> with product 32 * 3^(n-4) are now also known at n = 9 and n = 10
> (`witnesses/` at the repository root). See `../CORRECTION.md`.
>
> **Note for v1.2 (2026-11-30).** M_6 = 288 is now proved with computation,
> by a route that does not use the search named above (`../CORRECTION.md`,
> Version 1.2). The values 864 and 2592 remain upper bounds on M_7 and M_8.

# Summary

We exhibit self-stabilizing token ring systems achieving the following state products:

| n | Product | State counts | Good cycle length |
|---|---------|--------------|-------------------|
| 5 | 96 = 2^3 * 3 * 4 | (2,2,2,3,4) | 18 |
| 6 | 288 = 2^3 * 3^2 * 4 | (2,2,2,4,3,3) | 35 |
| 7 | 864 = 2^3 * 3^3 * 4 | (3,2,2,2,3,4,3) | 52 |
| 8 | 2592 = 2^3 * 3^4 * 4 | (2,2,3,4,3,3,2,3) | 55 |

M_5 = 96 and M_6 = 288 are exact (M_6 since v1.2, proved with computation).
M_7 <= 864 and M_8 <= 2592 are upper bounds.

Conjecture: M_n = 32 * 3^(n-4) for all n >= 5.

# Verification

The accompanying script `verify_witnesses.py` (Python 3.8+, no dependencies) checks all five Dijkstra properties for each witness. The output below is that of a run on 2026-11-30, in the directory `docs/`:

```
$ python3 verify_witnesses.py
n=4, product 32 (system on (2,2,2,4)), state_counts=(2, 2, 2, 4):
  PASS  product=32  good_cycle_length=12  total_configs=32  bad_configs=20
n=5, M_5=96, state_counts=(2, 2, 2, 3, 4):
  PASS  product=96  good_cycle_length=18  total_configs=96  bad_configs=78
n=6, M_6=288, state_counts=(2, 2, 2, 4, 3, 3):
  PASS  product=288  good_cycle_length=35  total_configs=288  bad_configs=253
n=7, M_7 <= 864, state_counts=(3, 2, 2, 2, 3, 4, 3):
  PASS  product=864  good_cycle_length=52  total_configs=864  bad_configs=812
n=8, M_8 <= 2592, state_counts=(2, 2, 3, 4, 3, 3, 2, 3):
  PASS  product=2592  good_cycle_length=55  total_configs=2592  bad_configs=2537

All witnesses verified.
```

The verifier function and the rule tables are unchanged since v1.0, and the
labels were corrected in v1.2. Each label names the product of a stored
system, which is an upper bound on M_n. The exact values
are M_4 = 24, M_5 = 96 and M_6 = 288 (the last since v1.2, proved with
computation); the stored system at n = 4 has product 32, and the values of
M_7 and M_8 are not known.

# Transition Functions

Each processor P_i has state set {0, ..., m_i - 1}. The transition function
f_i(L, S, R) maps (left neighbor state, own state, right neighbor state) to a
new state. Processor P_i is privileged when f_i(L, S, R) != S.

## n = 5: state counts (2, 2, 2, 3, 4), product 96

**P0** (2-state, neighbors: m_4=4, m_1=2):

|  L  |  S  |  R  | f |
|-----|-----|-----|---|
|  0  |  0  |  0  | 1 |
|  0  |  0  |  1  | 1 |
|  0  |  1  |  0  | 1 |
|  0  |  1  |  1  | 1 |
|  1  |  0  |  0  | 0 |
|  1  |  0  |  1  | 0 |
|  1  |  1  |  0  | 0 |
|  1  |  1  |  1  | 0 |
|  2  |  0  |  0  | 0 |
|  2  |  0  |  1  | 0 |
|  2  |  1  |  0  | 0 |
|  2  |  1  |  1  | 0 |
|  3  |  0  |  0  | 0 |
|  3  |  0  |  1  | 0 |
|  3  |  1  |  0  | 0 |
|  3  |  1  |  1  | 0 |

**P1** (2-state, neighbors: m_0=2, m_2=2): f_1(L,S,R) = L

|  L  |  S  |  R  | f |
|-----|-----|-----|---|
|  0  |  0  |  0  | 0 |
|  0  |  0  |  1  | 0 |
|  0  |  1  |  0  | 0 |
|  0  |  1  |  1  | 0 |
|  1  |  0  |  0  | 1 |
|  1  |  0  |  1  | 0 |
|  1  |  1  |  0  | 1 |
|  1  |  1  |  1  | 1 |

**P2** (2-state, neighbors: m_1=2, m_3=3):

|  L  |  S  |  R  | f |
|-----|-----|-----|---|
|  0  |  0  |  0  | 0 |
|  0  |  0  |  1  | 0 |
|  0  |  0  |  2  | 1 |
|  0  |  1  |  0  | 1 |
|  0  |  1  |  1  | 0 |
|  0  |  1  |  2  | 1 |
|  1  |  0  |  0  | 1 |
|  1  |  0  |  1  | 0 |
|  1  |  0  |  2  | 0 |
|  1  |  1  |  0  | 1 |
|  1  |  1  |  1  | 0 |
|  1  |  1  |  2  | 0 |

**P3** (3-state, neighbors: m_2=2, m_4=4):

|  L  |  S  |  R  | f |    |  L  |  S  |  R  | f |
|-----|-----|-----|---|----|-----|-----|-----|---|
|  0  |  0  |  0  | 0 |    |  1  |  0  |  0  | 1 |
|  0  |  0  |  1  | 1 |    |  1  |  0  |  1  | 0 |
|  0  |  0  |  2  | 1 |    |  1  |  0  |  2  | 2 |
|  0  |  0  |  3  | 0 |    |  1  |  0  |  3  | 0 |
|  0  |  1  |  0  | 2 |    |  1  |  1  |  0  | 1 |
|  0  |  1  |  1  | 2 |    |  1  |  1  |  1  | 0 |
|  0  |  1  |  2  | 2 |    |  1  |  1  |  2  | 0 |
|  0  |  1  |  3  | 0 |    |  1  |  1  |  3  | 1 |
|  0  |  2  |  0  | 2 |    |  1  |  2  |  0  | 2 |
|  0  |  2  |  1  | 2 |    |  1  |  2  |  1  | 0 |
|  0  |  2  |  2  | 2 |    |  1  |  2  |  2  | 2 |
|  0  |  2  |  3  | 0 |    |  1  |  2  |  3  | 1 |

**P4** (4-state, neighbors: m_3=3, m_0=2):

|  L  |  S  |  R  | f |    |  L  |  S  |  R  | f |    |  L  |  S  |  R  | f |
|-----|-----|-----|---|----|-----|-----|-----|---|----|-----|-----|-----|---|
|  0  |  0  |  0  | 0 |    |  1  |  0  |  0  | 0 |    |  2  |  0  |  0  | 1 |
|  0  |  0  |  1  | 0 |    |  1  |  0  |  1  | 0 |    |  2  |  0  |  1  | 1 |
|  0  |  1  |  0  | 2 |    |  1  |  1  |  0  | 0 |    |  2  |  1  |  0  | 1 |
|  0  |  1  |  1  | 2 |    |  1  |  1  |  1  | 0 |    |  2  |  1  |  1  | 1 |
|  0  |  2  |  0  | 2 |    |  1  |  2  |  0  | 0 |    |  2  |  2  |  0  | 3 |
|  0  |  2  |  1  | 2 |    |  1  |  2  |  1  | 0 |    |  2  |  2  |  1  | 2 |
|  0  |  3  |  0  | 0 |    |  1  |  3  |  0  | 3 |    |  2  |  3  |  0  | 3 |
|  0  |  3  |  1  | 0 |    |  1  |  3  |  1  | 0 |    |  2  |  3  |  1  | 0 |

## n = 6: state counts (2, 2, 2, 4, 3, 3), product 288

Transition tables are encoded in `verify_witnesses.py` (function `witness_n6`).
The state vector has three binary entries and one quaternary entry, as at n = 5.

## n = 7: state counts (3, 2, 2, 2, 3, 4, 3), product 864

Transition tables are encoded in `verify_witnesses.py` (function `witness_n7`).

## n = 8: state counts (2, 2, 3, 4, 3, 3, 2, 3), product 2592

Transition tables are encoded in `verify_witnesses.py` (function `witness_n8`).

# Architecture

Each of the four state vectors has three binary entries, one quaternary
entry and n - 4 ternary entries, so the product is
2^3 * 4 * 3^(n-4) = 32 * 3^(n-4). The positions differ from one n to the next.
At n = 5, 6 and 7 the three binary processors are consecutive on the ring. At
n = 5 the quaternary processor is adjacent to the binary block on one side and
separated from it by one ternary processor on the other. At n = 6 it is
adjacent to the block, with two ternary processors on the other side. At n = 7
one ternary processor separates it from the block on one side and two on the
other. At n = 8 the binary processors are at positions 0, 1 and 6 and are not
consecutive.

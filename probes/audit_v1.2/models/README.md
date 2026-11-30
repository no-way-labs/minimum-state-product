# Checks for v1.2: the model of the paper and Dijkstra's text

Added 2026-11-30. These files back the paragraph of the paper that compares
its six properties with the requirements of Dijkstra (1974), and the
subsection on Dijkstra's three solutions. Section 3, added later on the same
day, backs the proposition of the paper on the family (2,3,...,3) under
subset moves.

All commands start at the repository root. Each `.out` file is the output of
the command given for it, with one line `exit status: N` appended by the
shell. Both recorded exit statuses are 0. The output of the third command
has no such line. Tools of the recorded runs: Python 3.15.0, standard library
only. The first two commands take less than 10 s each, and the third takes
five minutes.

| File | Command |
|---|---|
| `ring_graph.py` | module used by the two scripts: configuration graph under the central daemon and the test of properties (1) to (6) |
| `one_privilege_counts.py`, `one_privilege_counts.out` | `python3 -B probes/audit_v1.2/models/one_privilege_counts.py > probes/audit_v1.2/models/one_privilege_counts.out` |
| `dijkstra_four_state.py`, `dijkstra_four_state.out` | `python3 -B probes/audit_v1.2/models/dijkstra_four_state.py > probes/audit_v1.2/models/dijkstra_four_state.out` |
| `subset_moves_sol3v1.py`, `subset_moves_sol3v1.out` | `python3 -B probes/audit_v1.2/models/subset_moves_sol3v1.py > probes/audit_v1.2/models/subset_moves_sol3v1.out` |

## 1. Configurations with exactly one privileged processor

Dijkstra (1974, p. 644) writes: "For the legitimate states, I have chosen
those states in which exactly one privilege is present." The paper takes a
set G of good configurations as part of the system, and for a valid system G
is the set of configurations of the only directed cycle. The script counts,
under the central daemon, the configurations with exactly one privileged
processor and the configurations on the cycle.

| System | n | one privileged processor | on the cycle |
|---|---|---|---|
| `witness_n3_p8.json` | 3 | 8 | 6 |
| `witness_n4_p24.json` | 4 | 16 | 16 |
| `witness_n5_p96.json` | 5 | 25 | 18 |
| `witness_n6_p288.json` | 6 | 58 | 35 |
| `witness_n7_p864.json` | 7 | 93 | 52 |
| `witness_n8_p2592.json` | 8 | 110 | 55 |
| `witness_n9_p7776.json` | 9 | 263 | 64 |
| `witness_n10_p23328.json` | 10 | 527 | 71 |
| Dijkstra, K states, K = n - 1 | 3, 4, 5 | 6, 21, 52 | 6, 12, 20 |
| Dijkstra, K states, K = n | 3, 4, 5 | 15, 40, 85 | 9, 16, 25 |
| Dijkstra, three states | 3, ..., 8 | 24, 36, 48, 60, 72, 84 | 12, 18, 24, 30, 36, 42 |

The output also has the 13 ternary-strip systems of `witnesses/`. Every system
of the output satisfies properties (1) to (6).

In the K-state solution each machine has one privilege, so that the first
count is the number of states with exactly one privilege in Dijkstra's sense.
In his three-state solution a machine other than the bottom and the top one
has two privileges with the same move, and the script counts privileged
processors.

A configuration with one privileged processor that is not on the cycle cannot
be reached from the cycle, because the move from a configuration of the cycle
leads to the next configuration of the cycle. With the set of all states with
exactly one privilege as the legitimate set, requirement (4) of Dijkstra
(p. 643; any legitimate state can be reached from any other) therefore fails
for the K-state solution with K = n = 4 (40 against 16), and for each row in
which the two counts differ.

## 2. Dijkstra's four-state solution as a ring

The script writes the four-state solution (p. 644) as a system of the paper on
the state vector (2, 4, ..., 4, 2): P_0 is the bottom machine and P_{n-1} the
top machine, the state of a four-state machine is 2x + up, the rule of P_0
does not depend on the state of P_{n-1}, and the rule of P_{n-1} does not
depend on the state of P_0. A four-state machine has two privileges,

- (A) if xS != xL then xS := non xS; upS := true,
- (B) if xS = xR and upS and non upR then upS := false,

and a rule of the paper is a function, so the system needs a choice when both
are present: tie-break A makes the move of (A), tie-break B the move of (B).

Result: for n = 3, 4, 5, 6 and for both tie-breaks the system satisfies
properties (1) to (6) under the central daemon. It has no configuration
without a privileged processor and one directed cycle, with 4(n - 1)
configurations (8, 12, 16, 20). The state product is 4^(n-1) (16, 64, 256,
1024).

Sources: Dijkstra 1974 (p. 644: "The neighbor relation between bottom and top
machines is not exploited; we may merge them into a single machine, which is
then also a four-state machine"); the 1985 seminar notes, p. 76 ("Dijkstra had
a [2,4,4,...,4,2] solution where the two processors on the ends don't look at
each other. Hence, this was actually a straight line solution as opposed to a
circular solution."), scan in `docs/arg_lcm/sources/stan-cs-85-1055.pdf`.

## 3. The family (2,3,...,3) under subset moves

The paper takes the rules of Dijkstra's three-state solution with every
comparison and every new value modulo the state count of the processor, on
the state vector (2,3,...,3). `subset_moves_sol3v1.py` builds this system with
the rule functions of `probes/verify_sol3v1_extended.py` and decides whether
it is valid in the subset-move model of the paper: in a configuration with
k > 0 privileged processors any nonempty subset of them moves in one step, and
a set G of good configurations has properties (1) to (5) with sequences and
cycles of such steps.

Criterion: such a set G exists if and only if the graph of subset steps has no
configuration without a successor and every strongly connected component that
contains a cycle consists of configurations with exactly one privileged
processor and contains a move of every processor. The docstring of the script
gives the argument. The script generates the 2^k - 1 successors of each
configuration one at a time and computes the strongly connected components
with an iterative form of Tarjan's algorithm; the edges are not stored.

Result of the recorded run (one process, limit of 180 s for one n):

| n | product 2·3^(n-1) | subset steps | components with a cycle | verdict | time |
|---|---|---|---|---|---|
| 3 | 18 | 28 | 1, with 7 configurations | valid | under 1 s |
| 4 | 54 | 170 | 1, with 10 | valid | under 1 s |
| 5 | 162 | 890 | 1, with 13 | valid | under 1 s |
| 6 | 486 | 4254 | 1, with 16 | valid | under 1 s |
| 7 | 1458 | 20162 | 1, with 19 | valid | under 1 s |
| 8 | 4374 | 94366 | 1, with 22 | valid | under 1 s |
| 9 | 13122 | 437170 | 1, with 25 | valid | under 1 s |
| 10 | 39366 | 2014542 | 1, with 28 | valid | 1 s |
| 11 | 118098 | 9251266 | 1, with 31 | valid | 3 s |
| 12 | 354294 | 42384446 | 1, with 34 | valid | 13 s |
| 13 | 1062882 | 193891538 | 1, with 37 | valid | 57 s |
| 14 | 3188646 | | | not finished within 180 s; no verdict | |

For each n from 3 to 13 the only component with a cycle is the good cycle of
3n - 2 configurations of the central-daemon model, each configuration of it
has one privileged processor, and every processor moves on it. Hence the
system is valid under subset moves and M_n^sub ≤ 2·3^(n-1) for 3 ≤ n ≤ 13.
This is a verification by enumeration for these n; there is no proof for
general n, and there is no verdict for n ≥ 14.

Controls of the same run: Dijkstra's three-state system for n = 3, ..., 8 and
the system on (2,2,2,2) with two cycles of 8 configurations are valid under
subset moves; the stored systems on (2,2,2,3) and on (2,2,2,3,4) are not. For
the controls and for the family with n ≤ 9 the verdicts agree with
`check_subset` of `probes/audit_v1.2/encoding/models_1985.py`, which stores
the whole graph, and the verdict under the central daemon agrees with
`classify` of `probes/audit_v1.2/encoding/common.py`.

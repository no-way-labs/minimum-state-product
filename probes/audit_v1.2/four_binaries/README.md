# Checks for the theorem on four cyclically consecutive binary processors

Statement checked: n >= 5, state vector with four cyclically consecutive
entries 2, central daemon; then no set G satisfies properties (1) to (5).
The proof is in the paper (`paper/main.tex`, subsection "Four cyclically
consecutive binary processors", label `sec:lower-four-binaries`) and does not
depend on these scripts. Both scripts are exact (integers, no solver, no
bound on cycle length), Python 3 standard library only, one process.

## Commands

Run from the root of the repository (bash or zsh).

```
D=probes/audit_v1.2/four_binaries
nice -n 19 python3 $D/local_algebra.py            | tee $D/local_algebra.out
for v in 2,2,2,2,2 3,2,2,2,2 4,2,2,2,2 2,2,2,2,2,2 3,2,2,2,2,2 3,2,2,2,2,3; do
  nice -n 19 python3 $D/end_to_end.py $v 500      | tee $D/end_to_end_${v//,/}.out
done
nice -n 19 python3 $D/end_to_end.py 5,2,2,2,2 240 | tee $D/end_to_end_52222.out   # sample, time limit
nice -n 19 python3 $D/end_to_end.py 4,2,2,2,3 300 control | tee $D/control_42223.out
```

Exit code 0 means every check passed (for `control`, it is always 0).

## local_algebra.py

Block P_1..P_4, x = P_0, y = P_5 (the same processor when n = 5).

1. Simulates the LR and the RL traversal for every block (a,u,v,d), outer
   processors with 2, 3 or 4 states, n in {5,6,7,8} (18432 traversals) and
   compares the entries of P_2 and P_3 with the tables of Step 4.
2. For each phase (p,q): all sets of traversal descriptors (direction, block)
   that contain both phases. 258300 sets with both directions: 0 consistent.
   1800 sets with one direction: 144 consistent; on each, the value of P_1
   (LR) or P_4 (RL) before a traversal is fixed by the phase and opposite in
   the two phases.
3. On each consistent LR set: in each phase exactly one value of P_1 leaves
   P_2 unprivileged, and after a move of P_1 the context of P_2 is a flip
   entry (P_1 does not move outside traversals).
4. 36864 lifted traversals (LR, and the mirror image for RL): the four moves
   are flip entries fixed by the traversal and by the P_2 entries of the other
   phase, the result is g_5 with P_2 flipped, and at U both P_1 and P_4 are
   privileged.
5. For 5 <= n <= 200: the processors that see coordinate 2 are P_1, P_2, P_3.

## end_to_end.py

Depth-first enumeration of every cycle through 0^n whose rule entries are
single-valued and on which every processor moves. For each cycle and each
block of four cyclically consecutive binary processors: every move of P_2 and
P_3 lies in a traversal window, windows are disjoint, phases alternate, one
direction only, P_1 tied to the phase and moving only in traversals (after a
reflection if the direction is RL), the walk W is built, every move of W is an
entry of the cycle's dictionary, W is closed, and U has P_1 and P_4 privileged
and is not on the cycle.

| state vector | complete | cycles | (cycle, block) pairs | failed |
|---|---|---|---|---|
| (2,2,2,2,2) | yes | 10 | 50 | 0 |
| (3,2,2,2,2) | yes | 116 | 116 | 0 |
| (4,2,2,2,2) | yes | 5190 | 5190 | 0 |
| (2,2,2,2,2,2) | yes | 12 | 72 | 0 |
| (3,2,2,2,2,2) | yes | 136 | 272 | 0 |
| (3,2,2,2,2,3) | yes | 9512 | 9512 | 0 |
| (5,2,2,2,2) | no (240 s limit, sample) | 247388 | 247388 | 0 |

Negative control `control_42223.out`: block forced to P_1..P_4 on (4,2,2,2,3),
where P_4 has three states; 253644 of 348736 sampled cycles fail a check, so
the checks are not vacuous.

## count_classes.py

```
python3 probes/audit_v1.2/four_binaries/count_classes.py > probes/audit_v1.2/four_binaries/count_classes.out
```

For n = 5, ..., 8 the script lists the state vectors with entries at least 2
and product below 32·3^(n-4), one for each class under rotation and
reflection, and counts the classes with four cyclically consecutive entries 2,
which the theorem excludes.

| n | bound | classes | excluded by the theorem | others |
|---|---|---|---|---|
| 5 | 96 | 6 | 4 | 2 |
| 6 | 288 | 22 | 11 | 11 |
| 7 | 864 | 77 | 39 | 38 |
| 8 | 2592 | 343 | 159 | 184 |

The paper quotes the row n = 7 in its list of open problems.

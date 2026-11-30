"""Dijkstra's four-state solution as a ring system in the model of the paper.

Dijkstra (1974, p. 644): each machine has two booleans x and up; up = true
for the bottom machine and up = false for the top machine, so these two
machines have two states.  The privileges are

  bottom machine:  if xS = xR and non upR then xS := non xS
  top machine:     if xS != xL then xS := non xS
  other machines:  (A) if xS != xL then xS := non xS; upS := true
                   (B) if xS = xR and upS and non upR then upS := false

On a ring of n processors the bottom machine is P_0 and the top machine is
P_{n-1}; the state vector is (2, 4, ..., 4, 2) with product 4^(n-1).  The
state of a four-state machine is coded as 2 x + up.  The rule of P_0 does not
depend on its left neighbour P_{n-1}, and the rule of P_{n-1} does not depend
on its right neighbour P_0.

A rule of the paper is a function, so a four-state machine at which both
privileges are present needs a tie-break.  Both are run:
  tie-break A: the move of (A) is made;
  tie-break B: the move of (B) is made.

For n = 3, ..., 6 and both tie-breaks the script tests properties (1) to (6)
under the central daemon by enumeration of all configurations.

Run from the repository root:
    python3 probes/audit_v1.2/models/dijkstra_four_state.py
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from ring_graph import analyse  # noqa: E402


def four_state(n, tie):
    def xu(i, s):
        if i == 0:
            return s, 1
        if i == n - 1:
            return s, 0
        return s >> 1, s & 1

    def f(i, left, s, right):
        x, up = xu(i, s)
        if i == 0:
            xr, upr = xu(1, right)
            return 1 - x if (x == xr and not upr) else s
        xl, _ = xu(i - 1, left)
        if i == n - 1:
            return 1 - x if x != xl else s
        xr, upr = xu(i + 1, right)
        a = x != xl
        b = x == xr and up == 1 and upr == 0
        if a and (tie == "A" or not b):
            return 2 * (1 - x) + 1
        if b:
            return 2 * x
        return s

    return [2] + [4] * (n - 2) + [2], f


def main():
    ok = True
    for n in range(3, 7):
        for tie in "AB":
            ms, f = four_state(n, tie)
            r = analyse(ms, f)
            ok &= r["valid"]
            print("n=%d ms=%s tie-break %s: configs=%d product=4^%d=%d "
                  "deadlocks=%d cycles=%s one_privilege=%d valid=%s"
                  % (n, tuple(ms), tie, r["configs"], n - 1, 4 ** (n - 1),
                     r["deadlocks"], r["components"], r["one_privilege"],
                     r["valid"]))
    print()
    print("all eight systems valid on properties (1) to (6): %s" % ok)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())

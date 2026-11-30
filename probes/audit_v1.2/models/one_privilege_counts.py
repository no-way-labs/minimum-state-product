"""Configurations with exactly one privileged processor against good
configurations.

Dijkstra (1974, p. 644) takes as legitimate the states in which exactly one
privilege is present.  The paper takes a set G of good configurations as part
of the system; for a valid system G is the set of configurations of the only
directed cycle.  This script counts both sets, under the central daemon, for

  A. the stored systems of witnesses/ (n = 3, ..., 10 and the ternary strips);
  B. Dijkstra's K-state solution on n processors,
       f_0(l, s, r) = s + 1 mod K if l = s, else s;
       f_i(l, s, r) = l                       for 1 <= i <= n - 1
     (a move of P_i, i >= 1, is present exactly when l != s);
  C. Dijkstra's three-state solution on n processors, in the form of the
     1985 notes (p. 68), states modulo 3:
       f_0(l, s, r)     = s - 1 if s + 1 = r, else s;
       f_i(l, s, r)     = s + 1 if s + 1 = l or s + 1 = r, else s  (0 < i < n-1);
       f_{n-1}(l, s, r) = l + 1 if l = r and l + 1 != s, else s.

Column `valid` says whether properties (1) to (6) hold; `good` is the number
of configurations on directed cycles, which for a valid system is the number
of good configurations.

Run from the repository root:
    python3 probes/audit_v1.2/models/one_privilege_counts.py
"""
import glob
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, "..", "..", ".."))
sys.path.insert(0, HERE)
from ring_graph import analyse, load_json  # noqa: E402


def dijkstra_k(n, K):
    def f(i, left, s, right):
        if i == 0:
            return (s + 1) % K if left == s else s
        return left
    return [K] * n, f


def dijkstra_3(n):
    def f(i, left, s, right):
        if i == 0:
            return (s - 1) % 3 if (s + 1) % 3 == right else s
        if i == n - 1:
            return (left + 1) % 3 if (left == right and (left + 1) % 3 != s) else s
        if (s + 1) % 3 == left or (s + 1) % 3 == right:
            return (s + 1) % 3
        return s
    return [3] * n, f


def line(name, ms, f):
    r = analyse(ms, f)
    print("%-28s n=%2d configs=%6d one_privilege=%5d good=%4d valid=%s"
          % (name, len(ms), r["configs"], r["one_privilege"], r["cyclic"],
             r["valid"]))
    return r


def main():
    ok = True
    print("A. stored systems (witnesses/)")
    names = ["witness_n3_p8.json", "witness_n4_p24.json"]
    names += ["witness_n%d_p%d.json" % (n, 32 * 3 ** (n - 4))
              for n in range(5, 11)]
    names += sorted(os.path.basename(p) for p in
                    glob.glob(os.path.join(ROOT, "witnesses", "strip_*.json")))
    for name in names:
        ms, f = load_json(os.path.join(ROOT, "witnesses", name))
        ok &= line(name, ms, f)["valid"]
    print()
    print("B. Dijkstra's K-state solution")
    for n, K in ((3, 2), (4, 3), (5, 4), (3, 3), (4, 4), (5, 5)):
        ok &= line("K-state n=%d K=%d" % (n, K), *dijkstra_k(n, K))["valid"]
    print()
    print("C. Dijkstra's three-state solution")
    for n in range(3, 9):
        ok &= line("three-state n=%d" % n, *dijkstra_3(n))["valid"]
    print()
    print("all systems valid on properties (1) to (6): %s" % ok)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""Classes of state vectors below 32*3^(n-4) and the four-binaries theorem.

For n = 5, ..., 8 the script lists the state vectors of length n with all
entries at least 2 and product below 32*3^(n-4), one for each class under
rotation and reflection of the ring, and counts the classes that have four
cyclically consecutive entries equal to 2.  The theorem of the paper on four
cyclically consecutive binary processors excludes exactly these classes; the
other classes are the ones that a search has to decide.

Standard library only.  Usage:
  python3 probes/audit_v1.2/four_binaries/count_classes.py
"""


def vectors(n, bound):
    """All vectors of length n with entries >= 2 and product < bound."""
    out = []

    def rec(prefix, prod):
        k = n - len(prefix)
        if k == 0:
            out.append(tuple(prefix))
            return
        m = 2
        while prod * m * 2 ** (k - 1) < bound:
            rec(prefix + [m], prod * m)
            m += 1

    rec([], 1)
    return out


def canonical(v):
    n = len(v)
    forms = []
    for w in (v, v[::-1]):
        for s in range(n):
            forms.append(w[s:] + w[:s])
    return min(forms)


def four_binaries(v):
    n = len(v)
    return any(all(v[(j + t) % n] == 2 for t in range(4)) for j in range(n))


def main():
    print("n  bound  classes  with four consecutive 2s  others  multisets")
    for n in range(5, 9):
        bound = 32 * 3 ** (n - 4)
        classes = sorted({canonical(v) for v in vectors(n, bound)})
        hit = [c for c in classes if four_binaries(c)]
        multisets = {tuple(sorted(c)) for c in classes}
        print("%d  %5d  %7d  %24d  %6d  %9d" % (
            n, bound, len(classes), len(hit), len(classes) - len(hit), len(multisets)))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""defcheck.py: direct check of the definition of a valid system.

No SAT solver and no encoding.  The configuration graph is built explicitly
and the definition is evaluated on it.

Definition.  A ring of n sites; site i has m[i] >= 2 states and a rule
f_i(left, self, right) -> new self, where left is the state of site i-1 and
right the state of site i+1 (indices mod n).  A site is privileged at a
configuration when its rule changes its value.  The configuration graph has
all prod(m) configurations as vertices and one edge c -> c' for each site
that is privileged at c (c' is c with that site replaced by its new value).
The system is VALID when the graph has no sink, has exactly one directed
cycle, and every site fires on some edge of that cycle.

A system is a dict  (i, left, self, right) -> new self  that is total on the
neighbourhoods.

The number of directed cycles is computed in two unrelated ways and the two
results must agree (otherwise AssertionError):

  1. strongly connected components (Tarjan): the graph has exactly one
     directed cycle iff exactly one component has more than one vertex and
     that component has as many internal edges as vertices.  (No self-loops
     exist, a firing changes the configuration.  A strongly connected graph
     with more edges than vertices has a vertex with two outgoing edges, and
     each of the two lies on a cycle.)
  2. peeling: delete, until nothing changes, every vertex with no incoming
     edge or no outgoing edge among the remaining vertices.  The remaining
     vertices are those lying on a path from a cycle to a cycle.  There is
     exactly one cycle iff the remainder is not empty, each of its vertices
     has exactly one outgoing edge inside it, and following these edges from
     one vertex visits all of it.

Usage as a program:  defcheck.py M RULES
  M      state vector, for example 2,2,2,3
  RULES  one string of digits per site, separated by '/', the outputs
         f_i(a, x, b) listed with (a, x, b) in lexicographic order
"""
import itertools
import sys


def neighbourhoods(m):
    n = len(m)
    return [(i, a, x, b)
            for i in range(n)
            for a in range(m[(i - 1) % n])
            for x in range(m[i])
            for b in range(m[(i + 1) % n])]


def config_graph(m, f):
    """Vertices and successor lists [(site, successor), ...] of the graph."""
    n = len(m)
    verts = list(itertools.product(*[range(k) for k in m]))
    succ = {}
    for c in verts:
        out = []
        for i in range(n):
            x = c[i]
            y = f[(i, c[(i - 1) % n], x, c[(i + 1) % n])]
            if not (isinstance(y, int) and 0 <= y < m[i]):
                raise ValueError("rule value out of range at site %d" % i)
            if y != x:
                out.append((i, c[:i] + (y,) + c[i + 1:]))
        succ[c] = out
    return verts, succ


def strongly_connected_components(verts, succ):
    index, low, on, stack, comps = {}, {}, set(), [], []
    counter = [0]
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 20 * len(verts) + 1000))

    def visit(v):
        index[v] = low[v] = counter[0]
        counter[0] += 1
        stack.append(v)
        on.add(v)
        for _, t in succ[v]:
            if t not in index:
                visit(t)
                low[v] = min(low[v], low[t])
            elif t in on:
                low[v] = min(low[v], index[t])
        if low[v] == index[v]:
            comp = []
            while True:
                t = stack.pop()
                on.discard(t)
                comp.append(t)
                if t == v:
                    break
            comps.append(comp)

    for v in verts:
        if v not in index:
            visit(v)
    return comps


def cycles_by_scc(verts, succ):
    """(k, S): k = 0, 1 or 2 (2 = two or more directed cycles); S = vertex
    set of the cycle when k == 1."""
    big = [set(c) for c in strongly_connected_components(verts, succ)
           if len(c) > 1]
    if not big:
        return 0, None
    if len(big) > 1:
        return 2, None
    comp = big[0]
    edges = sum(1 for v in comp for _, t in succ[v] if t in comp)
    return (1, comp) if edges == len(comp) else (2, None)


def cycles_by_peeling(verts, succ):
    """Same result as cycles_by_scc, by a different method."""
    alive = set(verts)
    changed = True
    while changed:
        changed = False
        has_pred = set()
        for v in alive:
            for _, t in succ[v]:
                if t in alive:
                    has_pred.add(t)
        for v in list(alive):
            if v not in has_pred or not any(t in alive for _, t in succ[v]):
                alive.discard(v)
                changed = True
    if not alive:
        return 0, None
    for v in alive:
        if sum(1 for _, t in succ[v] if t in alive) != 1:
            return 2, None
    start = min(alive)
    c, steps = start, 0
    while True:
        (c,) = [t for _, t in succ[c] if t in alive]
        steps += 1
        if c == start:
            break
    return (1, alive) if steps == len(alive) else (2, None)


def check(m, f):
    """Returns (ok, message, cycle).  cycle is the list of configurations of
    the unique directed cycle, in order, when there is exactly one."""
    m = tuple(m)
    n = len(m)
    if n < 3 or min(m) < 2:
        raise ValueError("need at least 3 sites with at least 2 states each")
    if set(f) != set(neighbourhoods(m)):
        return False, "the rule table is not total on the neighbourhoods", None
    verts, succ = config_graph(m, f)
    for c in verts:
        if not succ[c]:
            return False, "sink at %s" % (c,), None
    k1, comp = cycles_by_scc(verts, succ)
    k2, core = cycles_by_peeling(verts, succ)
    if k1 != k2 or comp != core:
        raise AssertionError("the two cycle counts disagree: %r %r" % (k1, k2))
    if k1 == 0:
        return False, "no directed cycle", None
    if k1 == 2:
        return False, "more than one directed cycle", None
    start = min(comp)
    cycle, sites, c = [], set(), start
    while True:
        cycle.append(c)
        ((i, c),) = [(i, t) for i, t in succ[c] if t in comp]
        sites.add(i)
        if c == start:
            break
    if len(cycle) != len(comp):
        raise AssertionError("cycle walk does not cover the component")
    if sites != set(range(n)):
        return False, "sites %s never fire on the cycle" % sorted(
            set(range(n)) - sites), cycle
    return True, "valid", cycle


# ---------------------------------------------------------------------------
# Transformations that the definition is claimed to be invariant under.

def rotate(m, f, k):
    """New site j is old site j + k."""
    n = len(m)
    m2 = tuple(m[(j + k) % n] for j in range(n))
    f2 = {(j, a, x, b): f[((j + k) % n, a, x, b)]
          for (j, a, x, b) in neighbourhoods(m2)}
    return m2, f2


def reflect(m, f):
    """New site j is old site -j; left and right neighbours swap."""
    n = len(m)
    m2 = tuple(m[(-j) % n] for j in range(n))
    f2 = {(j, a, x, b): f[((-j) % n, b, x, a)]
          for (j, a, x, b) in neighbourhoods(m2)}
    return m2, f2


def relabel(m, f, perms):
    """perms[i][old state] = new state at site i."""
    n = len(m)
    f2 = {}
    for (i, a, x, b), y in f.items():
        pl, pi, pr = perms[(i - 1) % n], perms[i], perms[(i + 1) % n]
        f2[(i, pl[a], pi[x], pr[b])] = pi[y]
    return tuple(m), f2


def dihedral_class(v):
    """All rotations and reflections of the vector."""
    n = len(v)
    out = set()
    for q in (tuple(v), tuple(reversed(v))):
        for r in range(n):
            out.add(q[r:] + q[:r])
    return out


def canonical(v):
    return min(dihedral_class(v))


# ---------------------------------------------------------------------------
# Text form of a system: per site the outputs in lexicographic (a, x, b) order.

def to_text(m, f):
    n = len(m)
    parts = []
    for i in range(n):
        parts.append("".join(str(f[(i, a, x, b)])
                             for a in range(m[(i - 1) % n])
                             for x in range(m[i])
                             for b in range(m[(i + 1) % n])))
    return "/".join(parts)


def from_text(m, text):
    n = len(m)
    parts = text.replace(" ", "/").split("/")
    if len(parts) != n:
        raise ValueError("expected %d site tables" % n)
    f = {}
    for i in range(n):
        keys = [(i, a, x, b)
                for a in range(m[(i - 1) % n])
                for x in range(m[i])
                for b in range(m[(i + 1) % n])]
        if len(parts[i]) != len(keys):
            raise ValueError("site %d: expected %d outputs" % (i, len(keys)))
        for key, ch in zip(keys, parts[i]):
            f[key] = int(ch)
    return f


def main():
    if len(sys.argv) != 3:
        sys.stderr.write(__doc__)
        return 2
    m = tuple(int(x) for x in sys.argv[1].split(","))
    ok, msg, cycle = check(m, from_text(m, sys.argv[2]))
    print("%s (%s)%s" % ("VALID" if ok else "NOT VALID", msg,
                         "" if cycle is None else " cycle length %d" % len(cycle)))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())

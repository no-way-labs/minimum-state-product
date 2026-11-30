"""Enumeration of the configuration graph of a ring system under the central
daemon, and the test of properties (1) to (6) of the paper.

A system is a state vector ms and a function f(i, left, self, right) that
returns the next state of processor i.  Processor i is privileged at a
configuration c when f(i, c[i-1], c[i], c[i+1]) != c[i].

analyse(ms, f) returns a dictionary with
  configs        number of configurations
  deadlocks      configurations without a privileged processor
  one_privilege  configurations with exactly one privileged processor
  cyclic         configurations that lie on a directed cycle of single moves
  components     sizes of the strongly connected components with a cycle
  valid          True when properties (1) to (6) hold for some set G

Properties (1) to (6) hold for some set G exactly when there is no deadlock,
the configurations on directed cycles form one strongly connected component,
each of them has exactly one privileged processor (the component is then a
single directed cycle), and every processor moves on that cycle.  G is then
the set of configurations of the cycle, and `cyclic` is the number of good
configurations.

Standard library only.
"""
import itertools
import json


def analyse(ms, f):
    n = len(ms)
    confs = list(itertools.product(*[range(m) for m in ms]))
    idx = {c: k for k, c in enumerate(confs)}
    N = len(confs)
    priv = []
    succ = []
    for c in confs:
        p = []
        s = []
        for i in range(n):
            y = f(i, c[i - 1], c[i], c[(i + 1) % n])
            if y != c[i]:
                d = list(c)
                d[i] = y
                p.append(i)
                s.append(idx[tuple(d)])
        priv.append(p)
        succ.append(s)

    # Tarjan's algorithm, iterative.
    index = [-1] * N
    low = [0] * N
    on = [False] * N
    comp = [-1] * N
    stack = []
    sizes = []
    counter = 0
    for r in range(N):
        if index[r] != -1:
            continue
        index[r] = low[r] = counter
        counter += 1
        stack.append(r)
        on[r] = True
        work = [(r, 0)]
        while work:
            v, k = work[-1]
            if k < len(succ[v]):
                work[-1] = (v, k + 1)
                w = succ[v][k]
                if index[w] == -1:
                    index[w] = low[w] = counter
                    counter += 1
                    stack.append(w)
                    on[w] = True
                    work.append((w, 0))
                elif on[w]:
                    low[v] = min(low[v], index[w])
            else:
                work.pop()
                if work:
                    u = work[-1][0]
                    low[u] = min(low[u], low[v])
                if low[v] == index[v]:
                    size = 0
                    while True:
                        w = stack.pop()
                        on[w] = False
                        comp[w] = len(sizes)
                        size += 1
                        if w == v:
                            break
                    sizes.append(size)

    # A move changes the configuration, so there is no loop at a vertex and a
    # vertex lies on a directed cycle exactly when its component has more
    # than one vertex.
    cyclic = [v for v in range(N) if sizes[comp[v]] > 1]
    comps = sorted(set(comp[v] for v in cyclic))
    deadlocks = sum(1 for p in priv if not p)
    one = sum(1 for p in priv if len(p) == 1)
    valid = (deadlocks == 0 and len(comps) == 1
             and all(len(priv[v]) == 1 for v in cyclic)
             and set(priv[v][0] for v in cyclic) == set(range(n)))
    return {
        "configs": N,
        "deadlocks": deadlocks,
        "one_privilege": one,
        "cyclic": len(cyclic),
        "components": sorted(sizes[k] for k in comps),
        "valid": valid,
    }


def load_json(path):
    with open(path) as fh:
        d = json.load(fh)
    rules = d["rules"]

    def f(i, left, s, right):
        return rules[i]["%d,%d,%d" % (left, s, right)]

    return d["ms"], f

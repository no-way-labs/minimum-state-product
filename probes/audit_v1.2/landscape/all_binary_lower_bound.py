#!/usr/bin/env python3
"""The all-binary state vector (2, ..., 2): complete SAT runs and the bad cycle of single moves.

Part A.  Complete SAT decision for "the vector admits a valid system" on
(2, ..., 2) for n = 4..10, with the repository encoder
probes/satlab/sat_valid_system.py (function decide, rank width
ceil(log2(prod m)), so that the encoding is complete) and kissat.
Controls, where a valid system exists: (2,2,2) at n = 3 and (2,2,2,3) at n = 4;
every model is re-checked by sat_valid_system.verify.
The encoder and the decision function are used unchanged.  This wrapper only
keeps the DIMACS text in memory and passes it to kissat on standard input, so
that the run needs no writable directory.  The same runs with files on disk:
    python3 probes/satlab/sat_valid_system.py 2,2,2,2
    ... (one call for each vector)

Part B.  The necessity argument of Tchuente (1981), Proposition 2.1, checked
for n = 4..12.  In a valid all-binary system with n >= 5 the good cycle is,
up to relabelling, the cycle of 2n configurations from 0^n with movers
0, 1, ..., n-1, 0, 1, ..., n-1.  That cycle fixes, for every site, the views
at which the site is privileged and the views at which it is not ("forced").
From 0 1^(n-2) 0 the single moves by sites 1, ..., n-3, 0, n-1, n-2 (Tchuente's
sequence of activations, each of one machine), applied twice, are checked to
be forced-privileged and to return to the start, and one configuration on the
walk is checked to have two forced-privileged sites.

Part C.  Dijkstra's K-state ring with K = n - 1 under single moves (central
daemon) and under moves of any nonempty subset of the privileged sites (the
model of the 1985 seminar report, p. 67).

Usage (needs kissat on PATH; standard library only):
  python3 probes/audit_v1.2/landscape/all_binary_lower_bound.py > probes/audit_v1.2/landscape/all_binary_lower_bound.out
"""
import hashlib
import io
import itertools
import math
import os
import subprocess
import sys
import types

HERE = os.path.dirname(os.path.abspath(__file__))
R = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
sys.path.insert(0, os.path.join(R, 'probes', 'satlab'))
import sat_valid_system as svs  # noqa: E402

# ---------------------------------------------------------------- in-memory files for the encoder
FILES = {}
CNF_INFO = {}


class _MemFile(io.StringIO):
    def close(self):
        self.final = self.getvalue()
        super().close()


def _open(path, mode='r'):
    if 'w' in mode:
        f = _MemFile()
        FILES[path] = f
        return f
    return io.StringIO(FILES[path].final)


def _run(cmd, capture_output=True, text=True):
    path = cmd[-1]
    cnf = FILES[path].final
    CNF_INFO['last'] = (hashlib.sha256(cnf.encode()).hexdigest()[:16], len(cnf))
    return subprocess.run(cmd[:-1], input=cnf, capture_output=True, text=True)


svs.open = _open
svs.os = types.SimpleNamespace(
    remove=lambda p: FILES.pop(p, None), getpid=os.getpid, environ=os.environ,
    path=types.SimpleNamespace(join=os.path.join, basename=os.path.basename, exists=lambda p: p in FILES))
svs.subprocess = types.SimpleNamespace(run=_run)

ver = subprocess.run(['kissat', '--version'], capture_output=True, text=True).stdout.strip()
print('all_binary_lower_bound.py   kissat %s, python %s' % (ver, sys.version.split()[0]))
print()
print('Part A. Complete SAT runs (sat_valid_system.decide, connected model, central daemon)')
runs = [('control', (2, 2, 2)), ('control', (2, 2, 2, 3))] + [('all-binary', tuple([2] * n)) for n in range(4, 11)]
for kind, ms in runs:
    res = svs.decide(ms)
    sha, size = CNF_INFO['last']
    extra = ''
    if res['status'].startswith('SAT'):
        extra = ' verified=%s cycle_length=%s' % (res.get('verified'), res.get('cycle_length'))
    print('   %-10s n=%-2d ms=%-22s product=%-5d bits=%-2d complete=%s vars=%d clauses=%d cnf_sha256[:16]=%s solve_s=%s status=%s%s' % (
        kind, len(ms), ','.join(map(str, ms)), math.prod(ms),
        res['bits'], res['complete'], res['vars'], res['clauses'], sha, res['solve_s'], res['status'], extra))

# ---------------------------------------------------------------- Part B
print()
print('Part B. Forced table of the unidirectional good cycle and the walk of single moves 1, ..., n-3, 0, n-1, n-2 (twice)')


def forced_table(n):
    """Good cycle from 0^n with movers 0..n-1 twice.  Returns {(site, view): privileged?}."""
    tab = {}
    c = [0] * n
    for t in range(2 * n):
        mover = t % n
        for i in range(n):
            view = (c[(i - 1) % n], c[i], c[(i + 1) % n])
            val = (i == mover)
            assert tab.get((i, view), val) == val, 'inconsistent forced table'
            tab[(i, view)] = val
        c[mover] ^= 1
    assert c == [0] * n
    return tab


for n in range(4, 13):
    tab = forced_table(n)
    c = [0] + [1] * (n - 2) + [0]
    start = list(c)
    seq = list(range(1, n - 2)) + [0, n - 1, n - 2]
    allforced = True
    two = None
    visited = []
    for _ in range(2):
        for i in seq:
            if tab.get((i, (c[(i - 1) % n], c[i], c[(i + 1) % n]))) is not True:
                allforced = False
            fe = [j for j in range(n) if tab.get((j, (c[(j - 1) % n], c[j], c[(j + 1) % n]))) is True]
            if len(fe) >= 2 and two is None:
                two = (''.join(map(str, c)), fe)
            visited.append(tuple(c))
            c[i] ^= 1
    print('   n=%-2d moves %-2d closed=%s every mover forced-privileged=%s distinct configurations=%d first configuration with two forced-privileged sites: %s' % (
        n, len(visited), c == start, allforced, len(set(visited)), two))

# ---------------------------------------------------------------- Part C
print()
print('Part C. Dijkstra K-state ring, K = n - 1: single moves against subset moves')


def check(ms, f, subset):
    """Validity without the connectedness requirement: no deadlock, every configuration that is
    reachable from a cycle of the move graph has one privileged site, every such cycle is fair."""
    n = len(ms)
    configs = list(itertools.product(*[range(m) for m in ms]))
    index = {c: k for k, c in enumerate(configs)}
    succ = []
    priv = []
    for c in configs:
        en = [i for i in range(n) if f(i, c[(i - 1) % n], c[i], c[(i + 1) % n]) != c[i]]
        priv.append(en)
        if not en:
            return dict(deadlock=True)
        groups = [(i,) for i in en]
        if subset:
            groups = [g for r in range(1, len(en) + 1) for g in itertools.combinations(en, r)]
        out = []
        for g in groups:
            d = list(c)
            for i in g:
                d[i] = f(i, c[(i - 1) % n], c[i], c[(i + 1) % n])
            out.append((g, index[tuple(d)]))
        succ.append(out)
    indeg = [0] * len(configs)
    for out in succ:
        for _, d in out:
            indeg[d] += 1
    alive = [True] * len(configs)
    stack = [k for k in range(len(configs)) if indeg[k] == 0]
    while stack:
        k = stack.pop()
        alive[k] = False
        for _, d in succ[k]:
            indeg[d] -= 1
            if indeg[d] == 0:
                stack.append(d)
    core = [k for k in range(len(configs)) if alive[k]]
    multi = [k for k in core if len(priv[k]) != 1]
    res = dict(deadlock=False, core=len(core), core_with_several_privileges=len(multi))
    if multi:
        res['example'] = ''.join(map(str, configs[multi[0]]))
        res['valid'] = False
        return res
    seen = set()
    cycles = 0
    fair = True
    for k in core:
        if k in seen:
            continue
        cycles += 1
        movers = set()
        x = k
        while x not in seen:
            seen.add(x)
            movers.update(succ[x][0][0])
            x = succ[x][0][1]
        fair = fair and movers == set(range(n))
    res.update(cycles=cycles, fair=fair, valid=fair)
    return res


def dijkstra(K):
    def f(i, x, y, z):
        if i == 0:
            return (y + 1) % K if x == y else y
        return x
    return f


for n, K in ((3, 2), (4, 3), (5, 4), (4, 4)):
    ms = [K] * n
    print('   n=%d K=%d single moves: %s' % (n, K, check(ms, dijkstra(K), False)))
    print('   n=%d K=%d subset moves: %s' % (n, K, check(ms, dijkstra(K), True)))

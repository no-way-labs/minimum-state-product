"""Reference implementation of the two detectors of the companion note (sec:detector,
app:detector), written from the definitions printed there.  Standard library
only.  No code of the repository is imported.

Objects
-------
A state vector ms = (m_0, ..., m_{n-1}); a configuration is a tuple c with
0 <= c[i] < ms[i]; indices of sites are taken modulo n.

A candidate good cycle gc = [c_0, ..., c_{L-1}] (def:record) is a closed
sequence of distinct configurations in which c_k and c_{k+1} differ at exactly
one site mov_k, every site occurs among the mov_k, and the dictionary read off
the cycle is consistent.

A rule dictionary is a dict {(p, l, s, r): out}: at site p, with left state l,
own state s and right state r, the rule writes out.  An entry with out != s is
a move entry.

Lifted-defect graph (app:detector-vertex, app:detector-edges)
-------------------------------------------------------------
Input: gc and a dictionary delta that contains detOf(gc).
V_q    = set of states that site q takes on gc.
Vertex = (k, q, a) with a in V_q, a != c_k[q], and c_k[q:=a] not on gc.
pi(k, q, a) = c_k[q:=a].
Edges out of v = (k, q, a), x = pi(v): for every site p at which delta has a
move entry b = delta[(p, x[p-1], x[p], x[p+1])] != x[p], put x' = x[p:=b].
  * x' on gc: no edge.
  * p == mov_k and p not in {q-1, q, q+1}: edge v -> (k+1, q, a), type transport.
  * p in {q-1, q, q+1}: edge v -> the vertex with projection x' that has the
    least step index k' (no edge if no vertex projects to x'); type c_self,
    c_left, c_right for p = q, q-1, q+1.
(No other case can occur; lifted_graph() raises if one does.)
"""
import itertools
from collections import defaultdict


# ------------------------------------------------------------------ cycles
def movers_of(cycle):
    L = len(cycle)
    out = []
    for k in range(L):
        a, b = cycle[k], cycle[(k + 1) % L]
        d = [i for i in range(len(a)) if a[i] != b[i]]
        out.append(d[0] if len(d) == 1 else None)
    return out


def det_of(cycle):
    """Dictionary read off the cycle.  Returns (dict, number of conflicts)."""
    L = len(cycle)
    n = len(cycle[0])
    det = {}
    conflicts = 0
    for k in range(L):
        c, nx = cycle[k], cycle[(k + 1) % L]
        for p in range(n):
            key = (p, c[p - 1], c[p], c[(p + 1) % n])
            if key in det and det[key] != nx[p]:
                conflicts += 1
            else:
                det[key] = nx[p]
    return det, conflicts


def is_candidate_cycle(ms, cycle):
    """def:record.  Returns (ok, report)."""
    n = len(ms)
    cyc = [tuple(c) for c in cycle]
    L = len(cyc)
    in_range = all(len(c) == n and all(0 <= c[i] < ms[i] for i in range(n)) for c in cyc)
    distinct = len(set(cyc)) == L
    mov = movers_of(cyc)
    single = None not in mov
    det, conflicts = det_of(cyc)
    fair = single and set(mov) == set(range(n))
    ok = bool(in_range and distinct and single and conflicts == 0 and fair)
    return ok, {'in_range': in_range, 'distinct': distinct, 'single_site_steps': single,
                'dictionary_conflicts': conflicts, 'fair': fair}


def n_rule_entries(ms):
    n = len(ms)
    return sum(ms[p - 1] * ms[p] * ms[(p + 1) % n] for p in range(n))


# ------------------------------------------------------------------ lifted-defect graph
def lifted_graph(ms, cycle, delta):
    """Returns (vertices, proj, edges): vertices is the list of triples (k, q, a) in
    lexicographic order, proj[v] = pi(v), edges is a list of (i, j, type, p) with
    i, j indices into vertices and p the firing site."""
    n = len(ms)
    cyc = [tuple(c) for c in cycle]
    L = len(cyc)
    on_cycle = set(cyc)
    mov = movers_of(cyc)
    V = [sorted({c[q] for c in cyc}) for q in range(n)]
    vertices = []
    proj = {}
    for k in range(L):
        for q in range(n):
            for a in V[q]:
                if a == cyc[k][q]:
                    continue
                x = cyc[k][:q] + (a,) + cyc[k][q + 1:]
                if x in on_cycle:
                    continue
                vertices.append((k, q, a))
                proj[(k, q, a)] = x
    index = {v: i for i, v in enumerate(vertices)}
    least = {}                       # configuration -> vertex with least k projecting to it
    for v in vertices:               # vertices are sorted by k first
        least.setdefault(proj[v], v)
    edges = []
    for v in vertices:
        k, q, a = v
        x = proj[v]
        for p in range(n):
            b = delta.get((p, x[p - 1], x[p], x[(p + 1) % n]))
            if b is None or b == x[p]:
                continue
            x2 = x[:p] + (b,) + x[p + 1:]
            if x2 in on_cycle:
                continue
            rel = (p - q) % n
            if rel in (0, 1, n - 1):
                w = least.get(x2)
                if w is None:
                    continue
                typ = 'c_self' if rel == 0 else ('c_right' if rel == 1 else 'c_left')
            else:
                if p != mov[k]:
                    raise AssertionError('move entry at a site that is neither mov_k nor adjacent to q')
                w = ((k + 1) % L, q, a)
                if proj.get(w) != x2:
                    raise AssertionError('transport target is not a vertex with projection x2')
                typ = 'transport'
            edges.append((index[v], index[w], typ, p))
    return vertices, proj, edges


def find_directed_cycle(nv, edges):
    """Returns a list of vertex indices forming a directed cycle, or None.
    edges: iterable of (i, j, ...)."""
    out = [[] for _ in range(nv)]
    for e in edges:
        out[e[0]].append(e[1])
    color = [0] * nv
    parent = [-1] * nv
    for root in range(nv):
        if color[root]:
            continue
        stack = [(root, 0)]
        color[root] = 1
        while stack:
            v, i = stack[-1]
            if i < len(out[v]):
                stack[-1] = (v, i + 1)
                w = out[v][i]
                if color[w] == 0:
                    color[w] = 1
                    parent[w] = v
                    stack.append((w, 0))
                elif color[w] == 1:
                    cyc = [v]
                    while cyc[-1] != w:
                        cyc.append(parent[cyc[-1]])
                    cyc.reverse()
                    return cyc
            else:
                color[v] = 2
                stack.pop()
    return None


def topological_order(nv, edges):
    """Returns y with y[j] > y[i] for every edge (i, j), or None if there is a directed cycle."""
    out = [[] for _ in range(nv)]
    indeg = [0] * nv
    for e in edges:
        out[e[0]].append(e[1])
        indeg[e[1]] += 1
    y = [0] * nv
    stack = [v for v in range(nv) if indeg[v] == 0]
    done = 0
    while stack:
        v = stack.pop()
        done += 1
        for w in out[v]:
            if y[w] < y[v] + 1:
                y[w] = y[v] + 1
            indeg[w] -= 1
            if indeg[w] == 0:
                stack.append(w)
    return y if done == nv else None


def check_cycle_certificate(nv, edges, cyc):
    """cyc is a list of vertex indices; every consecutive pair (cyclically) must be an edge."""
    es = {(e[0], e[1]) for e in edges}
    return len(cyc) >= 1 and all((cyc[i], cyc[(i + 1) % len(cyc)]) in es for i in range(len(cyc)))


def check_order_certificate(edges, y):
    return all(y[e[1]] > y[e[0]] for e in edges)


# ------------------------------------------------------------------ tube and forced moves
def tube_forced_graph(ms, cycle, delta):
    """Forced moves between the configurations pi(v), v a vertex of the lifted graph.
    Returns (list of configurations, list of (i, j))."""
    n = len(ms)
    vertices, proj, _ = lifted_graph_vertices_only(ms, cycle)
    tube = sorted(set(proj.values()))
    idx = {x: i for i, x in enumerate(tube)}
    edges = []
    for x in tube:
        for p in range(n):
            b = delta.get((p, x[p - 1], x[p], x[(p + 1) % n]))
            if b is None or b == x[p]:
                continue
            x2 = x[:p] + (b,) + x[p + 1:]
            if x2 in idx:
                edges.append((idx[x], idx[x2]))
    return tube, edges


def lifted_graph_vertices_only(ms, cycle):
    n = len(ms)
    cyc = [tuple(c) for c in cycle]
    on_cycle = set(cyc)
    V = [sorted({c[q] for c in cyc}) for q in range(n)]
    vertices = []
    proj = {}
    for k in range(len(cyc)):
        for q in range(n):
            for a in V[q]:
                if a == cyc[k][q]:
                    continue
                x = cyc[k][:q] + (a,) + cyc[k][q + 1:]
                if x in on_cycle:
                    continue
                vertices.append((k, q, a))
                proj[(k, q, a)] = x
    return vertices, proj, None


# ------------------------------------------------------------------ forced-NG digraph, sink kernel
def forced_ng(ms, cycle, delta):
    """Forced-NG digraph (sec:detector-axis-c).  Returns (succ, n_edges, misses):
    succ maps the index of each configuration off the cycle to the list of indices
    of its forced successors off the cycle; misses counts the pairs (configuration
    off the cycle, site) whose context has no entry in delta."""
    n = len(ms)
    stride = [1] * n
    for i in range(n - 2, -1, -1):
        stride[i] = stride[i + 1] * ms[i + 1]
    total = stride[0] * ms[0]
    on = bytearray(total)
    for c in cycle:
        on[sum(c[i] * stride[i] for i in range(n))] = 1
    succ = {}
    n_edges = 0
    misses = 0
    idx = 0
    get = delta.get
    for c in itertools.product(*[range(m) for m in ms]):
        if not on[idx]:
            lst = []
            for p in range(n):
                s = c[p]
                b = get((p, c[p - 1], s, c[p + 1 - n]))
                if b is None:
                    misses += 1
                elif b != s:
                    j = idx + (b - s) * stride[p]
                    if not on[j]:
                        lst.append(j)
            succ[idx] = lst
            n_edges += len(lst)
        idx += 1
    return succ, n_edges, misses


def sink_kernel(succ):
    """Largest set S of vertices such that every vertex of S has a successor in S."""
    outdeg = {v: len(l) for v, l in succ.items()}
    pred = defaultdict(list)
    for v, l in succ.items():
        for w in l:
            pred[w].append(v)
    alive = set(succ)
    stack = [v for v, d in outdeg.items() if d == 0]
    while stack:
        v = stack.pop()
        if v not in alive:
            continue
        alive.discard(v)
        for u in pred.get(v, ()):
            if u in alive:
                outdeg[u] -= 1
                if outdeg[u] == 0:
                    stack.append(u)
    return alive


def scc_sizes(alive, succ):
    """Sizes of the strongly connected components of the subgraph induced on alive."""
    index = {}
    low = {}
    onst = set()
    st = []
    sizes = []
    counter = 0
    for root in alive:
        if root in index:
            continue
        work = [(root, 0)]
        index[root] = low[root] = counter
        counter += 1
        st.append(root)
        onst.add(root)
        while work:
            v, i = work[-1]
            nb = succ[v]
            advanced = False
            while i < len(nb):
                w = nb[i]
                i += 1
                if w not in alive:
                    continue
                if w not in index:
                    work[-1] = (v, i)
                    index[w] = low[w] = counter
                    counter += 1
                    st.append(w)
                    onst.add(w)
                    work.append((w, 0))
                    advanced = True
                    break
                elif w in onst and index[w] < low[v]:
                    low[v] = index[w]
            if advanced:
                continue
            work.pop()
            if low[v] == index[v]:
                size = 0
                while True:
                    w = st.pop()
                    onst.discard(w)
                    size += 1
                    if w == v:
                        break
                sizes.append(size)
            if work:
                u = work[-1][0]
                if low[v] < low[u]:
                    low[u] = low[v]
    return sizes


def axis_c(ms, cycle, delta, with_scc=True):
    succ, n_edges, misses = forced_ng(ms, cycle, delta)
    sk = sink_kernel(succ)
    out = {'n_ng': len(succ), 'n_edges': n_edges, 'misses': misses, 'sk_size': len(sk),
           'fires': len(sk) > 0}
    if with_scc:
        sizes = scc_sizes(sk, succ) if sk else []
        out['n_scc'] = len(sizes)
        out['n_nontrivial_scc'] = sum(1 for s in sizes if s > 1)
        out['largest_scc'] = max(sizes) if sizes else 0
    return out


# ------------------------------------------------------------------ helpers
def parse_table(d):
    """Keys stored as strings '(p, l, s, r)' or lists."""
    out = {}
    for k, v in d.items():
        if isinstance(k, str):
            k = tuple(int(x) for x in k.strip('()[]').split(','))
        out[tuple(k)] = int(v)
    return out


def product(ms):
    x = 1
    for m in ms:
        x *= m
    return x

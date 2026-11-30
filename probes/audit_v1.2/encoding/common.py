"""Helpers shared by the scripts of probes/audit_v1.2/encoding/.

Nothing in this file imports a verifier of the paper.  The module
probes/satlab/sat_valid_system.py is imported by the scripts only where its
CNF is the object under test.

Model: a ring of n sites; site i has ms[i] states and a rule
rules[(i, left, self, right)] = new value.  A site is privileged at a
configuration when its rule changes its value.  Central daemon: one
privileged site moves.  The configuration graph has one edge for each
privileged site of each configuration.
"""
import hashlib
import importlib.util
import itertools
import json
import os
import subprocess
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
SATLAB = os.path.join(ROOT, "probes", "satlab")


def product(ms):
    p = 1
    for m in ms:
        p *= m
    return p


def full_bits(ms):
    """Rank width ceil(log2(prod ms)), at least 1."""
    return max(1, (product(ms) - 1).bit_length())


def all_configs(ms):
    return list(itertools.product(*[range(m) for m in ms]))


def privileged(ms, rules, c):
    """List of (site, new value) for the privileged sites of c."""
    n = len(ms)
    out = []
    for i in range(n):
        y = rules[(i, c[i - 1], c[i], c[(i + 1) % n])]
        if y != c[i]:
            out.append((i, y))
    return out


def config_graph(ms, rules):
    """{configuration: [(mover, successor), ...]}"""
    g = {}
    for c in all_configs(ms):
        g[c] = [(i, c[:i] + (y,) + c[i + 1:]) for i, y in privileged(ms, rules, c)]
    return g


def strong_components(adj):
    """Kosaraju, iterative.  adj: {vertex: [successors]}.  Returns a list of
    components (lists of vertices)."""
    order = []
    seen = set()
    for root in adj:
        if root in seen:
            continue
        seen.add(root)
        stack = [(root, iter(adj[root]))]
        while stack:
            v, it = stack[-1]
            for w in it:
                if w not in seen:
                    seen.add(w)
                    stack.append((w, iter(adj[w])))
                    break
            else:
                order.append(v)
                stack.pop()
    radj = {v: [] for v in adj}
    for v, ws in adj.items():
        for w in ws:
            radj[w].append(v)
    comp = {}
    comps = []
    for root in reversed(order):
        if root in comp:
            continue
        comp[root] = len(comps)
        members = [root]
        stack = [root]
        while stack:
            v = stack.pop()
            for w in radj[v]:
                if w not in comp:
                    comp[w] = len(comps)
                    members.append(w)
                    stack.append(w)
        comps.append(members)
    return comps


def classify(ms, rules):
    """Central daemon.
    connected: no sink, exactly one directed cycle, every site moves on it
               (the graph criterion of the paper for the six properties).
    relaxed:   no sink, every directed cycle consists of configurations with
               exactly one privileged site and moves every site (properties
               (1) to (5), no connectedness).
    A directed cycle lies in a strong component with more than one vertex
    (the graph has no loop), and every vertex of such a component lies on a
    directed cycle."""
    n = len(ms)
    g = config_graph(ms, rules)
    if any(len(s) == 0 for s in g.values()):
        return {"sink": True, "connected": False, "relaxed": False, "cycles": []}
    adj = {c: [d for _, d in s] for c, s in g.items()}
    comps = [comp for comp in strong_components(adj) if len(comp) > 1]
    cycles = []
    for comp in comps:
        cs = set(comp)
        outdeg1 = all(len(g[c]) == 1 for c in comp)
        one_inner = all(sum(1 for _, d in g[c] if d in cs) == 1 for c in comp)
        movers = {i for c in comp for i, d in g[c] if d in cs}
        cycles.append({"len": len(comp), "outdeg1": outdeg1, "single_cycle": one_inner,
                       "fair": len(movers) == n, "configs": comp})
    relaxed = len(comps) >= 1 and all(c["outdeg1"] and c["fair"] for c in cycles)
    connected = len(comps) == 1 and cycles[0]["single_cycle"] and cycles[0]["fair"]
    return {"sink": False, "connected": connected, "relaxed": relaxed, "cycles": cycles}


def walk_cycle(ms, rules, start, limit=10 ** 6):
    """Follow the unique move from start until return: [(configuration, mover, new value)]."""
    out = []
    c = start
    while True:
        en = privileged(ms, rules, c)
        assert len(en) == 1, (c, en)
        i, y = en[0]
        out.append((c, i, y))
        c = c[:i] + (y,) + c[i + 1:]
        if c == start:
            return out
        assert len(out) <= limit


def relabel(ms, rules, sig):
    """sig[i][old label] = new label at site i."""
    n = len(ms)
    return {(i, sig[i - 1][a], sig[i][x], sig[(i + 1) % n][b]): sig[i][y]
            for (i, a, x, b), y in rules.items()}


def rotate(ms, rules, s):
    """New site i is old site i + s."""
    n = len(ms)
    return (tuple(ms[(i + s) % n] for i in range(n)),
            {((i - s) % n, a, x, b): y for (i, a, x, b), y in rules.items()})


def reflect(ms, rules):
    """New site i is old site -i; the two neighbour arguments are exchanged."""
    n = len(ms)
    return (tuple(ms[(-i) % n] for i in range(n)),
            {((-i) % n, b, x, a): y for (i, a, x, b), y in rules.items()})


def load_stored_witness(name):
    """Rule tables of docs/verify_witnesses.py::witness_<name>()."""
    spec = importlib.util.spec_from_file_location(
        "stored_witnesses", os.path.join(ROOT, "docs", "verify_witnesses.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    ms, tables = getattr(mod, "witness_" + name)()
    rules = {(i, a, x, b): y for i, t in enumerate(tables) for (a, x, b), y in t.items()}
    return tuple(ms), rules


def load_json_witness(fname):
    d = json.load(open(os.path.join(ROOT, "witnesses", fname)))
    ms = tuple(d["ms"])
    rules = {}
    for i, t in enumerate(d["rules"]):
        for k, v in t.items():
            a, x, b = (int(z) for z in k.split(","))
            rules[(i, a, x, b)] = v
    return ms, rules, d


def solver_version(solver):
    return subprocess.run([solver, "--version"], capture_output=True, text=True).stdout.split("\n")[0].strip()


def run_solver(path, timeout=0, solver="kissat"):
    """Returns (status, set of true variables, seconds)."""
    cmd = [solver, "-q"]
    if timeout:
        cmd += ["--time=%d" % timeout] if solver == "kissat" else ["-t", str(timeout)]
    cmd.append(path)
    t0 = time.time()
    p = subprocess.run(cmd, capture_output=True, text=True)
    dt = time.time() - t0
    status = "UNKNOWN"
    model = set()
    for line in p.stdout.splitlines():
        if line.startswith("s "):
            status = line[2:].strip()
        elif line.startswith("v "):
            for tok in line[2:].split():
                v = int(tok)
                if v > 0:
                    model.add(v)
    return status, model, dt


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def tmpdir():
    return tempfile.TemporaryDirectory(prefix="enc_audit_")

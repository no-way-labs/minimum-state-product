#!/usr/bin/env python3
"""Re-verify a verified row of a results JSONL with both verifiers and save it.
  save_witness.py results.jsonl INDEX out.json "provenance text"
"""
import importlib.util
import json
import math
import sys

import sat_valid_system as S
import seeded_insert as I

path, idx, outp, prov = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4]
ms, rules = I.load("jsonl:%s:%d" % (path, idx))
n = len(ms)
assert len(rules) == sum(ms[i - 1] * ms[i] * ms[(i + 1) % n] for i in range(n))
assert all(0 <= y < ms[i] for (i, a, x, b), y in rules.items())
ok, msg, L = S.verify(ms, rules)
spec = importlib.util.spec_from_file_location("p2w", I.P2)
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)
tables = [{} for _ in ms]
for (i, a, x, b), y in rules.items():
    tables[i][(a, x, b)] = y
ok2 = m.verify("n=%d" % n, ms, tuple(tables))
cyc = I.cycle(ms, rules)
fires = [0] * n
for _, mv, _ in cyc:
    fires[mv] += 1
print(ms, "product", math.prod(ms), "4*3^(n-2) =", 4 * 3 ** (n - 2),
      "32*3^(n-4) =", 32 * 3 ** (n - 4))
print("verify:", ok, msg, "paper2 verify:", ok2, "L", L, "fires", fires)
assert ok and ok2
json.dump({"ms": list(ms), "product": math.prod(ms),
           "rules": [{",".join(map(str, k)): v for k, v in sorted(t.items())}
                     for t in tables],
           "cycle_start": list(cyc[0][0]), "cycle_length": len(cyc),
           "provenance": prov}, open(outp, "w"), indent=0)
print("saved", outp)

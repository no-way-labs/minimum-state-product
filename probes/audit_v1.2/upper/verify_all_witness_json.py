"""Run the two Python verifiers of the repository on every system of
witnesses/.

For each of the 22 files witnesses/*.json the script reads the state vector
and the rule tables, checks that the tables are total, and calls

  verify(name, state_counts, rules)  of docs/verify_witnesses.py, and
  verify(ms, rules)                  of probes/satlab/sat_valid_system.py.

It compares the cycle length that the second verifier reports with the field
`cycle_length` of the file.  Exit status 0 means that both verifiers accept
all files.

Run from the repository root:
    python3 probes/audit_v1.2/upper/verify_all_witness_json.py
"""
import glob
import importlib.util
import itertools
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, "..", "..", ".."))


def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def main():
    v10 = load_module("verify_witnesses_v10",
                      os.path.join(ROOT, "docs", "verify_witnesses.py"))
    sys.path.insert(0, os.path.join(ROOT, "probes", "satlab"))
    import sat_valid_system as S

    paths = sorted(glob.glob(os.path.join(ROOT, "witnesses", "*.json")))
    ok_all = True
    for path in paths:
        name = os.path.basename(path)
        with open(path) as fh:
            d = json.load(fh)
        ms = tuple(d["ms"])
        n = len(ms)
        tables = []
        for i, t in enumerate(d["rules"]):
            table = {tuple(int(s) for s in k.split(",")): y
                     for k, y in t.items()}
            want = set(itertools.product(range(ms[i - 1]), range(ms[i]),
                                         range(ms[(i + 1) % n])))
            if set(table) != want or any(
                    not 0 <= y < ms[i] for y in table.values()):
                print("%s: rule table of site %d is not total" % (name, i))
                ok_all = False
            tables.append(table)
        print("witnesses/%s  ms=%s  cycle_length field=%s"
              % (name, ms, d.get("cycle_length")))
        sys.stdout.flush()
        ok1 = v10.verify(name, ms, tuple(tables))
        rules = {(i,) + key: y for i, t in enumerate(tables)
                 for key, y in t.items()}
        ok2, msg, length = S.verify(ms, rules)
        print("  sat_valid_system.verify: %s, cycle length %d" % (msg, length))
        same = length == d.get("cycle_length")
        if not same:
            print("  cycle length differs from the field of the file")
        ok_all = ok_all and bool(ok1) and bool(ok2) and same
    print()
    print("files: %d; both verifiers accept all of them: %s"
          % (len(paths), ok_all))
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())

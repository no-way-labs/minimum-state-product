#!/usr/bin/env python3
"""Number of rule families on a state vector.

Processor i has one rule entry for each context (left, self, right), that is
m_{i-1} * m_i * m_{i+1} entries, each with m_i possible values.  The number
of rule families on m is therefore the product over i of
m_i ** (m_{i-1} * m_i * m_{i+1}).

Printed for the seven vectors behind M_4 >= 24 and M_5 >= 96 and for the
n = 6 classes with product below 144.

Usage:
  python3 probes/audit_v1.2/encoding/rule_family_counts.py
"""
import math

VECTORS = [(2, 2, 2, 2),
           (2, 2, 2, 2, 2), (2, 2, 2, 2, 3), (2, 2, 2, 2, 4), (2, 2, 2, 3, 3), (2, 2, 3, 2, 3),
           (2, 2, 2, 2, 5),
           (2, 2, 2, 2, 2, 2), (2, 2, 2, 2, 2, 3), (2, 2, 2, 2, 2, 4)]

for ms in VECTORS:
    n = len(ms)
    entries = [ms[i - 1] * ms[i] * ms[(i + 1) % n] for i in range(n)]
    count = 1
    for i in range(n):
        count *= ms[i] ** entries[i]
    prod = math.prod(ms)
    print("%-12s product %-3d rule entries per processor %s  rule families %d  = 10^%.1f"
          % (",".join(map(str, ms)), prod, entries, count, math.log10(count)))

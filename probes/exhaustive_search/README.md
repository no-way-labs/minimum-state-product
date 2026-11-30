# Appendix B exhaustive-search driver

Correction 2026-11-29 (v1.1): v1.0 of this file and of `REJECTION_STREAM.md`
described rejection streams and counts for n = 5, ..., 9 as shipped or
regenerable. The search was run on three inputs only, and its stored results
are not a lower-bound certificate for any n ≥ 5. See `../../CORRECTION.md`.
Both files now describe what this directory and `artifacts/rejections/`
contain.

This is the driver bundle of Appendix B of the paper (`paper/main.tex`,
`app:exhaust-repro`). For each n from 3 to 9 it enumerates every multiset of
n integers ≥ 2 with product below a target, and every ordering of each
multiset modulo the dihedral group `D_n` (rotation + reflection). It can then
search each ordering for a valid system.

The targets are the values that v1.0 took for M_n: 8, 24, 96, 288, 864, 2592
and 8748 (`mn_connected` in `multiset_enum.py`, printed as `M_n` by the
scripts). Of these, 8, 24, 96 and 288 are M_3, M_4, M_5 and M_6 (M_6 = 288 since v1.2, by
a computation that does not use this driver). The values 864 and 2592 are
upper bounds on M_7 and M_8. The value 8748 is not M_9: a
valid system with product 7776 exists.

## Scripts

| Script | Role |
|---|---|
| `multiset_enum.py` | Deterministic C1 + C2 records (state-count coverage + orientation coverage), runnable standalone. |
| `generate_manifest.py` | Writes `coverage_manifest.json` aggregating C1 + C2 across `n ∈ {3, ..., 9}`. |
| `driver.py` | `--summary-only` prints the C1 + C2 counts and writes nothing. `--replay PATH` re-verifies stored certificates. `--n N` runs the C3 + C4 + C5 search for one n and writes under `artifacts/rejections/`. Without a flag it runs the search for n = 3, ..., 9. |
| `exhaustive.c` | C worker for the C3 + C4 + C5 inner loop on one ordering (same semantics, faster). Build with `make`; run as `./exhaustive --n N --ms m0,... --orient m0,...`. |

## Quick start

```bash
# Deterministic C1 + C2 summary; writes nothing
python3 driver.py --summary-only

# Regenerate the machine-readable coverage manifest (same bytes)
python3 generate_manifest.py

# Per-n detail
python3 multiset_enum.py 9

# Re-verify the stored rejection certificates
python3 driver.py --replay ../../artifacts/rejections/
```

Do not run `python3 driver.py` without a flag. That starts the full search
for n = 3, ..., 9, which has never completed, and it overwrites the files
under `artifacts/rejections/`.

## What exists

**Deterministic and reproducible bit-for-bit:**
- C1 state-count coverage: `0, 1, 5, 12, 27, 59, 147` multisets below the
  targets for n = 3, ..., 9.
- C2 processor-orientation coverage: `0, 1, 6, 22, 77, 343, 2085` dihedral
  orbit representatives.
- `coverage_manifest.json`, which holds these lists and the hash
  `f684ed53216a0d7f`.

**Search results (C3, C4, rejection certificates):**
- n = 3: nothing to search.
- n = 4, ordering (2,2,2,2): 16 candidate cycles, 4096 certificates.
- n = 5, ordering (2,2,2,2,2): 32 candidate cycles, 32768 certificates.

No result is stored for the other five orderings at n = 5 or for any ordering
at n ≥ 6. The manifest fields for candidate cycles, rule tables, rejections,
hashes and wall clock hold the string `pending_full_search`. See
`REJECTION_STREAM.md`.

## Related scripts in the project

- `docs/axisc/probe_strengthening1_n8_subthreshold.py` runs a cycle
  enumeration and the LP detector on corpus records (n = 8 sub-threshold,
  59 records; n = 9 Table 7, 9 records).
- `docs/topo_revival/farkas_verify.py` re-checks the stored Farkas
  certificates of LP infeasibility (`farkas_certificates.json`).
- `probes/verifier.py` is the connected-convention verifier that the driver
  calls. `docs/m5rel/relaxed_verifier.py` is the relaxed-convention variant.

## Coverage manifest schema

```
{
  "schema_version": 1,
  "totals": {
    "n_values": [3, ..., 9],
    "M_n_connected": [...],
    "multisets_below": [...],
    "D_n_orbit_reps": [...]
  },
  "per_n": { "n": { "multiset_count", "orientations_count",
                     "per_multiset": [...orbit reps...] } },
  "c3_candidate_good_cycles": "pending_full_search",
  "c4_partial_rule_tables":   "pending_full_search",
  "rej_by_pruning":           "pending_full_search",
  "rej_by_verifier":          "pending_full_search",
  "driver_hash":              "pending_full_search",
  "independent_verifier_hash": "pending_full_search",
  "wall_clock_seconds":       "pending_full_search",
  "manifest_hash": "<sha256/16>"
}
```

`M_n_connected` holds the v1.0 targets listed above.

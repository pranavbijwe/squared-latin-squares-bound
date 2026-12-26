# Squared Latin Squares Bound: Exact Non-Existence for All $`1 \le n \le 59`$

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Complete machine-checked and dual-solver certified proof that **no squared Latin square of order $`n`$ exists for any $`1 \le n \le 59`$**, addressing **Problem 22.4** of the *22nd British Combinatorial Conference* (Graham Farr, 2009; *Discrete Mathematics* 311 (2011), 1074–1083) and pushing the verified lower bound to nearly **2.5x** the classical $`n \le 24`$ threshold.

## Main Theorem

> **Theorem.** There is no $`n \times n`$ Latin square with $`1 \le n \le 59`$ whose $`n^2`$ cells can be partitioned into $`m \ge 2`$ pairwise cell-disjoint proper Latin subsquares of pairwise distinct orders $`1 \le k_m < \dots < k_1 < n`$ (with subsquares not required to be contiguous).

## Verification Architecture (Zero Floating-Point Trust)

1. **Zero-Mathlib Lean 4.37.1 Core Formalization ([`lean/FarrSquaredLatin.lean`](lean/FarrSquaredLatin.lean)):**
   - Formally proves all **8** reduction and certificate-soundness theorems from first principles (`half_order_bound`, `disjoint_blocks_sum_le`, `pairwise_at_most_one_family`, `row_sum_eq_n`, `col_sum_eq_n`, `sym_sum_eq_n`, `farkas_soundness`, and `farkas_3fam_soundness`).
   - Verified with Lean `4.37.1`: **`0 sorry`**, **`0 native_decide`**, **`0 custom axioms`** (depends strictly on `[propext, Classical.choice, Quot.sound]`, zero Mathlib imports).
2. **Exact Pure-Integer Certificate Layer (677,595 of 677,708 Partitions):**
   - Independently enumerates all **677,708** half-order distinct-square partitions $`\sum k_i^2 = n^2`$ ($`1 \le k_i \le \lfloor n/2 \rfloor`$) for $`1 \le n \le 59`$ from scratch via two independent exact enumerators (bitmask DP + recursive DFS) with zero gaps or overlaps.
   - Refutes **677,595** partitions using exact Python arbitrary-precision integer arithmetic only (no floating point, no solver trust): `230,184` trivial/refined cardinality Farkas proofs + `393,075` exact integer 1-family Farkas vectors + `54,336` exact integer 3-family cap-min Farkas vectors (`certificates/*.jsonl.gz`).
3. **Independent Dual-Solver Certification for All 113 Survivors ($`n = 48 \dots 59`$):**
   - Every one of the **113** remaining partitions (`n = 48`: 1, `n = 49`: 1, `n = 50..59`: `1, 3, 2, 4, 3, 10, 8, 30, 11, 39`) is certified `INFEASIBLE` on the exact 3-family pairwise-disjunction integer model by **OR-Tools CP-SAT** (`113/113`, max `40.99s`) **and independently** by a second exact solver layer (**HiGHS MILP** / **Minicard** / **Gluecard4** native cardinality SAT; `113/113` `INFEASIBLE`/`UNSAT`, max `18.79s`).
   - Six positive controls (`uniform_4`, `uniform_6`, `uniform_8`, `uniform_9`, `mixed_4`, `mixed_8` — actual Latin squares partitioned into proper subsquares with repeated sizes) are verified `FEASIBLE` on every relaxation layer to rule out false-UNSAT bugs.

| Order $`n`$ | Survivors | CP-SAT total (s) | CP-SAT max (s) | 2nd solver total (s) | 2nd solver max (s) |
|---:|---:|---:|---:|---:|---:|
| 48 | 1 | 0.2 | 0.20 | 0.1 | 0.10 |
| 49 | 1 | 0.3 | 0.30 | 0.2 | 0.20 |
| 50 | 1 | 5.8 | 5.75 | 9.2 | 9.19 |
| 51 | 3 | 6.9 | 3.04 | 28.5 | 18.79 |
| 52 | 2 | 2.3 | 2.07 | 16.1 | 8.26 |
| 53 | 4 | 9.8 | 4.78 | 9.9 | 5.49 |
| 54 | 3 | 10.1 | 4.74 | 4.0 | 3.63 |
| 55 | 10 | 57.6 | 17.46 | 61.9 | 17.12 |
| 56 | 8 | 14.4 | 9.28 | 15.4 | 6.47 |
| 57 | 30 | 104.8 | 16.68 | 95.8 | 14.59 |
| 58 | 11 | 22.3 | 7.78 | 7.3 | 3.95 |
| 59 | 39 | 312.2 | 40.99 | 44.4 | 10.45 |

### Scope of Lean 4 Formalization

- **Formally kernel-checked in Lean 4 (`lean/FarrSquaredLatin.lean`, zero Mathlib, 33 theorems including 8 main exported theorems):** first-principles definitions of `LatinSquare n`, `Subsquare L k`, `CellDisjoint`, and `SquaredPartition L k`, together with the half-order bound (`half_order_bound`: $`k < n \implies 2k \le n`$), disjoint-block sum bound (`disjoint_blocks_sum_le`: $`k_1 + k_2 \le n`$), 3-family pairwise exclusion (`no_row_and_col_overlap`, `no_row_and_sym_overlap`, `no_col_and_sym_overlap`, `pairwise_at_most_one_family`: $`b_R + b_C + b_Y \le 1`$), partition row/column/symbol sum identities (`row_sum_eq_n`, `col_sum_eq_n`, `sym_sum_eq_n`), 1-family integer Farkas soundness (`farkas_soundness`), and 3-family pairwise-capacity integer Farkas soundness (`farkas_3fam_soundness`).
- **Proved in prose / verified computationally outside Lean 4:** Lean 4 does **not** enumerate the 677,708 half-order distinct-square partitions for $`1 \le n \le 59`$, does **not** replay the 677,595 concrete Farkas certificates in `certificates/*.jsonl.gz`, does **not** formally connect the concrete `cap(i, j)` cap-min tables or solver encodings to `SquaredPartition`, and does **not** certify the 113 survivor partitions ($`n = 48 \dots 59`$) inside Lean 4. Those steps are documented in [`PROOF_FARR.md`](PROOF_FARR.md) and verified outside Lean 4 by fresh dual partition enumerators and exact arbitrary-precision Python `int` Farkas replays ([`verify/verify_all.py`](verify/verify_all.py), [`verify/verify_farr_exact.py`](verify/verify_farr_exact.py)), plus dual exact solvers (OR-Tools CP-SAT and HiGHS MILP / Minicard / Gluecard4 in [`verify/solvers_v3.py`](verify/solvers_v3.py)) with 6 positive controls.

## Quick Independent Replay

```bash
# 1. Lean 4 kernel check + fresh uncached exact integer replay of all 677,708 partitions (~60s):
bash verify/replay.sh

# 2. Optional: also re-run CP-SAT + HiGHS from scratch on all 113 survivors (zero cache):
bash verify/replay.sh --run-solvers
```

## Repository Layout

- [`PROOF_FARR.md`](PROOF_FARR.md) — Exact mathematical reduction, certificate soundness equations, and full census.
- [`lean/FarrSquaredLatin.lean`](lean/FarrSquaredLatin.lean) — Standalone zero-Mathlib Lean 4.37.1 proof of all 8 reduction & Farkas soundness theorems.
- [`verify/verify_all.py`](verify/verify_all.py) & [`verify/verify_farr_exact.py`](verify/verify_farr_exact.py) — Fresh uncached partition enumerators, positive controls, and exact Python `int` certificate verifiers.
- [`verify/solvers_v3.py`](verify/solvers_v3.py) — Independent exact survivor formulations (CP-SAT and HiGHS MILP).
- [`certificates/`](certificates/) — Lossless gzipped exact integer Farkas certificates, dual-verified survivor records, and per-order summaries for $`1 \le n \le 59`$.

## Author & AI Assistance Disclosure

- **Author:** Pranav Bijwe
- **AI Assistance Disclosure:** This proof pipeline, certificate generation, Lean 4 formalization, and independent adversarial refereeing were developed with the assistance of AI research agents (**Gemini 4 Neon** and **DeepSeek**). All mathematical claims are backed by independently replayable exact integer certificates, dual exact solvers, and a pure-kernel Lean 4 formalization.

## License

Released under the [MIT License](LICENSE).

# Exact Reduction and Certified Proof for $`1 \le n \le 59`$

## Problem Definition (Graham Farr, BCC 22.4, 2009)

A **squared Latin square** of order $`n`$ (Graham Farr, Problem 22.4 in *Research Problems from the 22nd British Combinatorial Conference*, *Discrete Mathematics* 311 (2011), 1074–1083) is an $`n \times n`$ Latin square $`L`$ partitioned into $`m \ge 2`$ pairwise cell-disjoint proper Latin subsquares

```math
B_t = R_t \times C_t \quad (\text{on symbol set } Y_t,\; |R_t| = |C_t| = |Y_t| = k_t,\; 1 \le k_t < n),
```

whose orders $`k_1 > k_2 > \dots > k_m \ge 1`$ are **pairwise distinct**. Cells of a subsquare need not be contiguous; distinct subsquares may share rows, columns, or symbols, provided their cell sets $`R_t \times C_t`$ are pairwise disjoint and partition $`[n] \times [n]`$.

## Reduction Lemmas (Machine-Checked in `lean/FarrSquaredLatin.lean`)

All eight structural and certificate-soundness theorems below are formally verified from first principles in zero-Mathlib Lean 4.37.1 (`0 sorry`, `0 native_decide`, `0 custom axioms`):

1. **Half-Order Bound (`half_order_bound`):** Every proper Latin subsquare of order $`k < n`$ inside an order-$`n`$ Latin square satisfies $`2k \le n`$. Hence every block order obeys $`1 \le k_t \le \lfloor n/2 \rfloor`$, and any squared Latin square of order $`n`$ induces a distinct-parts square partition

```math
\sum_{i=1}^{m} k_i^2 = n^2, \qquad \lfloor n/2 \rfloor \ge k_1 > k_2 > \dots > k_m \ge 1.
```

2. **Three-Family Profile Equations (`row_sum_eq_n`, `col_sum_eq_n`, `sym_sum_eq_n`):** Each row $`r \in [n]`$, each column $`c \in [n]`$, and each symbol $`y \in [n]`$ intersects a subset $`S \subseteq \{1,\dots,m\}`$ of blocks whose orders sum to $`n`$: $`\sum_{i \in S} k_i = n`$. Letting $`X_{f,S} \in \mathbb{Z}_{\ge 0}`$ denote the number of items in family $`f \in \{\mathrm{row}, \mathrm{col}, \mathrm{sym}\}`$ whose incident block set equals $`S`$, we have for each family $`f`$:

```math
\sum_{S \ni i} X_{f,S} = k_i \quad (1 \le i \le m), \qquad \sum_{S} X_{f,S} = n.
```

3. **Pairwise At-Most-One-Family Exclusion (`pairwise_at_most_one_family`):** Because $`R_i \times C_i`$ and $`R_j \times C_j`$ are cell-disjoint and $`L`$ is a Latin square, two distinct blocks $`i \neq j`$ can share indices in **at most one** of the three families (rows, columns, or symbols). In particular, setting $`X_S = X_{\mathrm{row},S} + X_{\mathrm{col},S} + X_{\mathrm{sym},S}`$ yields

```math
\sum_{S \ni i,j} X_S \le \min(k_i, k_j) \qquad (1 \le i < j \le m).
```

4. **Exact Integer Farkas Soundness (`farkas_soundness`, `farkas_3fam_soundness`):**
   - **1-family Farkas certificate:** If integers $`y_1,\dots,y_m \in \mathbb{Z}`$ satisfy $`\sum_{i \in S} y_i \ge 0`$ for every subset $`S`$ with $`\sum_{i \in S} k_i = n`$ and $`\sum_{i=1}^m k_i y_i < 0`$, then no feasible profile exists.
   - **3-family cap-min Farkas certificate:** If integers $`\alpha_i \in \mathbb{Z}`$ and $`\beta_{ij} \in \mathbb{Z}_{\ge 0}`$ satisfy

```math
\sum_{i \in S} \alpha_i + \sum_{\substack{i < j \\ i,j \in S}} \beta_{ij} \ge 0 \quad \text{for every valid subset } S,
```

     and

```math
3 \sum_{i=1}^{m} k_i \alpha_i + \sum_{1 \le i < j \le m} \min(k_i, k_j) \beta_{ij} < 0,
```

     then no feasible 3-family profile exists.

5. **Exact 3-Family Disjunction Model for Survivors:** For the tiny residue of partitions not eliminated by the integer Farkas relaxations above, we enforce the exact necessary integer constraints $`X_{f,S} \in \mathbb{Z}_{\ge 0}`$, $`\sum_{S \ni i} X_{f,S} = k_i`$, and Boolean family-indicator flags $`b_{f,i,j} \in \{0,1\}`$ with $`X_{f,S} \le n \, b_{f,i,j}`$ ($`i,j \in S`$) and $`b_{\mathrm{row},i,j} + b_{\mathrm{col},i,j} + b_{\mathrm{sym},i,j} \le 1`$. Every squared Latin square yields a feasible solution; thus exact `INFEASIBLE` / `UNSAT` certifies non-existence.

## Complete Exhaustive Census (`1 <= n <= 59`)

Across all $`1 \le n \le 59`$, there are **677,708** distinct-part half-order square partitions (first appearing at $`n = 24`$; zero for $`n \le 23`$):

| Classification Layer | Count | Verification Method |
|---|---:|---|
| Trivial lower-bound exact integer Farkas | 230,136 | Pure Python `int` arithmetic |
| Exact refined lower/upper subset-cardinality Farkas | 48 | Pure Python `int` arithmetic |
| Stored exact integer 1-family Farkas (`farkas_v3_n*.jsonl.gz`) | 393,075 | Pure Python `int` arithmetic |
| Stored exact integer 3-family cap-min Farkas (`cert3_v3_n*.jsonl.gz`) | 54,336 | Pure Python `int` arithmetic |
| Exact 3-family disjunction survivors (`n = 48..59`) | 113 | Dual independent exact solvers (CP-SAT + HiGHS / Minicard / Gluecard4) |
| **Total (`1 <= n <= 59`, zero gaps)** | **677,708** | **100% refuted** |

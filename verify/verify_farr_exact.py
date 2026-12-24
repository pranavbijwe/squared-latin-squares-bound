#!/usr/bin/env python3
"""Pure-exact verifier for the half-order (2k<=n) Farr squared Latin square sweep.

NO floating-point LP trust, NO solver trust for the exact layer.

Every valid partition of n^2 = sum k_i^2 with distinct 1 <= k_i <= floor(n/2)
is classified by one of:
  (A) nosub: no subset of block sizes sums to n (exact bitmask DP + DFS).
  (B) trivial linear Farkas: exactly checked in Python int arithmetic
        lo: L = min t with sum of t largest k_i >= n; if sumK < L*n,
            y_i = n - L*k_i >=? gives sum_{S} y_i = n(|S|-L) >= 0, K.y < 0;
        hi: U = max t with sum of t smallest k_i <= n; if sumK > U*n,
            y_i = U*k_i - n gives sum_{S} y_i = n(U-|S|) >= 0, K.y < 0;
      plus exact smin/smax refinement using values attained by actual subsets.
  (C) stored exact integer 1-family Farkas vector y in farkas_v3_n*.jsonl:
        sum_{i in S} y_i >= 0 for every S with sum k_i=n, and
        sum_i k_i y_i < 0.
      Soundness: X_S = number of rows/cols/symbols with block set S satisfies
        sum_{S ni i} X_S = k_i, X_S >= 0, so 0 <= sum_S X_S sum_{i in S} y_i
        = sum_i k_i y_i < 0, contradiction.
  (D) stored exact integer cap-min 3-family Farkas (alpha, beta) in
      cert3_v3_n*.jsonl:
        beta_{ij} >= 0 (integers), for every S with sum k_i=n:
          sum_{i in S} alpha_i + sum_{i<j in S} beta_{ij} >= 0, and
        3 sum_i k_i alpha_i + sum_{i<j} min(k_i,k_j) beta_{ij} < 0.
      Soundness (also machine-checked in FarrSquaredLatin.lean,
      farkas_3fam_soundness): let X_{F,S} be the row/col/symbol block-set
      profile counts of a squared Latin square and X_S = sum_F X_{F,S}.
      Then sum_{S ni i} X_S = 3 k_i. Any two distinct blocks share at most one
      of row/column/symbol families, hence
        sum_{S ni i,j} X_S <= min(k_i,k_j).
      Multiplying and summing gives 0 <= ... = 3 sum k_i alpha_i +
      sum min(k_i,k_j) beta_{ij} < 0, contradiction.
  (E) survivor: neither exact Farkas relaxation is infeasible. Must carry a
      dual-solver record (CP-SAT and HiGHS MILP both INFEASIBLE, zero cache,
      no time limit) in survivors_v3_n*.jsonl. With --run-solvers the verifier
      re-runs both independent solvers from scratch.
All exact checks use Python int only. numpy/scipy/ortools are imported lazily
ONLY for LP positive controls and optional survivor solver re-runs.
"""
import os, sys, json, gzip, math, argparse, time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))

# ---------------- exact partition enumeration: k_i <= floor(n/2) ----------
def enum_distinct_sq_partitions(target, max_k):
    if max_k <= 0 or target < 0:
        return []
    masks = [1] * (max_k + 1)
    full_mask = (1 << (target + 1)) - 1
    for k in range(1, max_k + 1):
        sq = k * k
        if sq <= target:
            masks[k] = (masks[k - 1] | (masks[k - 1] << sq)) & full_mask
        else:
            masks[k] = masks[k - 1]
    if not ((masks[max_k] >> target) & 1):
        return []
    results = []
    cur = []
    def dfs(k, rem):
        if rem == 0:
            results.append(tuple(cur)); return
        if k == 0: return
        sq = k * k
        if sq <= rem and ((masks[k - 1] >> (rem - sq)) & 1):
            cur.append(k); dfs(k - 1, rem - sq); cur.pop()
        if (masks[k - 1] >> rem) & 1:
            dfs(k - 1, rem)
    dfs(max_k, target)
    results.sort(reverse=True)
    return results

def all_valid_partitions(n):
    if n < 2: return []
    return enum_distinct_sq_partitions(n * n, n // 2)

# ---------------- exact subset enumeration ----------------
def all_subsets_sum(ks, target):
    m = len(ks)
    masks = [0] * (m + 1)
    masks[m] = 1
    full_mask = (1 << (target + 1)) - 1
    for i in range(m - 1, -1, -1):
        masks[i] = (masks[i + 1] | (masks[i + 1] << ks[i])) & full_mask
    if not ((masks[0] >> target) & 1):
        return []
    out = []; cur = []
    def dfs(i, rem):
        if rem == 0:
            out.append(tuple(cur)); return
        if i == m: return
        if ks[i] <= rem and ((masks[i + 1] >> (rem - ks[i])) & 1):
            cur.append(i); dfs(i + 1, rem - ks[i]); cur.pop()
        if (masks[i + 1] >> rem) & 1:
            dfs(i + 1, rem)
    dfs(0, target)
    return out

def cheap_bounds(ks, n):
    """Return (L,U,proofs) where L = min t: sum of t largest >= n (so any
    subset summing n has size >= L), U = max t: sum of t smallest <= n."""
    desc = sorted(ks, reverse=True)
    s = 0; L = 0
    for k in desc:
        s += k; L += 1
        if s >= n: break
    asc = desc[::-1]
    s = 0; U = 0
    for k in asc:
        s += k
        if s <= n: U += 1
        else: break
    return L, U

def cheap_trivial(ks, n):
    K = list(ks); sumK = sum(K)
    L, U = cheap_bounds(ks, n)
    if sumK < L * n:
        y = [n - L * k for k in K]
        # exact integer proof: |S|>=L since sum of L-1 largest < n
        assert sum(sorted(K, reverse=True)[:max(0, L - 1)]) < n
        assert sum(K[i] * y[i] for i in range(len(K))) < 0
        return True, 'triv_lo_cheap'
    if sumK > U * n:
        y = [U * k - n for k in K]
        assert sum(sorted(K)[:min(len(K), U + 1)]) > n
        assert sum(K[i] * y[i] for i in range(len(K))) < 0
        return True, 'triv_hi_cheap'
    return False, None

# ---------------- exact certificate verifiers ----------------
def verify_farkas_exact(ks, subs, y):
    m = len(ks)
    if len(y) != m: return False
    if any(not isinstance(v, int) for v in y): return False
    if sum(ks[i] * y[i] for i in range(m)) >= 0: return False
    for S in subs:
        if sum(y[i] for i in S) < 0: return False
    return True

def expand_beta(m, beta_sparse):
    pairs = [(i, j) for i in range(m) for j in range(i + 1, m)]
    pidx = {p: q for q, p in enumerate(pairs)}
    beta = [0] * len(pairs)
    for rec in beta_sparse:
        if len(rec) != 3: return None, None
        i, j, v = rec
        if not (0 <= i < j < m): return None, None
        if not isinstance(v, int): return None, None
        beta[pidx[(i, j)]] = v
    return pairs, beta

def verify_cert3_exact(ks, subs, alpha, beta_sparse):
    m = len(ks)
    if len(alpha) != m: return False
    if any(not isinstance(v, int) for v in alpha): return False
    pairs, beta = expand_beta(m, beta_sparse)
    if pairs is None: return False
    if any(b < 0 for b in beta): return False
    pidx = {p: q for q, p in enumerate(pairs)}
    caps = [min(ks[i], ks[j]) for (i, j) in pairs]
    obj = 3 * sum(ks[i] * alpha[i] for i in range(m)) + sum(caps[q] * beta[q] for q in range(len(pairs)))
    if obj >= 0: return False
    for S in subs:
        L = list(S)
        val = sum(alpha[i] for i in L)
        for a in range(len(L)):
            for b in range(a + 1, len(L)):
                val += beta[pidx[(L[a], L[b])]]
        if val < 0: return False
    return True

# ---------------- loaders with strict status/format validation ----------
def _open_jsonl(path):
    if os.path.exists(path):
        return open(path, 'rt', encoding='utf-8')
    gz = path + '.gz'
    if os.path.exists(gz):
        return gzip.open(gz, 'rt', encoding='utf-8')
    return None

def load_jsonl(path):
    recs = []
    fh = _open_jsonl(path)
    if fh is None: return recs
    with fh:
        for ln, line in enumerate(fh, 1):
            line = line.strip()
            if not line: continue
            d = json.loads(line)
            if d.get('status', 'INFEASIBLE') != 'INFEASIBLE':
                raise RuntimeError(f'{path}:{ln} bad status {d.get("status")}')
            recs.append(d)
    return recs

def load_n_dir(d, n):
    fk = {}; c3 = {}; sv = {}
    for r in load_jsonl(os.path.join(d, f'farkas_v3_n{n}.jsonl')):
        fk[tuple(r['ks'])] = r
    for r in load_jsonl(os.path.join(d, f'cert3_v3_n{n}.jsonl')):
        c3[tuple(r['ks'])] = r
    for r in load_jsonl(os.path.join(d, f'survivors_v3_n{n}.jsonl')):
        sv[tuple(r['ks'])] = r
    return fk, c3, sv

# ---------------- exact verification for one n ----------------
def verify_n(n, d, run_solvers=False):
    parts = all_valid_partitions(n)
    fk, c3, sv = load_n_dir(d, n)
    stats = {'n': n, 'total': len(parts), 'nosub': 0, 'triv_lo_cheap': 0,
             'triv_hi_cheap': 0, 'triv_lo_exact': 0, 'triv_hi_exact': 0,
             'farkas': 0, 'cert3': 0, 'survivors': 0}
    for ks in parts:
        K = list(ks); m = len(K)
        if ks in fk:
            rec = fk[ks]
            subs = all_subsets_sum(ks, n)
            if not verify_farkas_exact(ks, subs, rec['y']):
                raise RuntimeError(f'BAD farkas n={n} ks={ks}')
            stats['farkas'] += 1; continue
        if ks in c3:
            rec = c3[ks]
            subs = all_subsets_sum(ks, n)
            if not verify_cert3_exact(ks, subs, rec['alpha'], rec['beta_sparse']):
                raise RuntimeError(f'BAD cert3 n={n} ks={ks}')
            stats['cert3'] += 1; continue
        if ks in sv:
            rec = sv[ks]
            if rec.get('cp_status') != 'INFEASIBLE' or rec.get('highs_status') != 'INFEASIBLE':
                raise RuntimeError(f'BAD survivor record n={n} ks={ks}')
            if run_solvers:
                import solvers_v3
                st_cp = solvers_v3.solve_profcompat_cpsat(n, ks, all_subsets_sum(ks, n))
                st_hi = solvers_v3.solve_profcompat_highs_milp(n, ks, all_subsets_sum(ks, n))
                if st_cp != 'INFEASIBLE' or st_hi != 'INFEASIBLE':
                    raise RuntimeError(f'SOLVER FAIL n={n} ks={ks}: {st_cp} {st_hi}')
            stats['survivors'] += 1; continue
        # otherwise must be killed without stored certificate
        ok, kind = cheap_trivial(ks, n)
        if ok:
            stats[kind] += 1; continue
        subs = all_subsets_sum(ks, n)
        if not subs:
            stats['nosub'] += 1; continue
        lens = [len(S) for S in subs]
        mn = min(lens); mx = max(lens); sumK = sum(K)
        if sumK < mn * n:
            y = [n - mn * k for k in K]
            if not verify_farkas_exact(ks, subs, y):
                raise RuntimeError(f'BAD trivial_lo n={n} ks={ks}')
            stats['triv_lo_exact'] += 1; continue
        if sumK > mx * n:
            y = [mx * k - n for k in K]
            if not verify_farkas_exact(ks, subs, y):
                raise RuntimeError(f'BAD trivial_hi n={n} ks={ks}')
            stats['triv_hi_exact'] += 1; continue
        raise RuntimeError(f'MISSING certificate n={n} ks={ks} mn={mn} mx={mx} sumK={sumK}')
    sp = os.path.join(d, f'summary_v3_n{n}.json')
    if os.path.exists(sp):
        summ = json.load(open(sp))
        for key in ('total', 'nosub', 'triv_lo_cheap', 'triv_hi_cheap',
                    'triv_lo_exact', 'triv_hi_exact', 'farkas', 'cert3', 'survivors'):
            if str(summ.get(key)) != str(stats[key]):
                raise RuntimeError(f'SUMMARY MISMATCH n={n} {key}: gen={summ.get(key)} ver={stats[key]}')
    return stats

# ---------------- positive controls (uniform + mixed size) ---------------
def build_uniform_latin(g, k):
    n = g * k
    L = [[0] * n for _ in range(n)]
    for r in range(n):
        for c in range(n):
            br, a = divmod(r, k); bc, b = divmod(c, k)
            L[r][c] = ((br + bc) % g) * k + (a + b) % k
    blocks = []
    for br in range(g):
        for bc in range(g):
            rs = list(range(br * k, (br + 1) * k))
            cs = list(range(bc * k, (bc + 1) * k))
            sy = [((br + bc) % g) * k + t for t in range(k)]
            blocks.append((rs, cs, sy))
    return n, L, blocks

def split_block_into_1x1(blocks, target_idx):
    rs, cs, sy = blocks[target_idx]
    units = []
    for r in rs:
        for c in cs:
            units.append(([r], [c], [None]))  # symbol filled from L below
    return blocks[:target_idx] + blocks[target_idx + 1:], units

def build_control(g, k, subdivide=False):
    n, L, blocks = build_uniform_latin(g, k)
    if subdivide:
        # subdivide one block of size k into the mixed (2,2,2,1,1,1,1) pattern
        # by replacing it with its own 2x2-grid of (k/2) blocks, then splitting one
        assert k % 2 == 0 and k >= 2
        idx = 0
        rs, cs, sy = blocks[idx]
        rest = blocks[1:]
        # The block itself is a k x k Latin square on sy.  Partition it by the
        # mixed pattern recursively built by build_uniform(2,k//2).  We only
        # need k=2 (n=4 control) or k=4 (n=8 control).
        if k == 2:
            # 2x2 cyclic square -> four 1x1 blocks
            units = [([r], [c], [L[r][c]]) for r in rs for c in cs]
            blocks = rest + units
        elif k == 4:
            # Replace the k x k cyclic block by the n=4 mixed Latin square
            # (three 2x2 subsquares + four 1x1 cells) on its own symbol set,
            # then subdivide that block.
            _, L4m, _ = build_uniform_latin(2, 2)
            for a, r in enumerate(rs):
                for b, c in enumerate(cs):
                    L[r][c] = L4m[a][b]
            blocks = rest + subblocks_mixed4(L, rs, cs)
        else:
            raise ValueError('k must be 2 or 4 for mixed control')
    # verify Latin square and block partition + each block is a Latin subsquare
    for r in range(n):
        assert sorted(L[r]) == list(range(n)), ('row', r)
    for c in range(n):
        assert sorted(L[r][c] for r in range(n)) == list(range(n)), ('col', c)
    cover = {}
    for (R, C, SY) in blocks:
        if SY and SY[0] is not None:
            SY = list(SY)
        else:
            SY = sorted({L[r][c] for r in R for c in C})
        assert len(R) == len(C) == len(SY)
        for r in R:
            assert sorted(L[r][c] for c in C) == sorted(SY), ('block row', R, C)
            for c in C:
                assert L[r][c] in SY
        for c in C:
            assert sorted(L[r][c] for r in R) == sorted(SY), ('block col', R, C)
        for r in R:
            for c in C:
                assert (r, c) not in cover, ('overlap', r, c)
                cover[(r, c)] = 1
    assert len(cover) == n * n
    return n, L, blocks

def subblocks_mixed4(L, rs, cs):
    """Partition the 4x4 Latin subsquare L[rs x cs] (on symbols L values) as
    three 2x2 subsquares + four 1x1 cells."""
    # grid of four 2x2 subblocks; split the first one (indices rs[0:2], cs[0:2])
    out = []
    for bi in (0, 1):
        for bj in (0, 1):
            R = rs[2 * bi:2 * bi + 2]; C = cs[2 * bj:2 * bj + 2]
            if bi == 0 and bj == 0:
                for r in R:
                    for c in C:
                        out.append(([r], [c], [L[r][c]]))
            else:
                SY = sorted({L[r][c] for r in R for c in C})
                out.append((R, C, SY))
    return out

# control functions exercised directly (LP, Farkas, profcompat)
def lp_profile(n, ks):
    """Primal 1-family profile LP: A x = k, x>=0. Returns status name."""
    import numpy as np
    from scipy.optimize import linprog
    subs = all_subsets_sum(tuple(ks), n)
    m = len(ks)
    if not subs: return 'NO_SUBSET'
    A = np.zeros((m, len(subs)))
    for s, S in enumerate(subs):
        for i in S: A[i, s] = 1.0
    res = linprog(np.zeros(len(subs)), A_eq=A, b_eq=np.array(ks, dtype=float),
                  bounds=(0, None), method='highs')
    if res.status == 0: return 'FEASIBLE'
    if res.status == 2: return 'INFEASIBLE'
    return f'OTHER_{res.status}'

def farkas_1fam(n, ks):
    """Return exact integer 1-family Farkas y if one is found, else None.
    Uses dual LP + rationalization and CP-SAT fallback."""
    import numpy as np, highspy
    from fractions import Fraction
    subs = all_subsets_sum(tuple(ks), n)
    if not subs: return None
    K = list(ks); m = len(K)
    h = highspy.Highs(); h.setOptionValue('output_flag', False); h.setOptionValue('threads', 1)
    h.setOptionValue('presolve', 'off')
    h.addVars(m, np.full(m, -1e4), np.full(m, 1e4))
    indptr = [0]; indices = []; values = []
    for S in subs:
        indices.extend(S); values.extend([-1.0] * len(S)); indptr.append(len(indices))
    indices.extend(range(m)); values.extend([float(k) for k in K]); indptr.append(len(indices))
    lo = np.full(len(subs) + 1, -highspy.kHighsInf); hi = np.zeros(len(subs) + 1)
    lo[-1] = -1.0; hi[-1] = -1.0
    h.addRows(len(subs) + 1, lo, hi, len(indices),
              np.array(indptr[:-1], dtype=np.int32),
              np.array(indices, dtype=np.int32), np.array(values))
    h.run()
    if h.getModelStatus() != highspy.HighsModelStatus.kOptimal:
        return None
    yf = list(h.getSolution().col_value)
    for md in (1000, 10**6, 10**9, 10**12):
        fr = [Fraction(float(x)).limit_denominator(md) for x in yf]
        L = 1
        for f in fr: L = math.lcm(L, f.denominator)
        yi = [int(f * L) for f in fr]
        g = 0
        for x in yi: g = math.gcd(g, abs(x))
        if g > 1: yi = [x // g for x in yi]
        if verify_farkas_exact(ks, subs, yi): return yi
    return None

def profcompat_status(n, ks):
    import solvers_v3
    subs = all_subsets_sum(tuple(ks), n)
    return solvers_v3.solve_profcompat_cpsat(n, ks, subs)

def run_positive_controls():
    controls = []
    specs = [('uniform_4', 2, 2, False),
             ('uniform_6', 2, 3, False),
             ('uniform_8', 2, 4, False),
             ('uniform_9', 3, 3, False),
             ('mixed_4', 2, 2, True),
             ('mixed_8', 2, 4, True)]
    for name, g, k, subdiv in specs:
        n, L, blocks = build_control(g, k, subdivide=subdiv)
        ks = sorted([len(R) for (R, C, SY) in blocks], reverse=True)
        lp = lp_profile(n, ks)
        assert lp == 'FEASIBLE', (name, n, ks, lp)
        fy = farkas_1fam(n, ks)
        assert fy is None, (name, n, ks, 'unexpected Farkas', fy)
        pc = profcompat_status(n, ks)
        assert pc in ('OPTIMAL', 'FEASIBLE'), (name, n, ks, pc)
        controls.append({'name': name, 'n': n, 'ks': ks, 'lp': lp,
                         'farkas_1fam': None, 'profcompat': pc})
    return controls

# ---------------- main ----------------
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--lo', type=int, default=1)
    ap.add_argument('--hi', type=int, default=65)
    ap.add_argument('--dir', default=HERE)
    ap.add_argument('--run-solvers', action='store_true')
    ap.add_argument('--skip-controls', action='store_true')
    args = ap.parse_args()
    t0 = time.time()
    if not args.skip_controls:
        ctr = run_positive_controls()
        print(json.dumps({'positive_controls': ctr}), flush=True)
    tot = {'total': 0, 'nosub': 0, 'triv_lo_cheap': 0, 'triv_hi_cheap': 0,
           'triv_lo_exact': 0, 'triv_hi_exact': 0, 'farkas': 0, 'cert3': 0,
           'survivors': 0}
    for n in range(args.lo, args.hi + 1):
        st = verify_n(n, args.dir, run_solvers=args.run_solvers)
        for key in tot: tot[key] += st[key]
        print(json.dumps(st), flush=True)
    print(json.dumps({'VERIFY_EXACT_DONE': True, 'lo': args.lo, 'hi': args.hi,
                      'totals': tot, 'all_infeasible': True,
                      'elapsed_s': round(time.time() - t0, 2)}), flush=True)

if __name__ == '__main__':
    main()

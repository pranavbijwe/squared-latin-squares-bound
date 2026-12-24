#!/usr/bin/env python3
"""Fresh uncached replay verifier for Farr squared Latin squares, n=1..N.
- Independently enumerates all half-order distinct-square partitions from
  scratch (recursive DFS, k <= floor(n/2), exact integer squares), compares
  tuple-for-tuple with verify_farr_exact.all_valid_partitions.
- For each n, checks stored certificate files contain exactly one certificate
  per partition (no missing, no extra, no duplicate), and re-verifies every
  certificate in exact Python integer arithmetic.
- With --run-solvers, re-runs BOTH independent exact solvers (CP-SAT per-var
  and HiGHS MILP) from scratch on every survivor with zero cache.
No floating point is used in any certificate or partition check.
"""
import os, sys, json, gzip, time, argparse
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import verify_farr_exact as VF

def enum_independent(n):
    if n < 2: return []
    target = n * n; maxk = n // 2
    out = []; cur = []
    def rec(k, rem):
        if rem == 0:
            out.append(tuple(cur)); return
        if k == 0 or rem < 0: return
        # prune: max sum of squares 1..k
        if k * (k + 1) * (2 * k + 1) // 6 < rem: return
        if k * k <= rem:
            cur.append(k); rec(k - 1, rem - k * k); cur.pop()
        rec(k - 1, rem)
    rec(maxk, target)
    out.sort(reverse=True)
    return out

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--lo', type=int, default=1)
    ap.add_argument('--hi', type=int, default=59)
    ap.add_argument('--dir', default=os.path.join(os.path.dirname(HERE), 'certificates'))
    ap.add_argument('--run-solvers', action='store_true')
    ap.add_argument('--skip-controls', action='store_true')
    args = ap.parse_args()
    t0 = time.time()
    if not args.skip_controls:
        ctr = VF.run_positive_controls()
        print(json.dumps({'positive_controls_count': len(ctr)}), flush=True)
    tot = {}
    for n in range(args.lo, args.hi + 1):
        p1 = enum_independent(n)
        p2 = VF.all_valid_partitions(n)
        if [tuple(x) for x in p1] != [tuple(x) for x in p2]:
            raise RuntimeError(f'PARTITION_ENUM_MISMATCH n={n} ind={len(p1)} vf={len(p2)}')
        parts = set(tuple(x) for x in p1)
        fkf = os.path.join(args.dir, f'farkas_v3_n{n}.jsonl')
        c3f = os.path.join(args.dir, f'cert3_v3_n{n}.jsonl')
        svf = os.path.join(args.dir, f'survivors_v3_n{n}.jsonl')
        sets = []
        for path, tag in [(fkf, 'farkas'), (c3f, 'cert3'), (svf, 'survivor')]:
            ks = []
            fh = VF._open_jsonl(path)
            if fh is not None:
                with fh:
                    for ln, line in enumerate(fh, 1):
                        if not line.strip(): continue
                        rec = json.loads(line)
                        kk = tuple(rec['ks'])
                        ks.append(kk)
            s = set(ks)
            if len(ks) != len(s):
                raise RuntimeError(f'DUPLICATE_CERT n={n} tag={tag}')
            sets.append(s)
        if sets[0] & sets[1] or sets[0] & sets[2] or sets[1] & sets[2]:
            raise RuntimeError(f'OVERLAP_CERT n={n}')
        union = sets[0] | sets[1] | sets[2]
        # zero-partition small n may have no files; allow only if parts empty
        extra = union - parts
        if extra:
            raise RuntimeError(f'EXTRA_CERT n={n} count={len(extra)}')
        # For large n every partition must reside in a cert or survivor file;
        # verify_n independently checks missing certificates via exact rules.
        st = VF.verify_n(n, args.dir, run_solvers=args.run_solvers)
        for k, v in st.items():
            if isinstance(v, int): tot[k] = tot.get(k, 0) + v
        print(json.dumps({'n': n, 'ind_parts': len(p1), 'enum_match': True,
                          'stored_union': len(union), 'stats': st}), flush=True)
    print(json.dumps({'VERIFY_ALL_DONE': True, 'lo': args.lo, 'hi': args.hi,
                      'totals': tot, 'elapsed_s': round(time.time() - t0, 2)}), flush=True)

if __name__ == '__main__':
    main()

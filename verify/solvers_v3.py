#!/usr/bin/env python3
"""Independent dual solvers for survivor partitions: CP-SAT and HiGHS MILP.
Each models the necessary 3-family pairwise-compatibility condition for a
squared Latin square (family profile counts X_{F,S} and pairwise at most one
family).  No time limit; single worker."""
import time

def solve_profcompat_cpsat(n, ks, subs):
    from ortools.sat.python import cp_model
    K = list(ks); m = len(K); ns = len(subs)
    model = cp_model.CpModel()
    inc = [[] for _ in range(m)]
    pair_inc = {}
    for s, S in enumerate(subs):
        L = list(S)
        for a in L: inc[a].append(s)
        for ia in range(len(L)):
            for ib in range(ia + 1, len(L)):
                p = (L[ia], L[ib])
                pair_inc.setdefault(p, []).append(s)
    X = []
    for f in range(3):
        xf = [model.new_int_var(0, n, f'x_{f}_{s}') for s in range(ns)]
        for i in range(m):
            model.add(sum(xf[s] for s in inc[i]) == K[i])
        X.append(xf)
    for p, plist in pair_inc.items():
        i, j = p
        cap = min(K[i], K[j])
        bs = []
        for f in range(3):
            b = model.new_bool_var(f'b_{f}_{i}_{j}')
            bs.append(b)
            for s in plist:
                model.add(X[f][s] <= n * b)
        model.add(bs[0] + bs[1] + bs[2] <= 1)
    sol = cp_model.CpSolver()
    sol.parameters.num_search_workers = 1
    st = sol.solve(model)
    return sol.status_name(st)

def solve_profcompat_highs_milp(n, ks, subs):
    import numpy as np
    from scipy.optimize import milp
    from scipy.sparse import csc_matrix
    K = list(ks); m = len(K); ns = len(subs)
    pairs = [(i, j) for i in range(m) for j in range(i + 1, m)]
    npair = len(pairs)
    plists = {}
    for s, S in enumerate(subs):
        L = list(S)
        for ia in range(len(L)):
            for ib in range(ia + 1, len(L)):
                plists.setdefault((L[ia], L[ib]), []).append(s)
    active_pairs = [p for p in pairs if p in plists]
    apair_idx = {p: q for q, p in enumerate(active_pairs)}
    nva = len(active_pairs)
    nv = 3 * ns + 3 * nva
    integrality = np.ones(nv, dtype=int)
    lb = np.zeros(nv)
    ub = np.array([float(n)] * (3 * ns) + [1.0] * (3 * nva))
    rows = []; cols = []; data = []; clb = []; cub = []
    ridx = 0
    for f in range(3):
        for i in range(m):
            for s in range(ns):
                if i in subs[s]:
                    rows.append(ridx); cols.append(f * ns + s); data.append(1.0)
            clb.append(float(K[i])); cub.append(float(K[i])); ridx += 1
    for p in active_pairs:
        i, j = p
        cap = float(min(K[i], K[j]))
        plist = plists[p]
        q = apair_idx[p]
        for f in range(3):
            for s in plist:
                rows.append(ridx); cols.append(f * ns + s); data.append(1.0)
            rows.append(ridx); cols.append(3 * ns + f * nva + q); data.append(-cap)
            clb.append(-np.inf); cub.append(0.0); ridx += 1
        for f in range(3):
            rows.append(ridx); cols.append(3 * ns + f * nva + q); data.append(1.0)
        clb.append(-np.inf); cub.append(1.0); ridx += 1
    A = csc_matrix((data, (rows, cols)), shape=(ridx, nv)) if ridx else csc_matrix((0, nv))
    res = milp(c=np.zeros(nv), integrality=integrality,
               bounds=(lb, ub),
               constraints=__import__('scipy.optimize', fromlist=['LinearConstraint']).LinearConstraint(A, clb, cub),
               options={'disp': False, 'presolve': True})
    if res.status == 2: return 'INFEASIBLE'
    if res.status == 0: return 'FEASIBLE'
    return f'STATUS_{res.status}'

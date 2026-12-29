# (1) Counting check for Delta(Gamma)<=1: #subwords mapping s->t equals
#     sum_e sum_{selections} [condition] prod_i N_i(z_i,e_i) prod_j N_j(eps_j)
# (2) Non-involution letters: (alpha^3 beta)^m with alpha a 4-cycle on each terminal block and
#     beta = C of the Ports construction preserves s-t reachability; Gamma on the orbit is K2.
import random, sys, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import indep_threshold as T

def brute_count(word, s):
    cnt = {s: 1}
    for g in word:
        new = {}
        for x, c in cnt.items():
            new[x] = new.get(x, 0) + c; new[g[x]] = new.get(g[x], 0) + c
        cnt = new
    return cnt

def formula_count(word, s):
    Om = T.orbit(word, s); dom = sorted(Om); idx = {x: i for i, x in enumerate(dom)}
    restr = [tuple(g[x] for x in dom) for g in word]
    types = []
    for r in restr:
        if r not in types: types.append(r)
    def comm(p, q): return all(p[idx[q[i]]] == q[idx[p[i]]] for i in range(len(dom)))
    nbr = [[j for j in range(len(types)) if j != i and not comm(types[i], types[j])] for i in range(len(types))]
    if any(len(n) > 1 for n in nbr): return None
    pairs = sorted({tuple(sorted((i, n[0]))) for i, n in enumerate(nbr) if n})
    iso = [i for i in range(len(types)) if not nbr[i]]
    occ = [types.index(r) for r in restr]
    tmap = [{dom[i]: tp[i] for i in range(len(dom))} for tp in types]
    k = len(pairs)
    # N_i(z,e): number of subsequences of the pair-filtered word with reduced form (z,e) (DP, exact)
    Ns = []
    for (a, b) in pairs:
        dp = {(0, 0): 1}
        for o in occ:
            if o not in (a, b): continue
            new = dict(dp)
            for (z, e), c in dp.items():
                key = (-z, 1 - e) if o == a else (1 - z, 1 - e)
                new[key] = new.get(key, 0) + c
            dp = new
        Ns.append(dp)
    mult = {j: sum(1 for o in occ if o == j) for j in iso}
    def rpow(i, z, x):
        a, b = pairs[i]
        fwd = lambda y: tmap[b][tmap[a][y]]
        bwd = lambda y: tmap[a][tmap[b][y]]
        for _ in range(abs(z)): x = fwd(x) if z > 0 else bwd(x)
        return x
    total = {}
    for e in itertools.product((0, 1), repeat=k):
        sp = s
        for i in range(k):
            if e[i]: sp = tmap[pairs[i][0]][sp]
        dist = {sp: 1}
        for i in range(k):
            new = {}
            for x, c in dist.items():
                for (z, ee), n in Ns[i].items():
                    if ee != e[i]: continue
                    y = rpow(i, z, x); new[y] = new.get(y, 0) + c * n
            dist = new
        for j in iso:
            m = mult[j]
            new = {}
            for x, c in dist.items():
                if m == 0:
                    new[x] = new.get(x, 0) + c
                else:
                    h = 2 ** (m - 1)
                    new[x] = new.get(x, 0) + c * h
                    y = tmap[j][x]; new[y] = new.get(y, 0) + c * h
            dist = new
        for x, c in dist.items(): total[x] = total.get(x, 0) + c
    return total

rng = random.Random(11); n = 0
for it in range(1500):
    inst = T.rand_dihedral_instance(rng)
    if inst is None: continue
    pool, w = inst
    word = [rng.choice(pool) for _ in range(rng.randint(0, 12))]
    s = rng.randrange(w)
    f = formula_count(word, s)
    if f is None: continue
    b = brute_count(word, s)
    if {x: c for x, c in f.items() if c} != {x: c for x, c in b.items() if c}:
        print('COUNT MISMATCH', it); sys.exit(1)
    n += 1
print('counting formula ok on', n, 'instances')

import indep_ports as Pm
from collections import deque
rng = random.Random(13); n = 0
for it in range(2000):
    m = rng.randint(2, 6)
    V, out, inn, s, t = Pm.rand_dag(rng, m, 3)
    P, A, B, C, S0, Tg = Pm.build(V, out, inn, s, t, m)
    cyc = [(0,0),(0,1),(1,1),(1,0)]
    alpha = {p: (p[0], p[1], cyc[(cyc.index(p[2]) + 1) % 4]) for p in P}
    # dead-end gadget below height 0 forcing alpha, beta to be noncommuting on the orbit
    x0, x1 = (0, s, (1, 1)), (1, s, (1, 1))
    assert C[x0] == x1
    C = dict(C); alpha = dict(alpha)
    D = ['d1', 'd2', 'd3', 'd4']
    for i, d in enumerate(D): alpha[d] = D[(i + 1) % 4]; C[d] = d
    C['d1'], C[x0] = x0, 'd1'; C[x1] = x1
    word = ([alpha] * 3 + [C]) * m
    reach = T.brute(word, S0)
    want = Pm.count_paths(V, out, s, t) > 0
    if (Tg in reach) != want: print('K2 MISMATCH', it); sys.exit(1)
    Om = T.orbit([alpha, C], S0)
    if all(alpha[C[x]] == C[alpha[x]] for x in Om): print('alpha,C commute on orbit', it); sys.exit(1)
    n += 1
print('non-involution K2 reduction ok on', n, 'instances (reachability preserved, alpha and beta noncommuting on the orbit)')

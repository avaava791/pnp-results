# Variant of the (ABC)^m reduction with a dead-end gadget D below height 0 that forces the
# noncommutation graph Gamma on the static orbit of s to be exactly K3 (all three pairwise
# noncommuting), or exactly the path A-C-B (AB=BA, AC!=CA, BC!=CB). Checks path-count preservation.
import random, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import indep_ports as Pm
from collections import deque

def with_gadget(P, A, B, C, S0, kind):
    s = S0[1]
    A, B, C = dict(A), dict(B), dict(C)
    x0, x1 = (0, s, (1, 1)), (1, s, (1, 1))      # unused in-terminals of s (layer 0 has no in-edges)
    assert C[x0] == x1
    if kind == 'K3':
        D = ['d1', 'd2', 'd3']
        for d in D: A[d] = B[d] = C[d] = d
        A['d1'], A['d2'] = 'd2', 'd1'; B['d2'], B['d3'] = 'd3', 'd2'
        C['d1'], C[x0] = x0, 'd1'; C['d3'], C[x1] = x1, 'd3'
    else:  # P3 gadget: a 4-terminal block with A,B commuting, C fixing all but one point
        D = [('d', b) for b in [(0,0),(0,1),(1,0),(1,1)]]
        for d in D:
            A[d] = ('d', (1 - d[1][0], d[1][1])); B[d] = ('d', (d[1][0], 1 - d[1][1])); C[d] = d
        C[('d', (0,0))], C[x0] = x0, ('d', (0,0)); C[x1] = x1
    return P + D, A, B, C

def gamma(pts, gens, s):
    seen = {s}; dq = deque([s])
    while dq:
        x = dq.popleft()
        for g in gens:
            if g[x] not in seen: seen.add(g[x]); dq.append(g[x])
    comm = lambda f, g: all(f[g[x]] == g[f[x]] for x in seen)
    A, B, C = gens
    return (not comm(A, B), not comm(A, C), not comm(B, C))

rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 9)
for kind, want_gamma in (('K3', (True, True, True)), ('P3', (False, True, True))):
    n = 0
    for it in range(2000):
        m = rng.randint(2, 6)
        V, out, inn, s, t = Pm.rand_dag(rng, m, 3)
        P, A, B, C, S0, Tg = Pm.build(V, out, inn, s, t, m)
        P2, A2, B2, C2 = with_gadget(P, A, B, C, S0, kind)
        for M in (A2, B2, C2): assert all(M[M[p]] == p for p in P2)
        g = gamma(P2, (A2, B2, C2), S0)
        assert g == want_gamma, (kind, g)
        cnt = {S0: 1}
        for M in [A2, B2, C2] * m:
            new = {}
            for p, c in cnt.items():
                new[p] = new.get(p, 0) + c; new[M[p]] = new.get(M[p], 0) + c
            cnt = new
        if cnt.get(Tg, 0) != Pm.count_paths(V, out, s, t): print('MISMATCH', kind, it); sys.exit(1)
        n += 1
    print(kind, 'ok', n, 'instances; Gamma on orbit =', want_gamma)

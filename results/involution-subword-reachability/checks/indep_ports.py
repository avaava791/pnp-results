# Independent re-implementation (Claude) of the (ABC)^m reduction in Ports.md (20261228-0659).
# Checks: A,B,C fixed-point-free perfect matchings, AB=BA, union simple cubic bipartite,
# and #accepting trajectories of the wait/move word (ABC)^m == #s-t paths of the layered DAG.
import random, sys, itertools

def rand_dag(rng, m, wmax):
    layers = [[0]] + [list(range(rng.randint(1, wmax))) for _ in range(m - 2)] + [[0]]
    V = [(h, i) for h in range(m) for i in layers[h]]
    out = {v: [] for v in V}; inn = {v: [] for v in V}
    for h in range(m - 1):
        for u in layers[h]:
            for v in layers[h + 1]:
                if rng.random() < 0.5 and len(out[(h, u)]) < 2 and len(inn[(h + 1, v)]) < 2:
                    out[(h, u)].append((h + 1, v)); inn[(h + 1, v)].append((h, u))
    return V, out, inn, (0, 0), (m - 1, 0)

def count_paths(V, out, s, t):
    cnt = {s: 1}
    for v in sorted(V):
        for w in out[v]: cnt[w] = cnt.get(w, 0) + cnt.get(v, 0)
    return cnt.get(t, 0)

def build(V, out, inn, s, t, m):
    z = (m, 0)
    V2 = V + [z]; out2 = {v: list(out[v]) for v in V}; inn2 = {v: list(inn[v]) for v in V}
    out2[t] = out2[t] + [z]; out2[z] = []; inn2[z] = [t]
    assert len(out2[t]) <= 2
    INs, OUTs = [(0, 0), (1, 1)], [(0, 1), (1, 0)]
    P = [(c, v, b) for c in (0, 1) for v in V2 for b in [(0,0),(0,1),(1,0),(1,1)]]
    A = {p: (p[0], p[1], (1 - p[2][0], p[2][1])) for p in P}
    B = {p: (p[0], p[1], (p[2][0], 1 - p[2][1])) for p in P}
    C = {}
    for c in (0, 1):
        for u in V2:
            for k, w in enumerate(out2[u]):
                kin = inn2[w].index(u)
                x, y = (c, u, OUTs[k]), (c, w, INs[kin])
                C[x] = y; C[y] = x
    for p in P:
        if p not in C:
            q = (1 - p[0], p[1], p[2]); assert q not in C
            C[p] = q; C[q] = p
    target = (0, z, INs[0])
    return P, A, B, C, (0, s, (0, 0)), target

def check(rng):
    m = rng.randint(2, 6)
    V, out, inn, s, t = rand_dag(rng, m, 3)
    P, A, B, C, S0, Tg = build(V, out, inn, s, t, m)
    for M in (A, B, C):
        assert all(M[M[p]] == p and M[p] != p for p in P)
    assert all(A[B[p]] == B[A[p]] for p in P)
    edges = set()
    for M in (A, B, C):
        for p in P: edges.add(frozenset((p, M[p])))
    assert len(edges) == 3 * len(P) // 2  # simple: no parallel edges among the 3 matchings
    col = {p: (sum(p[2]) + p[0]) % 2 for p in P}
    assert all(col[p] != col[q] for e in edges for p, q in [tuple(e)])
    word = [A, B, C] * m
    cnt = {S0: 1}
    for g in word:
        new = {}
        for p, c in cnt.items():
            new[p] = new.get(p, 0) + c
            new[g[p]] = new.get(g[p], 0) + c
        cnt = new
    got = cnt.get(Tg, 0); want = count_paths(V, out, s, t)
    return got, want

rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 5)
from collections import Counter
dist = Counter()
for it in range(3000):
    got, want = check(rng)
    if got != want: print('MISMATCH', it, got, want); sys.exit(1)
    dist[want] += 1
print('ok, path-count distribution:', dict(sorted(dist.items())))

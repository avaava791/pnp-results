# #L-hardness for non-involution words with Gamma=K2: (alpha^4 beta)^m, alpha = 4-cycle 00->01->11->10
# on every terminal block, beta = C of the Ports construction plus the dead-end gadget.
# Claim: #accepting trajectories = 4^m * #(s-t paths).
import random, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import indep_ports as Pm
import indep_threshold as T
from indep_count_and_k2 import brute_count
rng = random.Random(31); n = 0
for it in range(2000):
    m = rng.randint(2, 6)
    V, out, inn, s, t = Pm.rand_dag(rng, m, 3)
    P, A, B, C, S0, Tg = Pm.build(V, out, inn, s, t, m)
    cyc = [(0,0),(0,1),(1,1),(1,0)]
    alpha = {p: (p[0], p[1], cyc[(cyc.index(p[2]) + 1) % 4]) for p in P}
    x0, x1 = (0, s, (1, 1)), (1, s, (1, 1))
    C = dict(C)
    D = ['d1', 'd2', 'd3', 'd4']
    for i, d in enumerate(D): alpha[d] = D[(i + 1) % 4]; C[d] = d
    C['d1'], C[x0] = x0, 'd1'; C[x1] = x1
    word = ([alpha] * 4 + [C]) * m
    got = brute_count(word, S0).get(Tg, 0)
    want = Pm.count_paths(V, out, s, t) * 4 ** m
    if got != want: print('MISMATCH', it, got, want); sys.exit(1)
    n += 1
print('K2 non-involution counting: #trajectories = 4^m * #paths on', n, 'instances')

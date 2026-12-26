"""Small finite checks for the odd-threshold manuscript (no claim beyond these cases).

Part 1. For all 65,536 Boolean functions on 4 bits and all 307 affine flats of F_2^4,
compute the one-copy costs a_1, C_1 and the two-copy benchmarks alpha (affine) and
beta (zero slope) from the score formula of Lemma 2.1, and check a_1 = alpha/2 and,
when beta = alpha, C_1 = alpha/2.  Joint flats on several copies are NOT enumerated.

Part 2. For 3,413 deterministic maps T on 1..5 states with absorbing goal 0 and a start
state, compute by dynamic programming the least odd balanced edge list in the graph of
Section 7.1 and compare it with the hitting-time formula 2*max(N,1)+1 of Lemma 7.1.

Requires Python 3.10+ and NumPy.  Expected output: enumeration.txt.
SPDX-License-Identifier: Apache-2.0
"""
from collections import Counter
from itertools import product
import numpy as np

f = np.arange(65536, dtype=np.uint16)
diff = np.zeros((16, len(f)), dtype=np.uint16)
for v in range(16):
    for x in range(16):
        diff[v] |= ((f >> (x ^ v)) & 1) << x
diff ^= f
a = np.full(f.shape, 4, dtype=np.int16)
c = a.copy()
score = np.zeros_like(a)
zero_score = score.copy()
tally = Counter()
for mask in range(1, 65536):
    if mask.bit_count().bit_count() != 1:
        continue
    P = [j for j in range(16) if (mask >> j) & 1]
    H = [y ^ P[0] for y in P]
    if any((mask >> (x ^ v)) & 1 == 0 for v in H for x in P):
        continue
    k = len(P).bit_length() - 1
    tally[k] += 1
    dims = np.zeros_like(a)
    zero = np.zeros_like(a)
    for v in H:
        der = diff[v] & mask
        dims += (der == 0) | (der == mask)
        zero += der == 0
    assert np.all((dims & (dims-1)) == 0) and np.all((zero & (zero-1)) == 0)
    a = np.minimum(a, np.where(dims == len(P), 4-k, 4))
    c = np.minimum(c, np.where(zero == len(P), 4-k, 4))
    score = np.maximum(score, k + np.log2(dims).astype(np.int16))
    zero_score = np.maximum(zero_score, k + np.log2(zero).astype(np.int16))
alpha, beta = 8-score, 8-zero_score
assert np.all(2*a == alpha)
assert np.all((beta > alpha) | (2*c == alpha))
print(tally, Counter(zip(alpha.tolist(), beta.tolist(), a.tolist(), c.tolist())))

freq = Counter()
for m in range(1, 6):
    for tail in product(range(m), repeat=m-1):
        T = (0,) + tail
        for start in range(m):
            edges = {(x, m+r) for x in range(m) for r in [x, T[x]]}
            edges |= {(start, 2*m), (2*m, m)}
            frontier = {(0, 0): 0}
            for i, j in edges:
                b = (1 << i) | (1 << j)
                for (x,p), w in list(frontier.items()):
                    key = (x ^ b, p ^ 1)
                    frontier[key] = min(w+1, frontier.get(key, w+1))
            x, expected = start, None
            for t in range(m):
                if not x:
                    expected = 2*max(t,1) + 1
                    break
                x = T[x]
            assert frontier.get((0,1)) == expected
            freq[expected] += 1
print(freq, sum(freq.values()))

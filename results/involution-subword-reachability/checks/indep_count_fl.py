# Literal test of the FL counting pipeline for Delta(Gamma)<=1 (paper section 5, Theorem 5):
# integer projections h in Hom(Q_e, Z/W), Ramanujan weights c, Kane extraction mod primes,
# 4-register scan for the dihedral generating function, Chinese remaindering. Compared with brute force.
import random, sys, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import indep_threshold as T
from indep_count_and_k2 import brute_count
from collections import deque

def primes_from(lo, count):
    out = []; p = max(lo, 2)
    while len(out) < count:
        if all(p % q for q in range(2, int(p ** .5) + 1)): out.append(p)
        p += 1
    return out

def mobius(n):
    r, p = 1, 2
    while p * p <= n:
        if n % p == 0:
            n //= p
            if n % p == 0: return 0
            r = -r
        p += 1
    return -r if n > 1 else r

def phi(n): return sum(1 for i in range(1, n + 1) if __import__('math').gcd(i, n) == 1)

def cfun(r, W):  # c(r) = sum_{d|W, d|r} d mu(W/d)
    return sum(d * mobius(W // d) for d in range(1, W + 1) if W % d == 0 and r % d == 0)

def G_scan(filt, a, y, l):
    # V[e][0] = sum_z N(z,e) y^z, V[e][1] = sum_z N(z,e) y^{-z}  (mod l)
    yi = pow(y, l - 2, l)
    V = [[1, 1], [0, 0]]
    for o in filt:
        new = [row[:] for row in V]
        for e in (0, 1):
            if o == a:
                new[1 - e][0] = (new[1 - e][0] + V[e][1]) % l
                new[1 - e][1] = (new[1 - e][1] + V[e][0]) % l
            else:
                new[1 - e][0] = (new[1 - e][0] + y * V[e][1]) % l
                new[1 - e][1] = (new[1 - e][1] + yi * V[e][0]) % l
        V = new
    return V

def count_mod(word, s, t, l, info):
    Om, dom, tmap, pairs, iso, occ, n = info
    k = len(pairs)
    W_all = len(dom)
    total = 0
    for e in itertools.product((0, 1), repeat=k):
        se = s
        for i in range(k):
            if e[i]: se = tmap[pairs[i][0]][se]
        rg = [(lambda i: (lambda x: tmap[pairs[i][1]][tmap[pairs[i][0]][x]]))(i) for i in range(k)]
        isog = [(lambda j: (lambda x: tmap[j][x]))(j) for j in iso]
        gens = rg + isog
        # Q_e = R-orbit of se, coordinates via BFS (word in generators)
        coord = {se: tuple([0] * len(gens))}; dq = deque([se])
        while dq:
            x = dq.popleft()
            for gi, g in enumerate(gens):
                y = g(x)
                if y not in coord:
                    c = list(coord[x]); c[gi] += 1; coord[y] = tuple(c); dq.append(y)
        if t not in coord: continue
        W = len(coord)
        # Hom(Q_e, Z/W): assignments to generators consistent on all points
        homs = []
        for vals in itertools.product(range(W), repeat=len(gens)):
            h = {x: sum(c * v for c, v in zip(coord[x], vals)) % W for x in coord}
            if all(h[g(x)] == (h[x] + vals[gi]) % W for x in coord for gi, g in enumerate(gens)):
                homs.append(vals)
        assert len(homs) == W, (len(homs), W)
        ct = coord[t]
        mult = [sum(1 for o in occ if o == j) for j in iso]
        D = (k + len(iso)) * (W - 1)
        assert l > D + 1 and l > 2 * n + 1 and l > W
        acc = 0
        for vals in homs:
            u = sum(c * v for c, v in zip(ct, vals)) % W
            alpha = vals[:k]; beta = vals[k:]
            for x in range(1, l):
                Fx = 1
                for i in range(k):
                    a, b = pairs[i]
                    filt = [o for o in occ if o in (a, b)]
                    # T_i(rho) via extraction of N_i(z, e_i) from G evaluated at all y
                    Gy = {y: G_scan(filt, a, y, l)[e[i]][0] for y in range(1, l)}
                    Px = 0
                    for z in range(-n, n + 1):
                        Nz = (-sum(pow(y, n, l) * Gy[y] * pow(y, l - 1 - (z + n), l) for y in range(1, l))) % l
                        Px = (Px + Nz * pow(x, (z * alpha[i]) % W, l)) % l
                    Fx = Fx * Px % l
                for j in range(len(iso)):
                    m = mult[j]
                    h = pow(2, m - 1, l)
                    Fx = Fx * (h + h * pow(x, beta[j], l)) % l
                inner = sum(cfun((d - u) % W, W) * pow(x, l - 1 - d, l) for d in range(D + 1)) % l
                acc = (acc - Fx * inner) % l
        total = (total + acc * pow(W * phi(W) % l, l - 2, l)) % l
    return total

def crt(res, mods):
    M = 1
    for m in mods: M *= m
    x = 0
    for r, m in zip(res, mods):
        Mi = M // m; x += r * Mi * pow(Mi, -1, m)
    return x % M

def info_of(word, s):
    Om = T.orbit(word, s); dom = sorted(Om); idx = {x: i for i, x in enumerate(dom)}
    restr = [tuple(g[x] for x in dom) for g in word]
    types = []
    for r in restr:
        if r not in types: types.append(r)
    def comm(p, q): return all(p[idx[q[i]]] == q[idx[p[i]]] for i in range(len(dom)))
    nbr = [[j for j in range(len(types)) if j != i and not comm(types[i], types[j])] for i in range(len(types))]
    if any(len(nb) > 1 for nb in nbr): return None
    pairs = sorted({tuple(sorted((i, nb[0]))) for i, nb in enumerate(nbr) if nb})
    occ = [types.index(r) for r in restr]
    iso = [i for i in range(len(types)) if not nbr[i] and i in occ]
    tmap = [{dom[i]: tp[i] for i in range(len(dom))} for tp in types]
    return Om, dom, tmap, pairs, iso, occ, len(word)

rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 21)
done = 0; nonzero = 0
while done < int(sys.argv[2]) if len(sys.argv) > 2 else done < 25:
    inst = T.rand_dihedral_instance(rng)
    if inst is None: continue
    pool, w = inst
    if w > 16: continue
    word = [rng.choice(pool) for _ in range(rng.randint(1, 7))]
    s = rng.randrange(w)
    info = info_of(word, s)
    if info is None or len(info[3]) + len(info[4]) > 3: continue
    b = brute_count(word, s)
    t = rng.choice(sorted(info[0]))
    want = b.get(t, 0)
    n = len(word); Wmax = len(info[1])
    lo = max((len(info[3]) + len(info[4])) * (Wmax - 1) + 2, 2 * n + 2, Wmax + 1)
    mods = primes_from(lo, 1)
    while True:
        M = 1
        for m in mods: M *= m
        if M > 2 ** n: break
        mods.append(primes_from(mods[-1] + 1, 1)[0])
    res = [count_mod(word, s, t, l, info) for l in mods]
    got = crt(res, mods)
    if got != want: print('FL PIPELINE MISMATCH', done, got, want, mods); sys.exit(1)
    done += 1; nonzero += want > 0
print('FL counting pipeline matches brute force on', done, 'instances (nonzero counts:', nonzero, ')')

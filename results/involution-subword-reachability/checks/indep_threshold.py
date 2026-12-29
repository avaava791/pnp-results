# Independent re-implementation (Claude) of the commutation-threshold decision for
# "subword reachability with involutions" (Threshold.md, 20261228-0659), checked against brute force.
# Not a logspace implementation: the abelian step is done by explicit set DP on purpose,
# to test the *reduction* (pattern enumeration + per-pair alternating reduction + sign rule).
import random, itertools, sys
from collections import deque

def brute(word, s):
    S = {s}
    for g in word:
        S = S | {g[x] for x in S}
    return S

def orbit(gens, s):
    seen = {s}; dq = deque([s])
    while dq:
        x = dq.popleft()
        for g in gens:
            y = g[x]
            if y not in seen: seen.add(y); dq.append(y)
    return seen

def compose(f, g, dom):  # f after g
    return {x: f[g[x]] for x in dom}

def decide(word, s, t):
    """Returns True/False, or None when the max-degree<=1 condition fails."""
    Om = orbit(word, s)
    if t not in Om: return False
    dom = sorted(Om)
    restr = [tuple(g[x] for x in dom) for g in word]
    idx = {x: i for i, x in enumerate(dom)}
    types = []
    for r in restr:
        if r not in types: types.append(r)
    T = len(types)
    def comm(p, q):
        return all(p[idx[q[i]]] == q[idx[p[i]]] for i in range(len(dom)))
    nbr = [[j for j in range(T) if j != i and not comm(types[i], types[j])] for i in range(T)]
    if any(len(n) > 1 for n in nbr): return None
    pairs = sorted({tuple(sorted((i, n[0]))) for i, n in enumerate(nbr) if n})
    iso = [i for i in range(T) if not nbr[i]]
    occ = [types.index(r) for r in restr]
    asmap = lambda tp: {dom[i]: dom[idx_] for i, idx_ in enumerate(idx[x] for x in tp)}
    tmap = [asmap(tp) for tp in types]
    # r_i = b_i o a_i
    rgen = []
    for (a, b) in pairs:
        rgen.append(compose(tmap[b], tmap[a], dom))
    isomaps = [tmap[i] for i in iso if any(o == i for o in occ)]
    k = len(pairs)
    # per pair: set of (z,e) reachable from reduced alternating subwords (enumerate ALL subsequences
    # of the filtered word -- independent of the paper's 'earliest fit' argument)
    pair_choices = []
    for (a, b) in pairs:
        filt = [o for o in occ if o in (a, b)]
        res = set()
        L = len(filt)
        if L > 16: raise ValueError('too long for brute subsequences')
        for mask in range(1 << L):
            z, e = 0, 0
            for j in range(L):
                if mask >> j & 1:
                    if filt[j] == a: z, e = -z, 1 - e
                    else: z, e = 1 - z, 1 - e
            res.add((z, e))
        pair_choices.append(res)
    def power(m, z):
        # m^z as map, z may be negative
        out = {x: x for x in dom}
        if z >= 0:
            for _ in range(z): out = compose(m, out, dom)
        else:
            inv = {m[x]: x for x in dom}
            for _ in range(-z): out = compose(inv, out, dom)
        return out
    for v in itertools.product((0, 1), repeat=k):
        # start point f(v)(s): a_i applied (they commute)
        sp = s
        for i, (a, b) in enumerate(pairs):
            if v[i]: sp = tmap[a][sp]
        S = {sp}
        ok = True
        for i in range(k):
            zs = {z for (z, e) in pair_choices[i] if e == v[i]}
            if not zs: ok = False; break
            S = {power(rgen[i], z)[x] for x in S for z in zs}
        if not ok: continue
        for m in isomaps:
            S = S | {m[x] for x in S}
        # r o f(v) applied to s, with r in the product of chosen rotations and isolates:
        # since r's commute with a_j (j != i) but a_i r_i = r_i^{-1} a_i, the total map of a subword
        # is (prod r_i^{z_i} prod iso) o f(e). We apply f(e) first, then rotations.
        if t in S: return True
    return False

def rand_dihedral_instance(rng):
    # Omega = G/H for G = D_n1 x ... x D_nk x Z2^j with random subgroup H, relabelled randomly.
    k = rng.randint(1, 3); j = rng.randint(0, 2)
    ns = [rng.randint(3, 6) for _ in range(k)]
    if k == 3: ns = [rng.randint(3, 4) for _ in range(k)]
    # element: tuple of (x_i, f_i) for each dihedral, then bits
    def mul(g, h):  # g*h as group elements, dihedral elt (x,f) means map y -> x + (-1)^f y
        out = []
        for i in range(k):
            (x1, f1), (x2, f2) = g[i], h[i]
            out.append(((x1 + (-1) ** f1 * x2) % ns[i], (f1 + f2) % 2))
        bits = tuple((p + q) % 2 for p, q in zip(g[k], h[k]))
        return tuple(out) + (bits,)
    e = tuple((0, 0) for _ in range(k)) + (tuple([0] * j),)
    # generate H by 0-2 random elements
    def randel():
        return tuple((rng.randrange(n), rng.randint(0, 1)) for n in ns) + (tuple(rng.randint(0, 1) for _ in range(j)),)
    Hgens = [randel() for _ in range(rng.randint(0, 2))]
    H = {e}; dq = [e]
    while dq:
        x = dq.pop()
        for g in Hgens:
            y = mul(x, g)
            if y not in H: H.add(y); dq.append(y)
    if len(H) > 6: return None
    # all group elements
    allG = [tuple(c) + (bits,) for c in itertools.product(*[[(x, f) for x in range(n) for f in (0, 1)] for n in ns]) for bits in itertools.product((0, 1), repeat=j)]
    cos = {}
    pts = []
    for g in allG:
        key = frozenset(mul(g, h) for h in H)
        if key not in cos: cos[key] = len(pts); pts.append(key)
    if len(pts) > 200: return None
    rep = {}
    for key, i in cos.items(): rep[i] = next(iter(key))
    def act(g):
        return {i: cos[frozenset(mul(mul(g, rep[i]), h) for h in H)] for i in range(len(pts))}
    gens = []
    for i in range(k):
        for c in (0, 1):  # reflections y -> c - y
            el = list(e[:k]); el[i] = (c, 1)
            gens.append(act(tuple(el) + (e[k],)))
        if ns[i] % 2 == 0:  # central rotation by n/2
            el = list(e[:k]); el[i] = (ns[i] // 2, 0)
            gens.append(act(tuple(el) + (e[k],)))
    for b in range(j):
        bits = [0] * j; bits[b] = 1
        gens.append(act(e[:k] + (tuple(bits),)))
    gens.append({x: x for x in range(len(pts))})
    perm = list(range(len(pts))); rng.shuffle(perm)
    gens = [{perm[x]: perm[y] for x, y in g.items()} for g in gens]
    return gens, len(pts)

def rand_involution(rng, w, fixed=True):
    pts = list(range(w)); rng.shuffle(pts)
    g = {x: x for x in range(w)}
    i = 0
    while i + 1 < len(pts):
        if fixed and rng.random() < 0.3: i += 1; continue
        a, b = pts[i], pts[i + 1]; g[a], g[b] = b, a; i += 2
    return g

def main(seed=1, trials=3000):
    rng = random.Random(seed)
    stats = {'yes': 0, 'no': 0, 'skip': 0, 'k': {}}
    for it in range(trials):
        if it % 3 == 0:
            w = rng.randint(2, 7)
            pool = [rand_involution(rng, w) for _ in range(rng.randint(1, 4))]
        else:
            inst = rand_dihedral_instance(rng)
            if inst is None: continue
            pool, w = inst
        word = [rng.choice(pool) for _ in range(rng.randint(0, 12))]
        s = rng.randrange(w)
        reach = brute(word, s)
        for t in range(w):
            d = decide(word, s, t)
            if d is None: stats['skip'] += 1; break
            if d != (t in reach):
                print('MISMATCH', seed, it, s, t, d, t in reach); print(word); sys.exit(1)
            stats['yes' if d else 'no'] += 1
    print(stats)

if __name__ == '__main__':
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 1, int(sys.argv[2]) if len(sys.argv) > 2 else 3000)

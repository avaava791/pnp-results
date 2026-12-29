"""Finite checks only. Tables and caches deliberately materialized."""
from itertools import product, count
from math import gcd, prod
from random import Random
from collections import Counter
from functools import cache


def closure(s, successors):
    seen, todo = {s}, [s]
    while todo:
        for x in successors(todo.pop()):
            if x not in seen:
                seen.add(x)
                todo.append(x)
    return seen


def prime(n):
    return n >= 2 and all(n % d for d in range(2, n))


def mu(n):
    ps = [p for p in range(2, n+1) if n % p == 0 and prime(p)]
    return (-1)**len(ps) if prod(ps) == n else 0


@cache
def weight(w, r):
    return sum(d*mu(w//d) for d in range(1, w+1) if w % d == r % d == 0)


def projections(Q, zero, add):
    w = len(Q)
    multiples = {}
    for x in Q:
        a = [zero]
        while (y := add(a[-1], x)) != zero:
            a.append(y)
            assert len(a) <= w
        multiples[x] = a
    basis = []
    for p in range(2, w+1):
        if w % p or not prime(p):
            continue
        prior = []
        for x in sorted(Q, key=lambda x: (-len(multiples[x]), x)):
            m = k = len(multiples[x])
            while k % p == 0:
                k //= p
            if k != 1 or m == 1:
                continue
            v = multiples[x][m//p]
            if v not in closure(zero, lambda z: (add(z, u) for u in prior)):
                basis.append((x, m))
            prior.append(v)
    digits = list(product(*(range(m) for x, m in basis)))
    coords = {}
    for a in digits:
        z = zero
        for i, (x, m) in zip(a, basis):
            z = add(z, multiples[x][i])
        coords[z] = a
    assert len(digits) == len(coords) == w
    H = [{x: sum(i*j*(w//m) for i,j,(_,m) in zip(a,b,basis)) % w
          for x,b in coords.items()} for a in digits]
    assert len({tuple(h.values()) for h in H}) == w
    phi = sum(gcd(i,w) == 1 for i in range(w))
    for x in Q:
        assert sum(weight(w,h[x]) for h in H) == w*phi*(x == zero)
    return H, w*phi


def extract(values, d, p):
    return -sum(v*pow(x,p-1-d,p) for x,v in enumerate(values,1)) % p


@cache
def coefficients(bits, e, n, p):
    vals = []
    for y in range(1,p):
        a,b,c,d = 1,1,0,0
        for bit in bits:
            u = y if bit else 1
            v = pow(u,-1,p)
            a,b,c,d = (a+u*d)%p,(b+v*c)%p,(c+u*b)%p,(d+v*a)%p
        vals.append(pow(y,n,p)*(c if e else a)%p)
    return [(j-n,extract(vals,j,p)) for j in range(2*n+1)]


def check(word, size, s=0):
    n = len(word)
    O = sorted(closure(s,lambda x: (g[x] for g in word)))
    word = [tuple(O.index(g[x]) for x in O) for g in word]
    types = sorted(set(word))
    pairs, singles = [], []
    for a in types:
        nb = [b for b in types if any(a[b[x]] != b[a[x]] for x in range(len(O)))]
        assert len(nb) <= 1
        if not nb:
            singles.append(a)
        elif a < nb[0]:
            pairs.append((a,nb[0]))
    assert 2**len(pairs) <= len(O)
    R = [tuple(b[x] for x in a) for a,b in pairs] + singles
    result = Counter()
    for e in product(range(2),repeat=len(pairs)):
        base = O.index(s)
        for i,(a,b) in enumerate(pairs):
            if e[i]:
                base = a[base]
        Q = closure(base,lambda x: (g[x] for g in R))
        w = len(Q)
        table = {}
        for y in Q:
            orbit = closure((base,y),lambda u: ((g[u[0]],g[u[1]]) for g in R))
            assert len(orbit) == w
            for x,z in orbit:
                table[x,y] = z
        H, norm = projections(Q,base,lambda x,y: table[x,y])
        D = len(R)*(w-1)
        M, acc = 1, Counter()
        for p in count(max(D+1,2*n+1,w)+1):
            if not prime(p):
                continue
            residue = Counter()
            for h in H:
                vals = [1]*(p-1)
                for i,(a,b) in enumerate(pairs):
                    bits = tuple(g == b for g in word if g in (a,b))
                    terms = coefficients(bits,e[i],n,p)
                    r = h[R[i][base]]
                    vals = [v*sum(c*pow(x,z*r%w,p) for z,c in terms)%p
                            for x,v in enumerate(vals,1)]
                for g in singles:
                    vals = [v*pow(2,word.count(g)-1,p)*(1+pow(x,h[g[base]],p))%p
                            for x,v in enumerate(vals,1)]
                for j in range(D+1):
                    c = extract(vals,j,p)
                    for t in Q:
                        residue[t] += c*weight(w,j-h[t])
            for t in Q:
                acc[t] += M*((residue[t]*pow(norm,-1,p)-acc[t])*pow(M,-1,p)%p)
            M *= p
            if M > 2**n:
                break
        result.update({O[t]: acc[t] for t in Q})
    brute = Counter()
    for mask in range(1<<n):
        x = O.index(s)
        for i,g in enumerate(word):
            if mask >> i & 1:
                x = g[x]
        brute[O[x]] += 1
    assert all(result[t] == brute[t] for t in range(size)), (word,result,brute)
    return len(pairs)


if __name__ == '__main__':
    rng = Random(29)
    shapes = [(),(2,),(4,2),(8,4,2),(9,3),(2,2,2,2),(6,4),(12,2,3),(5,5)]
    for shape in shapes:
        for _ in range(10):
            pts = list(product(*(range(m) for m in shape)))
            rng.shuffle(pts)
            ids = {x:i for i,x in enumerate(pts)}
            def add(i,j):
                return ids[tuple((u+v)%m for u,v,m in zip(pts[i],pts[j],shape))]
            projections(range(len(pts)),ids[(0,)*len(shape)],add)
    print("group tables",len(shapes)*10)
    stats = Counter()
    I,A,B = (0,1,2),(1,0,2),(0,2,1)
    for n in range(5):
        for word in product((I,A,B),repeat=n):
            stats[check(word,3)] += 1
    # Two commuting factors, with interleaving and repeated letters.
    for m in (2,3):
        gens = [tuple(g[i]*m+j for i in I for j in range(m)) for g in (A,B)]
        gens += [tuple(i*m+g[j] for i in I for j in range(m)) for g in (A,B)[:m-1]]
        for _ in range(8):
            word = gens + rng.choices(gens,k=4)
            rng.shuffle(word)
            stats[check(word,3*m,rng.randrange(3*m))] += 1
    # Regular dihedral action, reflection changes rotation coset.
    for m in (3,4,6):
        a,b = [tuple(2*((k-x)%m)+1-j for x in range(m) for j in range(2)) for k in (0,1)]
        stats[check([a,b,b,a,b,a,b,b,a],2*m)] += 1
    stats[check([(0,1,3,2),(0,1,2,3),(1,0,2,3)]*4,4)] += 1
    print("words by pair count",sorted(stats.items()))

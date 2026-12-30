"""Check of the Z2-lift lemma for subword reachability (independent brute force).

Instance: word of permutations g_1..g_n on a finite set, start s, target t.
Question: is there i_1<...<i_m with g_{i_m}...g_{i_1}(s) = t ?

Lemma being tested: if Omega -> Omega' is a 2-to-1 equivariant map (fibres of size 2),
then reach(s->t) holds iff (a) base reachability pi(s)->pi(t) holds and
(b) either the "useful" undirected labelled base graph is unbalanced, or its
potential gives the right bit.  Base reachability is used only as an oracle on
intervals (i,y)->(j,z), which is what makes the lift logspace when the base is.
"""
import random, sys, itertools
from collections import deque

def brute(word, s, t, lo=0, hi=None):
    hi = len(word) if hi is None else hi
    R = {s}
    for g in word[lo:hi]:
        R = R | {g[x] for x in R}
    return t in R

class Lift:
    """Omega = pairs (y,b); word letters given as (perm on base, label function y->bit).
    base_reach(lo,hi,y,z): oracle for base subword reachability on word[lo:hi]."""
    def __init__(self, base_word, labels, base_reach):
        self.bw, self.lab, self.br = base_word, labels, base_reach
        self.n = len(base_word)
    def reach(self, lo, hi, y0, b0, y1, b1):
        if not self.br(lo, hi, y0, y1):
            return False
        # vertices (i,y) with lo<=i<=hi ; useful iff reachable from (lo,y0) and coreaches (hi,y1)
        fw = lambda i, y: self.br(lo, i, y0, y)
        bw = lambda i, y: self.br(i, hi, y, y1)
        # BFS over the double cover of the useful undirected graph, from (lo,y0,0)
        start = (lo, y0, 0)
        seen = {start}; dq = deque([start])
        def nbrs(i, y, b):
            out = []
            if i < hi:      # forward edges from layer i
                g = self.bw[i]
                for (z, lab) in ((y, 0), (g[y], self.lab[i][y])):
                    if fw(i, y) and bw(i + 1, z):
                        out.append((i + 1, z, b ^ lab))
            if i > lo:      # backward edges into layer i
                g = self.bw[i - 1]
                # predecessors x with x->y : stay (x=y,label0) or g[x]=y
                preds = [(y, 0)] + [(x, self.lab[i - 1][x]) for x in range(len(g)) if g[x] == y]
                for (x, lab) in preds:
                    if fw(i - 1, x) and bw(i, y):
                        out.append((i - 1, x, b ^ lab))
            return out
        while dq:
            v = dq.popleft()
            for u in nbrs(*v):
                if u not in seen:
                    seen.add(u); dq.append(u)
        return (hi, y1, b0 ^ b1) in seen

def rand_perm(m):
    p = list(range(m)); random.shuffle(p); return p

def lift_word(base_word, labels):
    """Flatten to permutations on Omega={(y,b)} encoded as 2y+b."""
    out = []
    for g, f in zip(base_word, labels):
        out.append([2 * g[x // 2] + ((x % 2) ^ f[x // 2]) for x in range(2 * len(g))])
    return out

def test_family(name, gen, trials):
    bad = 0; yes = 0
    for _ in range(trials):
        base_word, labels, base_reach_fn = gen()
        L = Lift(base_word, labels, base_reach_fn)
        W = lift_word(base_word, labels)
        m = len(base_word[0]); n = len(base_word)
        for _q in range(6):
            y0, y1 = random.randrange(m), random.randrange(m)
            b0, b1 = random.randrange(2), random.randrange(2)
            lo = random.randrange(n + 1); hi = random.randrange(lo, n + 1)
            a = L.reach(lo, hi, y0, b0, y1, b1)
            c = brute(W, 2 * y0 + b0, 2 * y1 + b1, lo, hi)
            yes += c
            if a != c:
                bad += 1
                print('MISMATCH', name, base_word, labels, (lo, hi, y0, b0, y1, b1), a, c); sys.exit(1)
    print(f'{name}: {trials*6} queries, {yes} reachable, mismatches {bad}')

def gen_lamplighter(kmax=9, nmax=10):
    # imprimitive action of Z2 wr Z_k on Z_k x Z2 : letter (delta, f)
    k = random.randint(2, kmax); n = random.randint(1, nmax)
    bw, lab = [], []
    for _ in range(n):
        d = random.randrange(k)
        bw.append([(x + d) % k for x in range(k)])
        lab.append([random.randrange(2) for _ in range(k)])
    br = lambda lo, hi, y, z, bw=bw: brute(bw, y, z, lo, hi)
    return bw, lab, br

def gen_random_base(mmax=7, nmax=9):
    # arbitrary base permutations (base reachability by brute force oracle)
    m = random.randint(1, mmax); n = random.randint(1, nmax)
    bw = [rand_perm(m) for _ in range(n)]
    lab = [[random.randrange(2) for _ in range(m)] for _ in range(n)]
    br = lambda lo, hi, y, z, bw=bw: brute(bw, y, z, lo, hi)
    return bw, lab, br

def gen_two_level(kmax=6, nmax=8):
    # Omega = Z_k x Z2 x Z2 ; first lift over Z_k, then lift again using the Lift algorithm as base oracle
    k = random.randint(2, kmax); n = random.randint(1, nmax)
    bw, lab1, lab2 = [], [], []
    for _ in range(n):
        d = random.randrange(k)
        bw.append([(x + d) % k for x in range(k)])
        lab1.append([random.randrange(2) for _ in range(k)])
        lab2.append([random.randrange(2) for _ in range(2 * k)])   # depends on (x,b1)
    br0 = lambda lo, hi, y, z: brute(bw, y, z, lo, hi)
    L1 = Lift(bw, lab1, br0)
    W1 = lift_word(bw, lab1)                       # permutations on 2k points
    br1 = lambda lo, hi, u, v: L1.reach(lo, hi, u // 2, u % 2, v // 2, v % 2)
    return W1, lab2, br1

if __name__ == '__main__':
    random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    T = int(sys.argv[2]) if len(sys.argv) > 2 else 300
    test_family('lamplighter Z2 wr Z_k on Z_k x Z2', gen_lamplighter, T)
    test_family('Z2-extension of arbitrary base', gen_random_base, T)
    test_family('two-level extension over Z_k (lift used as base oracle)', gen_two_level, T // 2)

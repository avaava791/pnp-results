#!/usr/bin/env python3
"""Brute-force check of Lemma L0 (window composition) for local families; see PROOF.md.

Setting: f(x) = Phi(h_1(x_{Z_1}), ..., h_K(x_{Z_K})) with Z_v subsets of [N] (overlap allowed),
h_v monotone, Phi monotone.  For a window [a, a+D] and each v put

    G_v(x) = OR_{s=0..N-|Z_v|} ( Thr_{>=s}(x outside Z_v)  AND  B^v_{a-s}(x_{Z_v}) ),

where B^v_b is the band function of h_v on [b, b+D] (0 below b, h_v on [b, b+D], 1 above b+D,
computed here by truth table).  Claims checked by brute force:
  (1) every G_v is monotone,
  (2) G_v(x) = h_v(x_{Z_v}) whenever |x| lies in [a, a+D],
  (3) F = (Phi(G) AND Thr_{>=a}) OR Thr_{>=a+D+1} is monotone, equals f on the window,
      is 0 below a and 1 above a+D.
Control: replacing the selector Thr_{>=s}(x outside Z_v) by Thr_{>=s}(x) (weight of all of x)
must break (2) on some instances.
Usage: python3 local_window_check.py [seed]
"""
import itertools
import random
import sys


def random_monotone(nvars, rng, density=0.5):
    """Random monotone function on nvars variables as a truth table indexed by bitmask:
    up-closure of a random antichain-ish set of minterms."""
    size = 1 << nvars
    # minterms are nonempty (so the function is not constant 1); at least one minterm
    mins = [m for m in range(1, size) if rng.random() < density / bin(m).count("1")]
    if not mins:
        mins = [rng.randrange(1, size)]
    table = [0] * size
    for m in range(size):
        for t in mins:
            if m & t == t:
                table[m] = 1
                break
    return table


def is_monotone(table, nvars):
    size = 1 << nvars
    for m in range(size):
        if table[m]:
            for i in range(nvars):
                if not (m >> i) & 1 and not table[m | (1 << i)]:
                    return False
    return True


def band(table, nvars, b, D):
    """Band function of the monotone function `table` on the window [b, b+D]."""
    out = []
    for m in range(1 << nvars):
        w = bin(m).count("1")
        if w < b:
            out.append(0)
        elif w > b + D:
            out.append(1)
        else:
            out.append(table[m])
    return out


def restrict(x, Z):
    """Bitmask of x restricted to the ordered index list Z."""
    r = 0
    for j, i in enumerate(Z):
        if (x >> i) & 1:
            r |= 1 << j
    return r


STATS = []


def run_instance(rng, N, K, mmax, control=False):
    Zs = [sorted(rng.sample(range(N), rng.randint(1, mmax))) for _ in range(K)]
    hs = [random_monotone(len(Z), rng) for Z in Zs]
    Phi = random_monotone(K, rng)
    overlap = any(set(Zs[i]) & set(Zs[j]) for i in range(K) for j in range(i + 1, K))
    nonconst = sum(1 for h in hs if 0 < sum(h) < len(h)) + (1 if 0 < sum(Phi) < len(Phi) else 0)
    STATS.append((overlap, nonconst, K + 1))
    errors = [0, 0, 0]
    for a in range(0, N + 1):
        for D in range(0, 3):
            # G_v as truth tables over all x
            G = []
            for v, Z in enumerate(Zs):
                mv = len(Z)
                bands = {}
                Gv = [0] * (1 << N)
                for x in range(1 << N):
                    xz = restrict(x, Z)
                    rest = bin(x).count("1") - bin(xz).count("1")
                    sel = bin(x).count("1") if control else rest
                    val = 0
                    for s in range(0, N - mv + 1):
                        if sel >= s:
                            b = a - s
                            if b not in bands:
                                bands[b] = band(hs[v], mv, b, D)
                            if bands[b][xz]:
                                val = 1
                                break
                    Gv[x] = val
                if not is_monotone(Gv, N):
                    errors[0] += 1
                for x in range(1 << N):
                    if a <= bin(x).count("1") <= a + D and Gv[x] != hs[v][restrict(x, Z)]:
                        errors[1] += 1
                        break
                G.append(Gv)
            F = []
            for x in range(1 << N):
                w = bin(x).count("1")
                gx = 0
                for v in range(K):
                    if G[v][x]:
                        gx |= 1 << v
                val = (Phi[gx] and w >= a) or (w >= a + D + 1)
                F.append(1 if val else 0)
            bad = not is_monotone(F, N)
            for x in range(1 << N):
                w = bin(x).count("1")
                hx = 0
                for v, Z in enumerate(Zs):
                    if hs[v][restrict(x, Z)]:
                        hx |= 1 << v
                fx = Phi[hx]
                want = 0 if w < a else (1 if w > a + D else fx)
                if F[x] != want:
                    bad = True
                    break
            if bad:
                errors[2] += 1
    return errors


def main():
    seed = 20261226
    args = [a for a in sys.argv[1:]]
    if args:
        seed = int(args[0])
    rng = random.Random(seed)
    print("seed", seed)
    total = [0, 0, 0]
    count = 0
    for (N, K, mmax, reps) in [(6, 3, 3, 40), (7, 4, 3, 25), (8, 4, 4, 10), (8, 6, 3, 10)]:
        for _ in range(reps):
            e = run_instance(rng, N, K, mmax)
            total = [t + u for t, u in zip(total, e)]
            count += 1
        print("N=%d K=%d |Z_v|<=%d instances=%d (overlap allowed, all windows a=0..N, D=0..2)" % (N, K, mmax, reps))
    print("errors (1) G_v monotone, (2) G_v = h_v on window, (3) band of f correct:", total, "instances:", count)
    ov = sum(1 for o, _, _ in STATS if o)
    nc = sum(c for _, c, _ in STATS)
    tot = sum(t for _, _, t in STATS)
    print("instances with overlapping supports: %d/%d; non-constant pieces (h_v and Phi): %d/%d" % (ov, len(STATS), nc, tot))
    ctot = [0, 0, 0]
    for _ in range(20):
        e = run_instance(rng, 6, 3, 3, control=True)
        ctot = [t + u for t, u in zip(ctot, e)]
    print("[control: selector uses |x| instead of |x outside Z_v|] errors:", ctot, "(expected > 0 in (2))")


if __name__ == "__main__":
    main()

# Check Lemma 4.1 (disjoint matching identity) for small r, D over F2.
# Derived condition: g on D-matchings of r-subsets of [kappa], kappa=rD+D-1:
#   sum_M g_M = 1, and for every partial matching Q (1<=|Q|<=D-1): sum_{M ⊇ Q} g_M = 0.
import itertools, sys
def matchings(slots, D, start=0, used=0, cur=()):
    if len(cur)==D: yield cur; return
    for i in range(start, len(slots)):
        s=slots[i]
        if s & used: continue
        yield from matchings(slots, D, i+1, used|s, cur+(i,))
def solve(r,D):
    kappa=r*D+D-1
    slots=[sum(1<<j for j in c) for c in itertools.combinations(range(kappa),r)]
    Ms=list(matchings(slots,D))
    idx={}
    rows={}  # key: frozenset Q -> bitmask over matchings
    for mi,M in enumerate(Ms):
        for k in range(0,D):
            for Q in itertools.combinations(M,k):
                rows[Q]=rows.get(Q,0)|(1<<mi)
    eqs=[(v, 1 if Q==() else 0) for Q,v in rows.items()]
    # Gaussian elimination over F2
    piv={}
    for v,b in eqs:
        while v:
            h=v.bit_length()-1
            if h in piv:
                pv,pb=piv[h]; v^=pv; b^=pb
            else:
                piv[h]=(v,b); break
        else:
            if b: return kappa,len(Ms),len(eqs),False
    # check symmetric all-ones solution too
    allones = all((bin(v).count('1')%2)==b for v,b in eqs)
    return kappa,len(Ms),len(eqs),True,allones
for r,D in [(1,1),(1,2),(1,4),(1,8),(2,1),(2,2),(3,2),(4,2),(2,4),(5,2),(3,4)][:int(sys.argv[1]) if len(sys.argv)>1 else 10]:
    print((r,D), solve(r,D), flush=True)

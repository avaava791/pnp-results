import itertools, sys
def matchings(slots, D, start=0, used=0, cur=()):
    if len(cur)==D: yield cur; return
    for i in range(start, len(slots)):
        s=slots[i]
        if s & used: continue
        yield from matchings(slots, D, i+1, used|s, cur+(s,))
def witness(r,D):
    kappa=r*D+D-1
    slots=sorted(sum(1<<j for j in c) for c in itertools.combinations(range(kappa),r))
    Ms=list(matchings(slots,D)); n=len(Ms)
    rows={}
    for mi,M in enumerate(Ms):
        for k in range(D):
            for Q in itertools.combinations(M,k): rows[Q]=rows.get(Q,0)|(1<<mi)
    piv={}
    for Q,v in rows.items():
        b=1 if Q==() else 0
        while v:
            h=v.bit_length()-1
            if h in piv: pv,pb=piv[h]; v^=pv; b^=pb
            else: piv[h]=(v,b); break
        else: assert b==0
    # back-substitute: free vars 0
    sol=0
    for h in sorted(piv):
        v,b=piv[h]
        if (bin((v^(1<<h))&sol).count('1')+b)%2: sol|=1<<h
    G=[list(Ms[i]) for i in range(n) if sol>>i&1]
    return kappa,G
r,D=map(int,sys.argv[1:3]); k,G=witness(r,D)
print(k, len(G)); print(str(G).replace(' ',''))

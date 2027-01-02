# Elementary poly-time direct rule for m not a power of 2 (cyclic orbits + sum-zero canonical translate + lex-rank DP).
import sys
from itertools import combinations
from functools import lru_cache
def rule_factory(m):
    q=2*m-1; k=m-1
    @lru_cache(None)
    def cnt(start,left,s):  # number of ways to choose `left` elements from [start,q) with sum ≡ s
        if left==0: return 1 if s%q==0 else 0
        if q-start<left: return 0
        return cnt(start+1,left-1,(s-start)%q)+cnt(start+1,left,s)
    total=cnt(0,k,0)
    def rank(B):  # lex rank of sorted B among sum-zero k-subsets
        r=0; prev=-1; s=0; B=sorted(B)
        for idx,b in enumerate(B):
            for c in range(prev+1,b):
                r+=cnt(c+1,k-idx-1,(-(s+c))%q)
            s+=b; prev=b
        return r
    def red(A):  # A subset of range(2m), |A|=m; point 2m-1 plays the fixed point
        has = (2*m-1) in A
        Ap = set(A) if has else set(range(2*m))-set(A)
        B=[x for x in Ap if x!=2*m-1]
        t=(-sum(B)*pow(k,-1,q))%q
        B0=[(x+t)%q for x in B]; assert sum(B0)%q==0
        v = rank(B0) < total//2
        return v if has else (not v)
    return red,total
for m in range(2,int(sys.argv[1])+1):
    if m&(m-1)==0: continue
    red,total=rule_factory(m); n=2*m; d=[0]*n
    for A in combinations(range(n),m):
        v=1 if red(A) else -1
        assert red(tuple(sorted(set(range(n))-set(A))))!=red(A)
        for i in A: d[i]+=v
    print(m,total,all(x==0 for x in d))

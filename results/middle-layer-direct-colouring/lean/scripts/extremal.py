# Power-of-2 corollary: remove the three quarter-block red sets -> regular intersecting family of size N-3.
import sys
import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from rule import c
from itertools import combinations
for m in (4,8):
    n=2*m; q=m//2
    quarters=[list(range(j*q,(j+1)*q)) for j in range(4)]
    removed=[frozenset(quarters[0]+quarters[j]) for j in (1,2,3)]
    fam=[]
    for A in combinations(range(n),m):
        x=[1 if i in A else -1 for i in range(n)]
        if c(x)==1 and frozenset(A) not in removed: fam.append(frozenset(A))
    assert all(c([1 if i in R else -1 for i in range(n)])==1 for R in removed)
    deg=[sum(i in A for A in fam) for i in range(n)]
    inter=all(A&B for A,B in combinations(fam,2)) if m==4 else 'skip(pairwise)'
    from math import comb
    N=comb(n,m)//2
    print(m,len(fam),N-3,set(deg),inter)

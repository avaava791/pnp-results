# Independent implementation of the rule exactly as written in Section 2 of paper.md (not the Lean code).
import sys
from itertools import combinations
def split(x):
    u=[];z=[]
    for a,b in zip(x[0::2],x[1::2]):
        (u if a!=b else z).append(a if a!=b else a)
    return u,z
def pow2(k): return k>=2 and (k&(k-1))==0
def h(x):
    if len(x)==2: return 1
    u,z=split(x); r=len(u)
    if r==0: return h(z)
    if r==1: return u[0]*z[0]
    return u[0]*u[1]
def c(x):
    m=len(x)//2
    if m==2: return x[0]
    u,z=split(x); r=len(u)
    if r==0: v=c(z)
    elif r==1: v=u[0]*h(z)
    elif r==2: v=u[0]*u[1]*z[0]
    else: v=u[0]*u[1]*u[2]
    if pow2(m-1) and r==m and len(set(u))==1: v=-v
    return v
if __name__=="__main__":
 for m in range(2,int(sys.argv[1])+1):
     n=2*m; d=[0]*n; dd={}
     cnt=0
     for A in combinations(range(n),m):
         x=[1 if i in A else -1 for i in range(n)]
         v=c(x); assert v in (1,-1)
         assert c([-a for a in x])==-v
         for i in A: d[i]+=v
         cnt+=1
     exp=[(3 if i<m//2 else -1) if pow2(m) else 0 for i in range(n)]
     print(m,cnt,d==exp, d if n<=16 else '')

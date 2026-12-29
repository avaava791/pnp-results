import random, sys, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import indep_threshold as T
from collections import Counter
# 1) k distribution and |Omega| >= 2^k check on dihedral instances
rng = random.Random(7); kc = Counter(); viol = 0; tight = 0
for it in range(600):
    inst = T.rand_dihedral_instance(rng)
    if inst is None: continue
    gens, w = inst
    s = 0
    Om = T.orbit(gens, s); dom = sorted(Om); idx = {x:i for i,x in enumerate(dom)}
    types = []
    for g in gens:
        r = tuple(g[x] for x in dom)
        if r not in types: types.append(r)
    def comm(p,q): return all(p[idx[q[i]]]==q[idx[p[i]]] for i in range(len(dom)))
    deg = [sum(1 for j in range(len(types)) if j!=i and not comm(types[i],types[j])) for i in range(len(types))]
    if max(deg) > 1: kc['deg>1'] += 1; continue
    k = sum(1 for d in deg if d==1)//2
    kc[k] += 1
    if len(Om) < 2**k: viol += 1
    if len(Om) == 2**k: tight += 1
print('k counts', dict(kc), 'violations of |Om|>=2^k:', viol, 'tight:', tight)
# 2) alternating-subword characterization vs all subsets
rng = random.Random(3); bad = 0
for it in range(4000):
    L = rng.randint(0, 12)
    filt = [rng.randint(0,1) for _ in range(L)]
    brute = set()
    for mask in range(1<<L):
        z=e=0
        for j in range(L):
            if mask>>j&1:
                if filt[j]==0: z,e=-z,1-e
                else: z,e=1-z,1-e
        brute.add((z,e))
    con = [x for i,x in enumerate(filt) if i==0 or x!=filt[i-1]]
    l = len(con); claim = {(0,0)}
    for start, maxlen in ((0,l),(1,l-1)):
        if start >= l: continue
        for ln in range(1, maxlen+1):
            z=e=0
            for j in range(ln):
                x = con[start+j]
                if x==0: z,e=-z,1-e
                else: z,e=1-z,1-e
            claim.add((z,e))
    if claim != brute: bad += 1
print('alternating characterization mismatches:', bad)

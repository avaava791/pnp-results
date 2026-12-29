"""All two-state two-step binary transition tables, including parallel arcs."""
from itertools import product
from collections import Counter


def normalize(steps):
    # Allocate a depth-two in-tree to each target, indexed by (source,choice).
    edges = []
    for i, step in enumerate(steps):
        for j, v in enumerate(step):
            if v is not None:
                edges.append((16*i+j//2, 16*i+2+4*v+j))
        for v in range(2):
            for j in range(4):
                edges.append((16*i+2+4*v+j,16*i+10+2*v+j//2))
            for j in range(2):
                edges.append((16*i+10+2*v+j,16*(i+1)+v))
    return edges, 16*len(steps)+1, 3*len(steps)+1


def test(edges, t, m, expected, kind):
    z = t+1
    edges = edges+[(t,z)]
    n = 8*(z+1)
    size = n+{'K3':3,'K2':4,'P3':8}[kind]
    a,b,c = [list(range(size)) for _ in range(3)]
    def link(x,y):
        c[x],c[y] = y,x
    for x in range(size if kind != 'K3' else n):
        a[x] = x^2 if kind != 'K2' else x-x%4+[1,3,0,2][x%4]
        b[x] = x^1
        if x < n or kind == 'P3':
            c[x] = x^4
    inc,out = Counter(),Counter()
    for u,v in edges:
        for copy in (0,4):
            link(8*u+copy+1+out[u],8*v+copy+3*inc[v])
        inc[v] += 1
        out[u] += 1
    assert max(inc.values()) <= 2 and max(out.values()) <= 2
    link(3,n+4 if kind == 'P3' else n)
    if kind == 'K3':
        a[n:n+2] = [n+1,n]
        b[n+1:] = [n+2,n+1]
        link(7,n+2)
    elif kind == 'P3':
        link(7,n)
    else:
        c[7] = 7
    letters = [a,c] if kind == 'K2' else [a,b,c]
    O = {0}
    todo = [0]
    while todo:
        x = todo.pop()
        for g in letters:
            if g[x] not in O:
                O.add(g[x])
                todo.append(g[x])
    assert n in O and len({tuple(g[x] for x in sorted(O)) for g in letters}) == len(letters)
    for i,g in enumerate(letters):
        assert sorted(g) == list(range(size))
        if g is a and kind == 'K2':
            assert all(g[g[g[g[x]]]] == x != g[g[x]] for x in range(size))
        else:
            assert all(g[g[x]] == x for x in range(size))
        for f in letters[:i]:
            assert any(g[f[x]] != f[g[x]] for x in O) == (kind != 'P3' or g is c)
    if kind == 'P3':
        for x in range(size):
            assert len({x,a[x],b[x],c[x]}) == 4
            assert all(((x%8).bit_count()+(g[x]%8).bit_count())%2 for g in letters)
    paths = Counter({0:1})
    for g in ([a,a,a,c] if kind == 'K2' else letters)*m:
        for x,k in list(paths.items()):
            paths[g[x]] += k
    actual = paths[8*z]
    assert (bool(actual) == bool(expected) if kind == 'K2' else actual == expected)


if __name__ == '__main__':
    hist = Counter()
    for raw in product((None,0,1),repeat=8):
        steps = raw[:4],raw[4:]
        expected = sum(v is not None and steps[1][2*v+j] == 1
                       for v in steps[0][:2] for j in range(2))
        edges,t,m = normalize(steps)
        paths = Counter({0:1})
        for x,y in edges:
            paths[y] += paths[x]
        assert paths[t] == expected
        hist[expected] += 1
        for kind in ('P3','K3','K2'):
            test(edges,t,m,expected,kind)
    print("tables by accepting count",sorted(hist.items()))
    for kind in ('P3','K3','K2'):
        test([],0,1,1,kind)
        test([],1,1,0,kind)
    print("one-layer cases OK")

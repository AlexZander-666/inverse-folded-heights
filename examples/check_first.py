"""Pinned controls. Only the one specified cell-side is removed, in memory."""
from copy import copy
from itertools import product
from fold72 import Fiber, visits


def literal(d, u):
    word = list(range(d, 0, -1)) + list(range(1, d+1))
    counts = [0] * d
    for t in range(u):
        counts[word[t % len(word)]-1] += 1
    return tuple(counts)


def forward(a, b):
    d = len(a)
    assert len(b) == d
    for vector in (a, b):
        assert min(vector) >= 0 and all(u >= v for u, v in zip(vector, vector[1:]))
    return tuple(tuple(1 + literal(d, a[i])[j] + literal(d, b[j])[i]
                       for j in range(d)) for i in range(d))


def table(g):
    return tuple((min(xs), max(xs)) for xs in g.dom)


def check():
    pos = ((3, 2), (2, 1))
    neg = ((6, 2), (2, 1))
    lam = (3, 2, 1, 1, 1)
    d = sum(x >= i for i, x in enumerate(lam, start=1))
    a = tuple(x - d for x in lam[:d])
    b = tuple(sum(x >= j for x in lam)-d for j in range(1, d+1))
    assert d == 2 and (a,b) == ((1,0),(3,0))
    assert literal(2,1) == (0,1) and literal(2,3) == (2,1)
    assert forward(a,b) == pos
    good = Fiber(pos)
    exact = Fiber(neg)
    assert good.dom == exact.dom and good.chains == exact.chains
    ix = tuple(row.index(t) for row,t in zip(good.dom, a+b))
    assert good.extend(ix) == (a,b)
    print('Example 3.7',lam,'->',a,b,'->',forward(a,b),'indices',ix)
    print('H*',neg,'inclusive intervals',table(exact),'nodes',exact.nodes)
    assert table(exact) == ((0,3),(0,1),(0,7),(0,3))
    for row in exact.dom:
        for x in row:
            assert tuple(visits(d,k,x) for k in range(d)) == literal(d,x)
    # Even with nonincreasing vectors, each individual equation has a witness.
    individual = (((3,0),(6,0)), (a,b), (a,b), (a,b))
    for (i,j), (u,v) in zip(product(range(d), repeat=2), individual):
        assert all(x in row for row,x in zip(exact.dom,u+v))
        assert forward(u,v)[i][j] == neg[i][j]
    print('individual witnesses in fixed domains',individual)
    assert exact.extend() is None
    weak = copy(exact)
    tag = ('lower',0,0)
    weak.edges = [e for e in exact.edges if e[2] != tag]
    removed = [e for e in exact.edges if e[2] == tag]
    assert removed and len(weak.edges) + len(removed) == len(exact.edges)
    assert weak.chains is exact.chains and weak.dom is exact.dom and weak.H is exact.H
    assert any(e[2] == ('upper',0,0) for e in weak.edges)
    print('full infeasible; same graph labels; edges',len(exact.edges),
          'removed only',tag,len(removed),'retained',len(weak.edges))
    assert weak.extend(ix) == (a,b) and exact.extend(ix) is None
    out = weak.extend()
    assert out is not None
    actual = forward(*out)
    violations = [(i+1,j+1,actual[i][j],neg[i][j])
                  for i,j in product(range(d),repeat=2) if actual[i][j] != neg[i][j]]
    assert violations == [(1,1,3,6)]
    print('relaxation gives',out,'literal',actual,'violations (i,j,actual,required)',violations)
    for n in (1,5):
        g = Fiber(((n,),))
        pairs = []
        for p,x in enumerate(g.dom[0]):
            for q,y in enumerate(g.dom[1]):
                if g.extend((p,q)) is not None:
                    pairs.append((x,y))
        assert pairs == [(n-1-r,r) for r in reversed(range(min(2,n)))]
        hooks = [(x-2*t,y+2*t) for x,y in pairs for t in range(x//2+1)]
        assert sorted(hooks) == [(i,n-1-i) for i in range(n)]
        print('d=1 H=',n,'normalized',pairs,'hooks',hooks)
    print('FIRST PASS')


if __name__ == '__main__':
    check()

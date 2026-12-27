"""Replay only the pinned instances. Build the comparison answers from the original word."""
from io import StringIO
import json
from check_first import check, forward
from enumerate72 import (Fiber, representatives, solutions, decide, compressed, binary_pair,
                         read_matrix, indices)


class Meter(Fiber):
    calls = 0
    def extend(self, prefix=()):
        self.calls += 1
        return super().extend(prefix)


def graph_decode(data, ix):
    """Interpret a serialized chain certificate without using the reachability implementation."""
    if data.get('empty'):
        return None
    chain = data['thresholds']
    assignment = {data['true']: True, data['false']: False}
    values = []
    for i,(labels,p,window) in enumerate(zip(chain, ix, data['intervals'])):
        lo, end = (int(x,2) for x in window)
        assert 0 <= p < end - lo == len(labels)-1
        for level, z in enumerate(labels):
            assert assignment.setdefault(z,level <= p) == (level <= p)
        values.append(lo+p if i < len(ix)//2 else end-1-p)
    if any(assignment[u] and not assignment[v] for u,v in data['edges']):
        return None
    d = int(data['d'],2)
    return tuple(values[:d]), tuple(values[d:])


def verify(H, expected):
    d, m = len(H), 2*len(H)
    g = Meter(read_matrix(StringIO(json.dumps(binary_pair(H)))))
    cert = json.loads(json.dumps(compressed(g)))
    status = ('empty','unique','multiple')[min(len(expected),2)]
    assert decide(g) == status
    canonical = {}
    for a,b in expected:
        t = b[-1]//m
        pair = (tuple(x+m*t for x in a),tuple(y-m*t for y in b))
        canonical.setdefault(pair,[]).append(t)
        assert forward(a,b) == H
        assert graph_decode(cert, indices(g,pair)) == pair
    reps = list(representatives(g))
    assert reps == sorted(canonical, key=lambda p: indices(g,p))
    for pair in reps:
        ix = indices(g,pair)
        for r in range(2*d+1):
            first = next(x for x in reps if indices(g,x)[:r] == ix[:r])
            assert g.extend(ix[:r]) == first
        assert sorted(canonical[pair]) == list(range(pair[0][-1]//m+1))
    g.calls = 0
    iterator = solutions(g)
    actual, calls = [], []
    while True:
        before = g.calls
        item = next(iterator,None)
        calls.append(g.calls-before)
        if item is None:
            break
        assert tuple(tuple(int(x,2) for x in row) for row in binary_pair(item)) == item
        actual.append(item)
    assert calls[0] == 1 and max(calls) <= 9*d*d
    assert sorted(actual) == sorted(expected) and len(set(actual)) == len(expected)
    print('H', H, status, 'representatives',reps,'outputs',actual,'oracle calls incl end',calls)


if __name__ == '__main__':
    check()
    # Last cell fixes A2=B2=0. The off-diagonals force A1,B1 in 1..3.
    # For that interval f1(u)=u-1. The top-left 3 means A1+B1=4.
    verify(((3,2),(2,1)), [((i,0),(4-i,0)) for i in range(1,4)])
    verify(((6,2),(2,1)), [])
    for n in (1,5):
        verify(((n,),), [((n-1-i,),(i,)) for i in range(n)])
    print('REPLAY PASS')

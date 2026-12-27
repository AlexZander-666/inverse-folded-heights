"""Polynomial-delay iteration for the binary folded partition fibers.

Input on stdin: a square JSON matrix of positive binary strings.
Use "decide" or "graph" for a decision or the compressed representation.
The default streams a JSON line of binary arm and leg vectors per solution.
"""
import argparse
import json
import sys

from fold72 import Fiber


def indices(g, pair):
    a, b = pair
    return tuple(row.index(x) for row, x in zip(g.dom, a + b))


def successor(g, pair):
    """Rightmost possible increase followed by the least shared-chain completion."""
    current = indices(g, pair)
    for i in range(len(current)-1, -1, -1):
        for p in range(current[i]+1, len(g.dom[i])):
            new = g.extend(current[:i] + (p,))
            if new is not None:
                return new
    return None


def representatives(g):
    pair = g.extend()
    while pair is not None:
        yield pair
        pair = successor(g, pair)


def solutions(g):
    m = 2*g.d
    for a, b in representatives(g):
        last = a[-1] // m
        t = 0
        while t <= last:
            yield tuple(x-m*t for x in a), tuple(x+m*t for x in b)
            t += 1


def decide(g):
    pair = g.extend()
    if pair is None:
        return 'empty'
    if pair[0][-1] >= 2*g.d or successor(g, pair) is not None:
        return 'multiple'
    return 'unique'


def bits(n):
    return format(n, 'b')


def binary_pair(pair):
    return [[bits(x) for x in row] for row in pair]


def compressed(g):
    """Binary half-open intervals. The second half is traversed in reverse."""
    if not g.chains:
        return {'d': bits(g.d), 'empty': True}
    return {'d': bits(g.d),
            'intervals': [[bits(min(row[0],row[-1])), bits(max(row[0],row[-1])+1)]
                          for row in g.dom],
            'thresholds': [[bits(u) for u in row] for row in g.chains],
            'edges': [[bits(u),bits(v)] for u,v,_ in g.edges],
            'true': '0', 'false': '1', 'period': bits(2*g.d)}


def read_matrix(stream):
    def read(x):
        if not isinstance(x, str) or not x or set(x) - {'0','1'}:
            raise ValueError('expected a binary string')
        return int(x,2)
    matrix = json.load(stream)
    if not isinstance(matrix, list) or not all(isinstance(row, list) for row in matrix):
        raise ValueError('expected a matrix')
    return [[read(x) for x in row] for row in matrix]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', nargs='?', choices=['list', 'decide', 'graph'], default='list')
    args = parser.parse_args()
    try:
        g = Fiber(read_matrix(sys.stdin))
    except ValueError as exc:
        parser.error(str(exc))
    if args.mode == 'decide':
        print(decide(g))
    elif args.mode == 'graph':
        print(json.dumps(compressed(g), separators=(',',':')))
    else:
        for pair in solutions(g):
            print(json.dumps(binary_pair(pair), separators=(',',':')), flush=True)


if __name__ == '__main__':
    main()

"""Portable bit format for the folded inverse. One ASCII character per logical bit.

pack    reads a JSON square of positive binary strings and writes the bit sequence.
decide  and list consume only that bit sequence. There is no matrix in the decoder.
Fields after the unary width prefix are little-endian, as in Fold72.Storage.word.
The CLI validates the layout; the mathematical guarantee is for outputs of pack.
"""
import argparse
import json
import sys

from fold72 import domains, visits, Fiber, TRUE, FALSE
from enumerate72 import decide, solutions, binary_pair, read_matrix


def rules(H, D):
    """The same threshold quadrants, in the order of Compile.lean."""
    d = len(H)
    for i in range(d-1):
        for p, x in enumerate(D[i+1]):
            for q, y in enumerate(D[i]):
                if y < x:
                    yield i+1, p, i, q+1
    for j in range(d, 2*d-1):
        for p, x in enumerate(D[j]):
            for q, y in enumerate(D[j+1]):
                if x < y:
                    yield j, p, j+1, q+1
    for i in range(d):
        for j in range(d):
            k = d+j
            a = [visits(d, j, x) for x in D[i]]
            b = [visits(d, i, y) for y in D[k]]
            for p, x in enumerate(a):
                for q, y in enumerate(b):
                    if 1+x+y > H[i][j]:
                        yield i, p, k, q+1
            for q, y in enumerate(b):
                for p, x in enumerate(a):
                    if 1+x+y < H[i][j]:
                        yield k, q, i, p+1


def pack(H):
    D = domains(H)
    d = len(H)
    g = 7 + 4*(1+d.bit_length()+max(map(max, H)).bit_length())
    arcs = list(rules(H, D))
    data = [d, len(arcs)] + [r.start + int(i >= d) for i, r in enumerate(D)]
    data.extend(map(len, D))
    for edge in arcs:
        data.extend(edge)
    if any(x < 0 or x.bit_length() > g for x in data):
        raise ArithmeticError('field does not fit')
    return '1'*g + '0' + ''.join(format(x, 'b').zfill(g)[::-1] for x in data)


class Archive(Fiber):
    def __init__(self, bits):
        g = bits.find('0')
        if g <= 0 or set(bits) - {'0', '1'}:
            raise ValueError('expected a positive unary field width and binary data')
        data = bits[g+1:]
        if len(data) < 2*g or len(data)%g:
            raise ValueError('incomplete header or partial field')
        xs = [int(data[k:k+g][::-1], 2) for k in range(0, len(data), g)]
        d, size = xs[:2]
        if d < 1 or len(xs) != 2+4*d+4*size:
            raise ValueError('inconsistent field count')
        base, width = xs[2:2+2*d], xs[2+2*d:2+4*d]
        if any(w > 5*d for w in width) or any(base[i] < width[i] for i in range(d, 2*d)):
            raise ValueError('invalid window')
        self.d = d
        self.dom = tuple(range(x, x+w) if i < d else range(x-1, x-w-1, -1)
                         for i, (x, w) in enumerate(zip(base, width)))
        self.nodes = 2
        self.chains, self.edges = [], []
        for k in range(2+4*d, len(xs), 4):
            i,p,j,q = xs[k:k+4]
            if i >= 2*d or j >= 2*d or p > width[i] or q > width[j]:
                raise ValueError('invalid threshold')
        if 0 in width:
            self.edges.append((TRUE, FALSE, None))
            return
        for w in width:
            last = self.nodes+w-1
            chain = [TRUE, *range(self.nodes, last), FALSE]
            self.chains.append(chain)
            self.nodes = last
            self.edges.extend((v,u,None) for u,v in zip(chain,chain[1:]))
        for k in range(2+4*d, len(xs), 4):
            i,p,j,q = xs[k:k+4]
            self.edges.append((self.chains[i][p],self.chains[j][q],None))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=['pack','list','decide'])
    mode = parser.parse_args().mode
    try:
        if mode == 'pack':
            sys.stdout.write(pack(read_matrix(sys.stdin)))
            return
        graph = Archive(sys.stdin.read().strip())
    except ValueError as exc:
        parser.error(str(exc))
    if mode == 'decide':
        print(decide(graph))
    else:
        for x in solutions(graph):
            print(json.dumps(binary_pair(x), separators=(',',':')), flush=True)


if __name__ == '__main__':
    main()

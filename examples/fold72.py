"""Inverse folded heights. All coordinates zero-based in code, heights include the square."""
from collections import deque


def visits(d, k, u):
    """Count visits to position k (0..d-1) in the first u steps, in binary."""
    q, r = divmod(u, d)
    return q + int(k < r if q % 2 else k >= d - r)


def domains(H):
    """Actual canonical values, indexed in increasing arm and decreasing leg order."""
    d = len(H)
    if d < 1 or any(len(row) != d or any(type(x) is not int or x < 1 for x in row)
                    for row in H):
        raise ValueError("expected a nonempty square of positive integers")
    a = [range(d * max(0, row[-1] - 4), d * row[-1]) for row in H]
    b = []
    for x in H[-1][:-1]:
        delta = x - H[-1][-1]
        lo = d * max(0, delta - 2)
        end = d * max(0, delta + 3)
        b.append(range(end - 1, lo - 1, -1))
    return tuple(a + b + [range(2*d - 1, -1, -1)])


TRUE, FALSE = 0, 1


class Fiber:
    """A shared implication graph. Branch on actual value-table indices only."""

    def __init__(self, H):
        self.H = tuple(tuple(row) for row in H)
        self.d = d = len(self.H)
        self.dom = D = domains(self.H)
        self.chains = C = []
        self.edges = E = []
        self.nodes = 2
        if any(not row for row in D):
            E.append((TRUE, FALSE, ("empty",)))
            return
        for i, row in enumerate(D):
            start = self.nodes
            self.nodes += len(row) - 1
            chain = [TRUE, *range(start, self.nodes), FALSE]
            C.append(chain)
            E.extend((v, u, ("chain", i)) for u, v in zip(chain, chain[1:]))
        for i in range(2*d - 1):
            if i == d - 1:
                continue
            for p, x in enumerate(D[i]):
                for q, y in enumerate(D[i+1]):
                    if x < y:
                        if i < d:
                            E.append((C[i+1][q], C[i][p+1], ("order", i)))
                        else:
                            E.append((C[i][p], C[i+1][q+1], ("order", i)))
        for i in range(d):
            for j in range(d):
                k = d + j
                target = self.H[i][j] - 1
                a = [visits(d, j, u) for u in D[i]]
                b = [visits(d, i, v) for v in D[k]]
                for p, u in enumerate(a):
                    for q, v in enumerate(b):
                        if u + v > target:
                            E.append((C[i][p], C[k][q+1], ("upper", i, j)))
                        elif u + v < target:
                            E.append((C[k][q], C[i][p+1], ("lower", i, j)))

    def extend(self, prefix=()):
        """Return one canonical pair extending a prefix of indices, or None."""
        if len(prefix) > len(self.chains):
            return None
        graph = [[] for _ in range(self.nodes)]
        for u, v, _ in self.edges:
            graph[u].append(v)
        for i, p in enumerate(prefix):
            if p < 0 or p >= len(self.dom[i]):
                return None
            graph[TRUE].append(self.chains[i][p])
            graph[self.chains[i][p+1]].append(FALSE)
        queue = deque([TRUE])
        seen = bytearray(self.nodes)
        seen[TRUE] = 1
        while queue:
            for v in graph[queue.popleft()]:
                if v == FALSE:
                    return None
                if not seen[v]:
                    seen[v] = 1
                    queue.append(v)
        val = tuple(row[sum(seen[z] for z in chain)-1]
                    for row, chain in zip(self.dom, self.chains))
        return val[:self.d], val[self.d:]

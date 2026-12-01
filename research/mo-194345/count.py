"""Exact labelled graph census by edges and all four three-vertex profiles."""
from collections import Counter
from itertools import combinations, product

ZERO = (0,) * 5
EDGE = (1, 0, 0, 0, 0)
TRIPLE = tuple(tuple(int(i == j + 1) for i in range(5)) for j in range(4))


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def census(vertices, weights):
    """Multiply edge-choice weights and one profile marker for each triple."""
    if len(vertices) < 2:
        return Counter({ZERO: 1})
    middle = len(vertices) // 2
    left, right = vertices[:middle], vertices[middle:]
    cross = list(product(left, right))
    out = Counter()
    for bits in product(range(2), repeat=len(cross)):
        assignment = dict(zip(cross, bits))
        shift = ZERO
        for e, b in assignment.items():
            shift = add(shift, weights[e][b])
        halves = []
        for side, other, is_left in [(left, right, True), (right, left, False)]:
            local = {}
            for u, v in combinations(side, 2):
                pairs = [((u, w), (v, w)) if is_left else ((w, u), (w, v))
                         for w in other]
                marker = list(weights[u, v])
                for e, f in pairs:
                    count = assignment[e] + assignment[f]
                    for b in (0, 1):
                        marker[b] = add(marker[b], TRIPLE[count + b])
                local[u, v] = marker
            halves.append(census(side, local))
        for a, ca in halves[0].items():
            fixed = add(shift, a)
            for b, cb in halves[1].items():
                out[add(fixed, b)] += ca * cb
    return out


def profile(n):
    vertices = tuple(range(n))
    return census(vertices, {edge: (ZERO, EDGE) for edge in combinations(vertices, 2)})


def direct(n):
    edges = list(combinations(range(n), 2))
    triangles = [(edges.index((i, j)), edges.index((i, k)), edges.index((j, k)))
                 for i, j, k in combinations(range(n), 3)]
    out = Counter()
    for bits in product(range(2), repeat=len(edges)):
        c = [0] * 4
        for i, j, k in triangles:
            c[bits[i] + bits[j] + bits[k]] += 1
        out[(sum(bits), *c)] += 1
    return out


if __name__ == "__main__":
    for n in range(7):
        result = profile(n)
        assert result == direct(n)
        print(n, len(result), sum(result.values()))

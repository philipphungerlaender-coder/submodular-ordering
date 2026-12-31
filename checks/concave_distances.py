"""Single-row facility layout with concave costs of the distances (the example after Corollary 8).

The cost of a pair {u, v} is c[u, v] * h(d), where d is the distance between the centers and h is a random concave and nondecreasing
function that can be different for every pair. For a tournament, d is (l[u] + l[v]) / 2 plus the lengths of all z with u -> z -> v or
v -> z -> u. The program compares the minimum over all tournaments with the minimum over all orders, in exact arithmetic. For every order it
also checks that this formula gives the distance between the centers. Run: python3 concave_distances.py
"""
import random
from fractions import Fraction
from itertools import combinations, permutations, product

random.seed(5)


def cost(arc, n, l, c, h):
    total = Fraction(0)
    for u, v in combinations(range(n), 2):
        between = sum(l[z] for z in range(n) if z not in (u, v) and ((arc[u][z] and arc[z][v]) or (arc[v][z] and arc[z][u])))
        total += c[u, v] * h[u, v](Fraction(l[u] + l[v], 2) + between)
    return total


for n, instances in ((4, 400), (5, 60)):
    pairs = list(combinations(range(n), 2))
    exceptions = 0
    for _ in range(instances):
        l = [random.randint(0, 6) for _ in range(n)]
        c = {p: random.choice((0, 1, 2, 5)) for p in pairs}
        h = {}
        for p in pairs:
            r, a = random.randint(1, 12), random.randint(0, 3)
            h[p] = lambda x, r=r, a=a: min(x, Fraction(r)) + a * min(x, Fraction(r, 2))
        best = None
        for q in permutations(range(n)):
            position = {v: i for i, v in enumerate(q)}
            arc = [[u != v and position[u] < position[v] for v in range(n)] for u in range(n)]
            center, start = {}, 0
            for v in q:
                center[v] = start + Fraction(l[v], 2)
                start += l[v]
            value = sum(c[p] * h[p](abs(center[p[0]] - center[p[1]])) for p in pairs)
            assert value == cost(arc, n, l, c, h)
            best = value if best is None else min(best, value)
        for bits in product((False, True), repeat=len(pairs)):
            arc = [[False] * n for _ in range(n)]
            for bit, (u, v) in zip(bits, pairs):
                arc[u][v], arc[v][u] = bit, not bit
            exceptions += cost(arc, n, l, c, h) < best
    print(f"n = {n}: {instances} instances, {2 ** len(pairs)} tournaments each, {exceptions} exceptions")

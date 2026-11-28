"""Independent finite checks for prescribed Ramsey inputs. Python 3.9+, standard library."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, factorial

PAIRS = list(combinations(range(5), 2))
INDEX = {pair: k for k, pair in enumerate(PAIRS)}
CELLS = list(product(range(5), repeat=2))


def cycle(x, y):
    return (y-x) % 5 in (1, 4)


def direction(mask, x, y, index=INDEX):
    a, b = sorted((x, y))
    return ((mask >> index[a, b]) & 1) ^ (x > y)


def grid_color(u, v, a, b):
    i, x = CELLS[a]
    j, y = CELLS[b]
    if i == j:
        return cycle(x, y)
    if x == y:
        return cycle(i, j)
    return direction(u, i, j) == direction(v, x, y)


def witness():
    for k, expected in [(4, (155, 75)), (5, (0, 0))]:
        counts = [0, 0]
        for cells in combinations(range(25), k):
            colors = {grid_color(6, 298, a, b) for a, b in combinations(cells, 2)}
            if len(colors) == 1:
                counts[colors.pop()] += 1
        assert tuple(counts) == expected
        print('Witness, size', k, 'blue/red counts', counts)


def census():
    # Use dihedral symmetry on the column tournament only. All 1024 label
    # tournaments are checked simultaneously via a bit set of their masks.
    orders = [{x: perm.index(x) for x in range(5)} for perm in permutations(range(5))]
    lifts = {sum((cycle(i, j) ^ (order[i] > order[j])) << INDEX[i, j] for i, j in PAIRS)
             for order in orders}
    transforms = [tuple((a*x+b) % 5 for x in range(5)) for a in [1, -1] for b in range(5)]
    orbits = Counter()
    for u in range(1024):
        canonical = min(sum(direction(u, perm[i], perm[j]) << INDEX[i, j] for i, j in PAIRS)
                        for perm in transforms)
        assert (u in lifts) == (canonical in lifts)
        orbits[canonical] += 1
    assert len(orbits) == 104 and len(lifts) == 120
    # Each generic constraint is V[label-pair] = U[column-pair] XOR sign.
    events = [set(), set()]
    for cells in combinations(CELLS, 5):
        terms, ties = set(), set()
        for (i, x), (j, y) in combinations(cells, 2):
            if i == j:
                ties.add(cycle(x, y))
            elif x == y:
                ties.add(cycle(i, j))
            else:
                terms.add((INDEX[i, j], INDEX[min(x, y), max(x, y)], int(x > y)))
        for color in (0, 1):
            if ties <= {color}:
                events[color].add(tuple(sorted((i, j, sign ^ (1-color)) for i, j, sign in terms)))
    masks = [[sum(1 << v for v in range(1024) if ((v >> j) & 1) == bit)
              for bit in [0, 1]] for j in range(10)]
    all_v = (1 << 1024) - 1
    frequencies = Counter()
    passing_lifts = Counter()
    for u, weight in orbits.items():
        bad = [0, 0]
        bits = [(u >> i) & 1 for i in range(10)]
        for color in [0, 1]:
            for terms in events[color]:
                valid = all_v
                for i, j, sign in terms:
                    valid &= masks[j][bits[i] ^ sign]
                    if not valid:
                        break
                bad[color] |= valid
        for v in range(1024):
            nbad = ((bad[0] >> v) & 1) + ((bad[1] >> v) & 1)
            frequencies[nbad] += weight
            if not nbad:
                passing_lifts[int(u in lifts) + int(v in lifts)] += weight
    assert frequencies == {0: 160, 1: 80080, 2: 968336} and passing_lifts == {0: 160}
    print('Full labeled census by number of colors containing a five:', dict(frequencies))
    print('Passing pairs by number of order-lift axes:', dict(passing_lifts))


def paley_obstruction():
    squares = {i*i % 17 for i in range(1, 17)}
    rim = [1, 2, 4, 8, 9]
    assert all(x in squares for x in rim)
    assert all((y-x) % 17 in squares for x, y in zip(rim, rim[1:] + rim[:1]))
    stairs = [(1, 2), (2, 1), (2, 2), (3, 0), (3, 1), (4, 0)]
    for (i, x), (j, y) in combinations(stairs, 2):
        assert i == j or (cycle(i, j) if x == y else direction(6, i, j) == (x < y))
    # Independently test every tournament on the six wheel vertices.
    vertices = [0] + rim
    index = {pair: i for i, pair in enumerate(combinations(sorted(vertices), 2))}
    triangles = [(0, x, y) for x, y in zip(rim, rim[1:] + rim[:1])]
    for mask in range(1 << len(index)):
        assert any(len({direction(mask, a, b, index), direction(mask, b, c, index),
                        direction(mask, c, a, index)}) > 1 for a, b, c in triangles)
    print('Paley wheel, all 32768 local tournaments force a transitive red triangle.')


def moment_check():
    # Compare the signed affine-cycle calculation with direct enumeration of
    # every pair of tournaments on four vertices and every size-three matching.
    n, k = 4, 3
    pairs = list(combinations(range(n), 2))
    index = {pair: i for i, pair in enumerate(pairs)}
    matches = [dict(zip(dom, image)) for dom in combinations(range(n), k)
               for image in permutations(range(n), k)]
    def equations(f):
        return [(index[a, b], index[min(f[a], f[b]), max(f[a], f[b])], int(f[a] > f[b]))
                for a, b in combinations(sorted(f), 2)]
    constraints = [equations(f) for f in matches]
    sums = [0, 0]
    for u, v in product(range(64), repeat=2):
        x = sum(all((((u >> a) ^ (v >> b)) & 1) == sign for a, b, sign in row)
                for row in constraints)
        sums[0] += x
        sums[1] += x*x
    direct = tuple(Fraction(value, 4096) for value in sums)

    signed = 0
    for f in matches:
        for g in matches:
            inverse = {v: u for u, v in g.items()}
            step = {u: inverse[v] for u, v in f.items() if v in inverse}
            cyclic = set()
            for u in step:
                path, w = [], u
                while w in step and w not in path:
                    path.append(w)
                    w = step[w]
                if w in path:
                    cyclic.update(path[path.index(w):])
            variables = set(combinations(sorted(cyclic), 2))
            orbits, consistent = 0, True
            while variables:
                root = min(variables)
                a, b = root
                while (min(a, b), max(a, b)) in variables:
                    variables.remove((min(a, b), max(a, b)))
                    a, b = step[a], step[b]
                assert tuple(sorted((a, b))) == root
                consistent &= (a, b) == root
                orbits += 1
            if consistent:
                signed += 2**orbits
    predicted = (Fraction(len(matches), 2**comb(k, 2)), Fraction(signed, 2**(2*comb(k, 2))))
    assert direct == predicted
    print('4 by 4, k=3. Exact E[X], E[X squared]:', *direct)


def clique_profile(n, red, cap):
    ratios = []
    for t in range(2, cap+1):
        root = [[0]*n for _ in range(2)]
        for group in combinations(range(n), t):
            colors = {red(a, b) for a, b in combinations(group, 2)}
            if len(colors) == 1:
                counts = root[colors.pop()]
                for v in group:
                    counts[v] += factorial(t-1)
        ratios.append(Fraction(max(map(max, root))*2**comb(t, 2), n**(t-1)))
    return ratios


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    witness()
    census()
    paley_obstruction()
    moment_check()
    squares = {i*i % 17 for i in range(1, 17)}
    ratios = [clique_profile(5, cycle, 2),
              clique_profile(17, lambda x, y: (x-y) % 17 in squares, 3)]
    assert ratios == [[Fraction(4, 5)], [Fraction(16, 17), Fraction(192, 289)]]
    print('Rooted clique count ratios for C5 and Paley(17):', ratios)

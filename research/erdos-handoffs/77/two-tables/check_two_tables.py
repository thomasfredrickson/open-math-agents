"""Reproduce the finite two-table examples and audit the forest probability bound.

Run with Python 3.10 or later. Uses only the standard library.
"""
from collections import Counter
from itertools import combinations, product

ROWS, LABELS = 11, 17
ROW_ARROWS = {2, 6, 7, 8, 10}
LABEL_ARROWS = {2, 3, 5, 9, 10, 11, 13, 16}
INNER_RED = {3, 4, 7, 8, 9, 10, 13, 14}
TIE_RED = {1, 4, 7, 10}


def edge(left, right, changed_entry=None):
    """Use the label of the earlier column as the first table argument."""
    (i, x), (j, y) = sorted((left, right))
    if i == j:
        return (y - x) % LABELS in INNER_RED
    if x == y:
        return (j - i) % ROWS in TIE_RED
    selector = (j - i) % ROWS in ROW_ARROWS
    value = (y - x) % LABELS in LABEL_ARROWS
    if selector and (x, y) == changed_entry:
        value = not value
    return selector == value


def largest_clique(graph):
    """Exact branch and bound. Independent color classes bound each prefix."""
    best = []

    def visit(clique, candidates):
        nonlocal best
        if len(clique) > len(best):
            best = clique
        order, bounds = [], []
        remaining = candidates
        color = 0
        while remaining:
            color += 1
            available = remaining
            while available:
                bit = available & -available
                v = bit.bit_length() - 1
                order.append(v)
                bounds.append(color)
                remaining ^= bit
                available &= remaining & ~graph[v]
        for v, bound in zip(reversed(order), reversed(bounds)):
            if len(clique) + bound <= len(best):
                return
            visit(clique + [v], candidates & graph[v])
            candidates ^= 1 << v

    visit([], (1 << len(graph)) - 1)
    return best


def verify_grid(vertices, changed_entry=None):
    graphs = [[0] * len(vertices) for _ in range(2)]
    for i, j in combinations(range(len(vertices)), 2):
        color = edge(vertices[i], vertices[j], changed_entry)
        graphs[color][i] |= 1 << j
        graphs[color][j] |= 1 << i
    result = []
    for color, graph in enumerate(graphs):
        clique = [vertices[i] for i in largest_clique(graph)]
        assert all(edge(u, v, changed_entry) == color for u, v in combinations(clique, 2))
        result.append(len(clique))
        print(('blue', 'red')[color], len(clique), sorted(clique), flush=True)
    return tuple(result)


def independent_equations(rows, labels):
    """Return all affine monochromatic-edge equations, one bit per random edge."""
    coordinates = list(product(range(rows), range(labels)))
    pair_ids = {}
    for name, size in [('H', labels), ('W', rows), ('U', rows), ('V', labels)]:
        for pair in combinations(range(size), 2):
            pair_ids[(name,) + pair] = 1 << (len(pair_ids) + 1)
    equations = {}
    for u, v in combinations(range(len(coordinates)), 2):
        (i, x), (j, y) = coordinates[u], coordinates[v]
        if i == j:
            mask = pair_ids['H', x, y]
        elif x == y:
            mask = pair_ids['W', i, j]
        else:
            a, b = sorted((x, y))
            # Red is U == V, accounting for reversed label order.
            mask = pair_ids['U', i, j] ^ pair_ids['V', a, b] ^ int(x < y)
        equations[u, v] = mask
    return coordinates, equations


def constraint_rank(edge_equations, target):
    """Gaussian elimination over GF(2). Bit zero stores the constant."""
    basis = {}
    for row in edge_equations:
        row ^= target
        while row > 1:
            pivot = row.bit_length()
            if pivot not in basis:
                basis[pivot] = row
                break
            row ^= basis[pivot]
        if row == 1:
            return None
    return len(basis)


def small_support_audit(rows=4, labels=4):
    cells, equations = independent_equations(rows, labels)
    counts = Counter()
    for size in range(1, len(cells) + 1):
        for support in combinations(range(len(cells)), size):
            selected = [cells[u] for u in support]
            r, s = len({i for i, _ in selected}), len({x for _, x in selected})
            # Connected components of the bipartite incidence graph by edge merging.
            components = []
            for i, x in selected:
                part = {i, rows + x}
                other = []
                for component in components:
                    if part & component:
                        part |= component
                    else:
                        other.append(component)
                components = other + [part]
            d = len(components)
            forest = size == r + s - d
            bound = (r*(r-1) + s*(s-1) - d*(d-1)) // 2
            system = [equations[u, v] for u, v in combinations(support, 2)]
            for target in (0, 1):
                rank = constraint_rank(system, target)
                if rank is None:
                    counts['inconsistent forest' if forest else 'inconsistent cyclic'] += 1
                else:
                    assert forest and rank >= bound, (support, rank, bound)
                    counts['consistent forest'] += 1
    assert sum(counts.values()) == 2 * ((1 << len(cells)) - 1)
    print(f'{rows} x {labels} support/color cases:', dict(counts))


def verify_with_distance_masks(changed_entry=None):
    """Independently rebuild the graph, then recursively enumerate increasing cliques."""
    def bit(mask, distance, period, directed):
        index = min(distance, period - distance) - 1
        return ((mask >> index) & 1) ^ int(directed and 2 * distance > period)

    total = ROWS * LABELS
    red = [0] * total
    for u, v in combinations(range(total), 2):
        i, x = divmod(u, LABELS)
        j, y = divmod(v, LABELS)
        a, b = j - i, (y - x) % LABELS
        if a == 0:
            color = bit(204, b, LABELS, False)
        elif b == 0:
            color = bit(9, a, ROWS, False)
        else:
            t = bit(2, a, ROWS, True)
            color = int(t == bit(22, b, LABELS, True))
            if t and (x, y) == changed_entry:
                color ^= 1
        assert color == edge((i, x), (j, y), changed_entry)
        if color:
            red[u] |= 1 << v
            red[v] |= 1 << u
    full = (1 << total) - 1
    blue = [full ^ a ^ (1 << v) for v, a in enumerate(red)]

    def count(graph, candidates, needed):
        if needed == 1:
            return candidates.bit_count()
        total_cliques = 0
        while candidates.bit_count() >= needed:
            bit = candidates & -candidates
            candidates ^= bit
            neighbors = graph[bit.bit_length() - 1]
            total_cliques += count(graph, candidates & neighbors, needed - 1)
        return total_cliques

    result = []
    for graph in (blue, red):
        eights = count(graph, full, 8)
        nines = count(graph, full, 9)
        assert eights > 0 and nines == 0
        result.append(eights)
    print('Exact eight-clique counts (blue, red):', tuple(result))
    return tuple(result)


def reversed_tournament_pairs(changed_entry=None):
    # Ordered column pairs (0,1) and (0,2) choose different tables.
    assert (1 in ROW_ARROWS) != (2 in ROW_ARROWS)
    pairs = 0
    for x, y in combinations(range(LABELS), 2):
        f, g = (edge((0, x), (i, y), changed_entry) for i in (1, 2))
        b, h = (edge((0, y), (i, x), changed_entry) for i in (1, 2))
        pairs += (f != b and g != h and f != g and b != h)
    return pairs


def previous_witnesses():
    """Read the two cyclic distance lists in the original CRT coordinates."""
    distances = [
        (7, {1,3,6,7,8,10,11,13,14,15,17,20,22,24,27,28,29,31,36,39,41,43,45,46,48,50,55,56,57}),
        (8, {1,2,3,5,8,9,10,12,13,14,16,23,25,26,27,29,32,33,34,38,42,43,44,45,46,50,51,54,55,57,59,61,64,66,67}),
    ]
    for m, distances_red in distances:
        n = 17*m
        red = [sum(1 << ((v + sign*d) % n) for d in distances_red for sign in (1, -1))
               for v in range(n)]
        blue = [((1 << n) - 1) ^ neighbors ^ (1 << v) for v, neighbors in enumerate(red)]
        caps = tuple(len(largest_clique(g)) for g in (blue, red))
        vertices = {(v % m, (v * pow(m, -1, 17)) % 17): v for v in range(n)}
        tables = set()
        for i, j in combinations(range(m), 2):
            tables.add(tuple((red[vertices[i, x]] >> vertices[j, y]) & 1
                             for x in range(17) for y in range(17) if x != y))
        assert caps == (6, 6) and len(tables) == (3 if m == 7 else 7)
        print(n, 'vertices, blue/red maxima', caps, 'ordered off-diagonal tables', len(tables))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O to enable verification.')
    print('One column')
    assert verify_grid([(0, x) for x in range(LABELS)]) == (4, 4)
    grid = list(product(range(ROWS), range(LABELS)))
    print('Two tournament tables')
    assert verify_grid(grid) == (8, 8)
    print('One altered table entry')
    assert verify_grid(grid, (0, 12)) == (8, 8)
    verify_with_distance_masks()
    verify_with_distance_masks((0, 12))
    print("Both 187-vertex cases passed the second clique search.")
    assert reversed_tournament_pairs() == 136
    assert reversed_tournament_pairs((0, 12)) == 135
    print("Reversed tournament pairs: 136 and 135 out of 136.")
    previous_witnesses()
    small_support_audit()

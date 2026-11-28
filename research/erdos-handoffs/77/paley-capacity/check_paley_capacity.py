"""Replay the C5 by Paley(17) capacity certificate. Requires Python 3.8+ and C++17."""
import argparse
import json
import os
from itertools import combinations
from pathlib import Path
import shlex
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PAIRS = list(combinations(range(5), 2))
INDEX = {pair: j for j, pair in enumerate(PAIRS)}
SQUARES = {x*x % 17 for x in range(1, 17)}
ALL_SQUARE_MAPS = [[(a*x+b) % 17 for x in range(17)]
                   for a in sorted(SQUARES) for b in range(17)]


def direction(mask, i, j):
    return ((mask >> INDEX[min(i, j), max(i, j)]) & 1) ^ (i > j)


def orbit(mask, allow_color_swap):
    images = set()
    for a in (range(1, 5) if allow_color_swap else (1, 4)):
        for b in range(5):
            p = [(a*i+b) % 5 for i in range(5)]
            moved = sum(direction(mask, p[i], p[j]) << k for k, (i, j) in enumerate(PAIRS))
            images.update((moved, 1023 ^ moved))
    return images


def subset_mask(points):
    return sum(1 << x for x in points)


def label_images(labels):
    return {subset_mask(p[x] for x in labels) for p in ALL_SQUARE_MAPS}


def count_cliques(labels, u, stars, sizes):
    """Rebuild the entire grid with a symmetric adjacency matrix, then count."""
    assert len(stars) == len(labels) and all(0 <= w < 1 << j for j, w in enumerate(stars))
    cells = [(i, x) for i in range(5) for x in range(len(labels))]
    graphs = [[0] * len(cells) for _ in range(2)]
    for a, b in combinations(range(len(cells)), 2):
        (i, x), (j, y) = cells[a], cells[b]
        if i == j:
            c = (labels[y]-labels[x]) % 17 in SQUARES
        elif x == y:
            c = (j-i) % 5 in (1, 4)
        else:
            label_arrow = ((stars[max(x, y)] >> min(x, y)) & 1) ^ (x > y)
            c = direction(u, i, j) == label_arrow
        graphs[c][a] |= 1 << b
        graphs[c][b] |= 1 << a

    def extend(graph, pool, k):
        if k == 1:
            return bin(pool).count('1')
        total = 0
        while pool:
            bit = pool & -pool
            pool -= bit
            total += extend(graph, pool & graph[bit.bit_length()-1], k-1)
        return total

    return {k: tuple(extend(graphs[c], (1 << len(cells))-1, k) for c in (1, 0))
            for k in sizes}


def replay(records, executable):
    inputs = [' '.join(map(str, [u, len(labels), *labels])) for u, labels, counts in records]
    result = subprocess.run([str(executable)], input='\n'.join(inputs)+'\n',
                            text=True, capture_output=True, check=True)
    lines = result.stdout.splitlines()
    assert len(lines) == len(records)
    for (u, labels, expected), line in zip(records, lines):
        assert expected == list(map(int, line.split())), (u, labels, expected, line)
    print('Replayed', len(records), 'exhaustive zero counts.')


def verify_coverage(data):
    records = data['zero_profiles']
    palette = data['palette']
    assert len(palette) == 11 and set(palette) == set(range(11))
    zero = {}
    for u, labels, counts in records:
        assert 0 <= u < 1024 and len(labels) == len(set(labels)) <= 12
        assert set(labels) <= set(range(17)) and len(counts) == 1+len(labels)
        assert counts[0] == 1 and counts[-1] == 0 and min(counts[:-1]) > 0
        zero.setdefault(u, set()).update(label_images(labels))

    # Square affine maps preserve the Paley colors. Partition every twelve-set.
    seen, palettes = set(), []
    for labels in combinations(range(17), 12):
        m = subset_mask(labels)
        if m not in seen:
            seen.update(label_images(labels))
            palettes.append(m)
    assert len(seen) == 6188
    normalized = {min(orbit(u, True)) for u in range(1024)}
    assert len(normalized) == 34
    for u in normalized:
        for subset in palettes:
            assert any(subset & core == core for core in zero[u]), (u, subset)
    print('Covered all 1,024 column tournaments and 6,188 twelve-label subsets.')

    # The fixed eleven-set need not admit a color swap. Use only C5 isometries here.
    def excluded(u):
        return any(core & subset_mask(palette) == core
                   for core in zero.get(min(orbit(u, False)), ()))
    allowed = {u for u in range(1024) if not excluded(u)}
    witness = data['witness']
    assert allowed == orbit(witness['column_mask'], False) == {298, 725}
    counts = count_cliques(palette, witness['column_mask'], witness['incoming'], (5, 6))
    assert counts[6] == (0, 0) and min(counts[5]) > 0
    print('Eleven-label witness, red and blue clique counts:', counts)
    full = data['full_grid_witness']
    census = count_cliques(list(range(17)), full['column_mask'], full['incoming'], (6, 7, 8))
    assert census == {6: (6665, 2590), 7: (0, 5), 8: (0, 0)}
    print('Full-grid witness, red and blue clique counts:', census)
    # Removing the first label shifts every remaining incoming word one bit right.
    restricted = [word >> 1 for word in full['incoming'][1:]]
    assert count_cliques(list(range(1, 17)), full['column_mask'], restricted, (6, 7)) == {
        6: (4745, 1410), 7: (0, 0)}
    # i -> 2i on C5 changes the colors. These are the corresponding masks on the complement.
    dual = set()
    for u in allowed:
        dual.add(sum(direction(u, 2*i % 5, 2*j % 5) << k for k, (i, j) in enumerate(PAIRS)))
    assert dual == {76, 947} and allowed.isdisjoint(dual)
    print('Eleven-label pattern admits masks 298 and 725. Its complement admits 76 and 947.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--executable', type=Path, help='use an already compiled verifier')
    args = parser.parse_args()
    data = json.loads((HERE/'paley-direction-profiles.json').read_text())
    with tempfile.TemporaryDirectory() as temp:
        binary = args.executable
        if binary is None:
            binary = Path(temp)/'verify'
            cmd = [*shlex.split(os.environ.get('CXX', 'c++')), '-O3', '-std=c++17',
                   str(HERE/'verify_paley_directions.cpp'), '-o', str(binary)]
            subprocess.run(cmd, check=True)
        replay(data['zero_profiles'], binary.resolve())
    verify_coverage(data)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    main()

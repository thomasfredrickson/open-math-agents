"""Verify 840 fixed column tournaments cannot extend C5 by Paley(17) at cap 5.

Run next to paley-extension-certificates.json.gz. Uses only Python's standard library.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import gzip
import json

PAIRS = list(combinations(range(5), 2))
COLUMN_INDEX = {p: j for j, p in enumerate(PAIRS)}
SQUARES = {i*i % 17 for i in range(1, 17)}
TRIANGLE_CASES = {0, 1, 2, 3, 4, 5, 6, 8, 10, 12}


def arrow(mask, a, b, index):
    return ((mask >> index[min(a, b), max(a, b)]) & 1) ^ (a > b)


def column_orbit(mask):
    # A nonsquare multiplier complements C5 and can be coupled to a nonsquare
    # multiplier on Paley(17), a global color swap, and a label-tournament reversal.
    transforms = []
    for a in range(1, 5):
        for b in range(5):
            p = [(a*i+b) % 5 for i in range(5)]
            moved = sum(arrow(mask, p[i], p[j], COLUMN_INDEX) << k
                        for k, (i, j) in enumerate(PAIRS))
            transforms.extend((moved, 1023 ^ moved))
    return min(transforms)


def color(u, v, h, width, a, b, index):
    i, x = divmod(a, width)
    j, y = divmod(b, width)
    if i == j:
        return (h >> index[min(x, y), max(x, y)]) & 1
    if x == y:
        return (j-i) % 5 in (1, 4)
    return arrow(u, i, j, COLUMN_INDEX) == arrow(v, x, y, index)


def validate_templates(case):
    templates = {}
    pairs = list(combinations(range(4), 2))
    index = {p: j for j, p in enumerate(pairs)}
    for h, v, *cells in case['templates']:
        assert 0 <= h < 64 and 0 <= v < 64
        assert len(cells) == len(set(cells)) == 6 and all(0 <= s < 20 for s in cells)
        assert len({color(case['mask'], v, h, 4, a, b, index)
                    for a, b in combinations(cells, 2)}) == 1
        templates.setdefault(h, []).append(v)
    return templates


def initial_clauses(labels, templates):
    assert len(set(labels)) == len(labels) and all(0 <= x < 17 for x in labels)
    assert labels == sorted(labels)
    indices = {p: j+1 for j, p in enumerate(combinations(labels, 2))}
    clauses = []
    for subset in combinations(labels, 4):
        pairs = list(combinations(subset, 2))
        h = sum(((y-x) % 17 in SQUARES) << j for j, (x, y) in enumerate(pairs))
        for v in sorted(templates.get(h, [])):
            clauses.append([indices[p] * (-1 if (v >> j) & 1 else 1)
                            for j, p in enumerate(pairs)])
    return clauses, len(indices)


def check_proof(clauses, variables, text):
    """Reverse unit propagation for every retained LRAT addition."""
    db = dict(enumerate(clauses, 1))
    last = len(clauses)
    for record in text.splitlines():
        words = record.split()
        if not words:
            continue
        if words[1] == 'd':
            assert words[-1] == '0'
            for key in words[2:-1]:
                db.pop(int(key), None)
            continue
        ids = list(map(int, words))
        stop = ids.index(0, 1)
        key, clause, hints = ids[0], ids[1:stop], ids[stop+1:-1]
        assert key > last and ids[-1] == 0 and all(1 <= abs(v) <= variables for v in clause)
        last = key
        forced = {-lit for lit in clause}
        assert not any(-lit in forced for lit in forced)
        for h in hints:
            assert h > 0 and h in db
            reason = db[h]
            assert not any(lit in forced for lit in reason)
            unset = [lit for lit in reason if -lit not in forced]
            if not unset:
                break
            assert len(unset) == 1
            forced.add(unset[0])
        else:
            raise ValueError('Missing contradiction in a proof addition')
        db[key] = clause
        if not clause:
            return
    raise ValueError('No empty clause')


def main():
    orbits = Counter(map(column_orbit, range(1024)))
    assert len(orbits) == 34
    rim = [1, 2, 4, 8, 9]
    assert all(x in SQUARES for x in rim)
    assert all((y-x) % 17 in SQUARES for x, y in zip(rim, rim[1:]+rim[:1]))
    idx3 = {p: j for j, p in enumerate(combinations(range(3), 2))}
    for u in TRIANGLE_CASES:
        assert any(len({color(u, 7, 7, 3, a, b, idx3) for a, b in combinations(s, 2)}) == 1
                   for s in combinations(range(15), 6))
    excluded = set(TRIANGLE_CASES)
    path = Path(__file__).with_name('paley-extension-certificates.json.gz')
    with gzip.open(path, 'rt') as handle:
        cases = json.load(handle)
    for case in cases:
        u = case['mask']
        assert u in orbits and u not in excluded
        clauses, variables = initial_clauses(case['labels'], validate_templates(case))
        check_proof(clauses, variables, case['proof'])
        excluded.add(u)
        print('Verified column mask', u, 'on', len(case['labels']), 'Paley labels.')
    assert len(excluded) == 26 and sum(orbits[u] for u in excluded) == 840
    assert set(orbits) - excluded == {40, 41, 42, 44, 76, 105, 152, 153}
    print('Excluded 26 of 34 symmetry classes, covering 840 of 1024 column tournaments.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    main()

"""Reconstruct the three largest witnesses with Python 3.10+ and no solver."""
from collections import defaultdict
from itertools import combinations
import json
from pathlib import Path

from verify_residues import frozen, primes_through, require

WINDOWS = {2741: (-319,8465), 3571: (1,10357), 8597: (1,21713)}


def reconstruct(case):
    x = case['cutoff']
    lo, hi = WINDOWS[x]
    survivors, reserve = frozen(case,lo,hi)
    edges = []
    by_prime = defaultdict(int)
    by_point = defaultdict(int)
    for p in reserve:
        cells = defaultdict(list)
        for n in survivors:
            cells[n % p].append(n)
        for cell in cells.values():
            for a,b in combinations(cell,2):
                bit = 1 << len(edges)
                edges.append((p,a,b))
                by_prime[p] |= bit
                by_point[a] |= bit
                by_point[b] |= bit
    conflicts = [by_prime[p] | by_point[a] | by_point[b] for p,a,b in edges]
    live = (1 << len(edges)) - 1
    options = list(range(len(edges)))
    selected = {}
    used = set()
    while len(selected) < len(survivors)-len(reserve):
        require(bool(options),'pair construction stopped early')
        i = min(options, key=lambda j: (live & conflicts[j]).bit_count())
        p,a,b = edges[i]
        selected[p] = a % p
        used.update((a,b))
        live &= ~conflicts[i]
        options = [j for j in options if (live >> j) & 1]
    pairs = len(selected)
    left, right = case['new']['endpoints']
    final_survivors, _ = frozen(case,left+1,right-1)
    require(survivors==final_survivors,'additional survivor in extended interval')
    spare = [p for p in reserve if p not in selected]
    leftovers = sorted(set(survivors)-used)
    require(len(leftovers)<=len(spare),'insufficient singletons')
    for p,n in zip(spare,leftovers):
        selected[p] = n % p
    base = case['brunel']['residues']
    result = [selected.get(p,a) for p,a in zip(primes_through(x),base)]
    require(result==case['new']['residues'],'residue assignment differs')
    print(f"Cutoff {x}, discovery window [{lo},{hi}]: {pairs} disjoint pairs, "
          f"{len(leftovers)} remaining survivors, identical final residues.")


if __name__=='__main__':
    for case in json.loads(Path(__file__).with_name('witnesses.json').read_text())['cases']:
        if case['cutoff'] in WINDOWS:
            reconstruct(case)

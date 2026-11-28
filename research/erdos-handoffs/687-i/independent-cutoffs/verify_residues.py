"""Replay the coordinate, overlap and graph certificates with standard Python 3.8+."""
import argparse
from collections import defaultdict
from fractions import Fraction
import hashlib
from itertools import combinations
import json
from math import isqrt
from pathlib import Path
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent


def require(condition, message):
    if not condition:
        raise ValueError(message)


def primes_through(x):
    return [p for p in range(2, x + 1) if all(p % d for d in range(2, isqrt(p) + 1))]


def check_run(primes, residues, left, right):
    require(len(primes) == len(residues) and right > left, 'invalid interval or prime list')
    hit = bytearray(right - left + 1)
    for p, a in zip(primes, residues):
        require(0 <= a < p, 'noncanonical residue')
        first = (a - left) % p
        hit[first::p] = bytes([1]) * len(hit[first::p])
    require(hit[0] == hit[-1] == 0 and all(hit[1:-1]), 'interior or endpoint failed')
    b = 0
    modulus = 1
    for p, a in zip(primes, residues):
        b += modulus * (((-a - b) * pow(modulus, -1, p)) % p)
        modulus *= p
    return str((b + left) % modulus)


def frozen(case, lo, hi):
    x = case['cutoff']
    ps = primes_through(x)
    low = [(p, a) for p, a in zip(ps, case['brunel']['residues']) if 2*p <= x]
    survivors = [n for n in range(lo, hi+1) if all(n % p != a for p, a in low)]
    return survivors, [p for p in ps if 2*p > x]


def classes(targets, p):
    groups = defaultdict(list)
    for i, n in enumerate(targets):
        groups[n % p].append(i)
    return list(groups.values())


def price_check(case, output):
    lo, hi = output['endpoints']
    targets, primes = frozen(case, lo+1, hi-1)
    proof = output['largest_only_price']
    den, weights = proof['denominator'], proof['weights']
    require(den > 0 and len(weights) == len(targets) and all(0 <= w <= den for w in weights),
            'invalid prices')
    total = den * len(targets) - sum(weights)
    accessible = set()
    for p in primes:
        cells = classes(targets, p)
        top = max(map(len, cells))
        largest = [cell for cell in cells if len(cell) == top]
        accessible.update(i for cell in largest for i in cell)
        total += max(sum(weights[i] for i in cell) for cell in largest)
    require(len(accessible) == len(targets), 'individual reachability failed')
    upper = total // den
    require(upper == proof['upper'] < len(targets), 'the stated upper bound failed')
    print(f"  Largest classes cover at most {upper} of {len(targets)} survivors.")


def no_extension(case):
    h = case['brunel']['length']
    for lo, proof in enumerate(case['adjacent_obstructions']):
        targets, primes = frozen(case, lo, lo+h)
        den, weights = proof
        require(den > 0 and len(weights) == len(targets) and min(weights) >= 0, 'bad dual')
        total = sum(weights)
        for p in primes:
            needed = 0
            for cell in classes(targets, p):
                for size in range(2, len(cell)+1):
                    for group in combinations(cell, size):
                        needed = max(needed, den*(size-1)-sum(weights[i] for i in group))
            total += needed
        require(total < den*(len(targets)-len(primes)), 'packing bound is insufficient')
        print(f"  [{lo},{lo+h}] needs {len(targets)-len(primes)} savings; "
              f"the packing upper bound is {total//den}.")


def pair_bound(case, spec):
    lo, hi = spec['test']
    targets, primes = frozen(case, lo, hi)
    edges = [(p,i,j) for p in primes for cell in classes(targets,p) for i,j in combinations(cell,2)]
    # Construct each closed neighborhood directly; cells may have more than two points.
    sizes = [sum(p == q or i in (a,b) or j in (a,b) for q,a,b in edges) for p,i,j in edges]
    expected = sum((Fraction(1,d) for d in sizes), Fraction(0))
    lower = -(-expected.numerator // expected.denominator)
    require((len(targets),len(primes),len(edges),lower) ==
            (spec['survivors'],spec['reserves'],spec['pairs'],spec['bound']), 'graph certificate failed')
    require(len(primes)+lower >= len(targets), 'pair guarantee is insufficient')
    print(f"Cutoff {case['cutoff']}, length {hi-lo+1}: {len(edges)} pairs give "
          f"{lower} compatible pairs by Caro–Wei; {len(targets)-len(primes)} suffice.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--weeks-zip', type=Path)
    parser.add_argument('--brunel-json', type=Path)
    args = parser.parse_args()
    data = json.loads((ROOT/'witnesses.json').read_text())
    def pinned(path,key):
        require(hashlib.sha256(path.read_bytes()).hexdigest() == data[key], 'source digest mismatch')
    source = None
    if args.brunel_json:
        pinned(args.brunel_json,'brunel_json_sha256')
        source = json.loads(args.brunel_json.read_text())
    archive = {}
    if args.weeks_zip:
        pinned(args.weeks_zip,'weeks_zip_sha256')
        with ZipFile(args.weeks_zip) as z:
            for name in ('jacobsthal_Oct292026/anc/certificates.json',
                         'jacobsthal_Oct292026/anc/catalog/h65_extensions.json'):
                archive[name] = json.loads(z.read(name))
    endpoints = []
    cases = data['cases']
    require([c['index'] for c in cases] == [72,76,90,170,400,500,1070], 'missing case')
    for case in cases:
        x, k = case['cutoff'], case['index']
        ps = primes_through(x)
        require(len(ps) == k and ps[-1] == x, 'wrong prime cutoff')
        base = case['brunel']; h = base['length']; low = base['residues']
        if source:
            row = source[str(k)]
            require((row['x'],row['Y'],row['source_index'],row['residues']) ==
                    (x,h,base['seed_index'],low), 'Brunel source mismatch')
        endpoints.append(['Brunel',x,check_run(ps,low,0,h+1),h+1])
        if archive:
            expected = {(name,i) for name,rows in archive.items() for i,r in enumerate(rows) if r['index']==k}
            require(expected == {(r['archive_member'],r['offset_in_file']) for r in case['weeks']},
                    'missing Weeks row')
        for original in case['weeks']:
            rs = original['residues']
            if archive:
                row = archive[original['archive_member']][original['offset_in_file']]
                require(rs == [1]+[(2+2*a)%p for p,a in zip(ps[1:],row['odd_residues'])]
                        and row['gap']==original['reported_gap'], 'Weeks source mismatch')
            l,r = original['endpoints']
            require(l<=0 and r>=original['reported_gap'], 'invalid enclosing interval')
            endpoints.append(['Weeks',x,check_run(ps,rs,l,r),r-l])
        if 'new' in case:
            entry=case['new']; l,r=entry['endpoints']; rs=entry['residues']
            require(l<=0 and r>=h+1 and r-l-1==entry['length']>h, 'invalid extension length')
            require(all(a==c for p,a,c in zip(ps,low,rs) if 2*p<=x), 'first stage changed')
            b = check_run(ps,rs,l,r)
            require(b==entry['crt_left'], 'wrong canonical endpoint')
            endpoints.append(['Fredrickson/Codex',x,b,r-l])
            print(f"Cutoff {x}: covered length {h} -> {r-l-1}; gap {r-l}.")
            if 'largest_only_price' in entry:
                price_check(case,entry)
        else:
            print(f"Cutoff {x}: checking both frozen extensions of length {h}.")
            no_extension(case)
    require(endpoints==json.loads((ROOT/'endpoints.json').read_text()), 'CRT manifest mismatch')
    for item in data['pair_bounds']:
        pair_bound(next(c for c in cases if c['index']==item['index']),item)


if __name__=='__main__':
    main()

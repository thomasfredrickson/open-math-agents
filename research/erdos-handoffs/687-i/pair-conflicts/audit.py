"""Integer conflict counts on the six published intervals. Uses standard Python 3.10+."""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
import json
from math import isqrt
from pathlib import Path

PINNED = '1dc0bc0d60761982b62b6524c77ada972705896badb05ff93cf10436829b1620'

def ceil(q):
    return -(-q.numerator // q.denominator)

def counts(edges,n,r):
    colors = Counter(p for p,a,b in edges)
    points = Counter(n for p,a,b in edges for n in (a,b))
    pin = Counter((p,n) for p,a,b in edges for n in (a,b))
    pair = Counter((a,b) for p,a,b in edges)
    hist = Counter(colors[p]+points[a]+points[b]-pin[p,a]-pin[p,b]-pair[a,b]+1 for p,a,b in edges)
    m = len(edges)
    d = sum(size*count for size,count in hist.items())
    h = sum((Fraction(count,size) for size,count in hist.items()),Fraction())
    correction=sum(v*v for v in pin.values())+sum(v*v for v in pair.values())-m
    check=sum(v*v for v in colors.values())+sum(v*v for v in points.values())-correction
    if check!=d:
        raise ValueError('Collision identity failed')
    balanced=Fraction(m*m,r)+Fraction(4*m*m,n)-correction
    upper=ceil(Fraction(m*m,balanced)) if balanced>0 else None
    return m,d,ceil(Fraction(m*m,d)) if d else 0,ceil(h),upper

def bit_counts(edges):
    colors, points = defaultdict(int), defaultdict(int)
    for i,(p,a,b) in enumerate(edges):
        mask = 1 << i
        colors[p] |= mask
        points[a] |= mask
        points[b] |= mask
    sizes = [(colors[p] | points[a] | points[b]).bit_count() for p,a,b in edges]
    return sum(sizes),ceil(sum((Fraction(c,s) for s,c in Counter(sizes).items()),Fraction()))

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('witnesses',type=Path,help='witnesses.json from the pinned preceding handoff')
    args = parser.parse_args()
    raw = args.witnesses.read_bytes()
    if sha256(raw).hexdigest() != PINNED:
        raise ValueError('Preceding witness file has a different SHA-256 digest')
    data = json.loads(raw)
    for case in data['cases']:
        if 'new' not in case:
            continue
        x = case['cutoff']
        l,r = case['new']['endpoints']
        primes = [p for p in range(2,x+1) if all(p%d for d in range(2,isqrt(p)+1))]
        low = [(p,v) for p,v in zip(primes,case['brunel']['residues']) if 2*p<=x]
        reserve = [p for p in primes if 2*p>x]
        survivors = [n for n in range(l+1,r) if all((n-v)%p for p,v in low)]
        edges = []
        for p in reserve:
            cells = defaultdict(list)
            for n in survivors:
                cells[n%p].append(n)
            edges.extend((p,a,b) for group in cells.values() for a,b in combinations(group,2))
        m,d,t,cw,upper = counts(edges,len(survivors),len(reserve))
        if bit_counts(edges)!=(d,cw):
            raise ValueError('Neighborhood cross-check failed')
        if any(all(n%p!=v for p,v in zip(primes,case['new']['residues'])) for n in survivors):
            raise ValueError('Published cover failed')
        print(x,r-l-1,len(survivors),len(reserve),len(survivors)-len(reserve),m,(d-m)//2,d,t,cw,upper)

if __name__=='__main__':
    main()

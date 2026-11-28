"""Exact minimum numbers of local label classes for the 119- and 136-vertex examples."""
from functools import lru_cache
from itertools import combinations

RED119 = {1,3,6,7,8,10,11,13,14,15,17,20,22,24,27,28,29,31,36,39,41,43,45,46,48,50,55,56,57}
RED136 = {1,2,3,5,8,9,10,12,13,14,16,23,25,26,27,29,32,33,34,38,42,43,44,45,46,50,51,54,55,57,59,61,64,66,67}
LABELS = 17
FULL = (1 << LABELS) - 1
SQUARES = {i*i % LABELS for i in range(1,LABELS)}


def block(columns, distance, red):
    # Labels x are fixed by v = columns*x mod 17, column i by v = i mod columns.
    vertex = {(v % columns,(v*pow(columns,-1,LABELS))%LABELS):v for v in range(columns*LABELS)}
    def color(i,x,j,y):
        d = (vertex[i,x] - vertex[j,y]) % (columns*LABELS)
        return min(d,columns*LABELS-d) in red
    for x,y in combinations(range(LABELS),2):
        assert color(0,x,0,y) == ((x-y)%LABELS in SQUARES)
    return [[color(0,x,distance,y) for y in range(LABELS)] for x in range(LABELS)]


def maximal_compatible_subsets(tables):
    # tables[x,y] is a three-bit set of modes compatible with both ordered entries.
    valid = bytearray(1 << LABELS)
    valid[0] = 7
    for mask in range(1,1 << LABELS):
        bit = mask & -mask
        x = bit.bit_length()-1
        rest = mask ^ bit
        allowed = valid[rest]
        while allowed and rest:
            bit = rest & -rest
            allowed &= tables[x][bit.bit_length()-1]
            rest ^= bit
        valid[mask] = allowed
    maximal = []
    for mask in range(1,1 << LABELS):
        if not valid[mask]:
            continue
        outside = FULL ^ mask
        while outside:
            bit = outside & -outside
            if valid[mask | bit]:
                break
            outside ^= bit
        else:
            maximal.append(mask)
    return maximal


def minimum_partition(color):
    tables = [[7]*LABELS for _ in range(LABELS)]
    for x,y in combinations(range(LABELS),2):
        inner_red = (x-y) % LABELS in SQUARES
        allowed = 0
        for mode, expected in enumerate([False,True,inner_red]):
            if color[x][y] == color[y][x] == expected:
                allowed |= 1 << mode
        tables[x][y] = tables[y][x] = allowed
    maximal = maximal_compatible_subsets(tables)
    choices = [[s for s in maximal if s & (1 << x)] for x in range(LABELS)]
    @lru_cache(None)
    def solve(mask):
        if not mask:
            return ()
        pivot = min((x for x in range(LABELS) if mask&(1<<x)),key=lambda x:len(choices[x]))
        return min(((s & mask,) + solve(mask & ~s) for s in choices[pivot]),key=len)
    ans = solve(FULL)
    assert sum(s.bit_count() for s in ans)==LABELS and sum(ans) == FULL
    for group in ans:
        modes=7
        for a,b in combinations((x for x in range(LABELS) if group&(1<<x)),2):
            modes &= tables[a][b]
        assert modes
    return ans


def direct_cell_check(color, groups, upper):
    # Direct feasibility in the original matrix. A larger cell would contain
    # a valid (upper+1)-subset, so this also gives an independent lower bound.
    def valid(labels):
        edges = list(combinations(labels, 2))
        return any(all(color[x][y] == color[y][x] == rule(x,y) for x,y in edges)
                   for rule in (lambda x,y: False, lambda x,y: True,
                                lambda x,y: (x-y) % LABELS in SQUARES))
    assert all(valid([x for x in range(LABELS) if group & (1<<x)]) for group in groups)
    assert max(s.bit_count() for s in groups) == upper
    assert not any(valid(s) for s in combinations(range(LABELS),upper+1))
    assert (LABELS + upper - 1)//upper == len(groups)


def audit():
    for size,red in [(7,RED119),(8,RED136)]:
        minima = []
        for d in range(1,size//2+1):
            mat = block(size,d,red)
            groups = minimum_partition(mat)
            upper = 17 if size == 7 else (5,3,3,5)[d-1]
            direct_cell_check(mat,groups,upper)
            minima.append(len(groups))
            print(size*LABELS, "distance",d, "minimum",len(groups),"partition",
                  [tuple(x for x in range(LABELS) if s&(1<<x)) for s in groups],flush=True)
        assert minima == ([1,1,1] if size == 7 else [4,6,6,4])
        print("minima",minima)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    audit()

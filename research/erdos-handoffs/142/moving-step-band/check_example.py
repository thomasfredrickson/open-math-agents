"""Exhaustively check a 27-triple four-term example at three step locations."""
from collections import Counter
from itertools import product


def run():
    alphabet = (0, 1, 3)
    centers = (1, 19, 37)
    n = 4
    radix = 9 * n + 2
    pairs = tuple(product(alphabet, repeat=2))

    def site(label, u, v):
        return 1 + (4 - label) * u + radix * (label * v + radix * label)

    width = max(site(b, u, v) for u, v in pairs for b in (1, 2, 3))
    base = 2 * width + 1
    label_radix = 9
    ambient = 4**64
    cutoff = 4**16
    shift = 4 * cutoff + 1

    for h in (1, 17, 1009):
        def point(c, b, u, v):
            return shift + site(b, u, v) + base * (c % h + 2 * h * (b + label_radix * (c // h)))

        triples = {(c, u, v): tuple(point(c, b, u, v) for b in (1, 2, 3))
                   for c in centers for u, v in pairs}
        occupied = {x for tile in triples.values() for x in tile}
        assert len(occupied) == 3 * len(triples)
        assert min(occupied) >= 4 * cutoff + 1 and max(occupied) <= ambient - 4 * cutoff
        assert all(2*b - a not in occupied or 3*b - 2*a not in occupied
                   for a in occupied for b in occupied if a < b)

        supports = []
        minima = []
        steps = set()
        for c in centers:
            choices = []
            for u, v in pairs:
                x, y, z = triples[c, u, v]
                d = y - x
                assert 0 < d <= cutoff and z - y == d
                steps.add(d)
                holes = (x - d, z + d)
                assert holes == (point(c, 0, u, 0), point(c, 4, 0, v))
                assert all(1 <= hole <= ambient and hole not in occupied for hole in holes)
                choices.append(holes)
            support = {hole for two in choices for hole in two}
            assert all(support.isdisjoint(other) for other in supports)
            supports.append(support)
            heavy_counts = []
            for assignment in product(*choices):
                loads = Counter(assignment)
                heavy_counts.append(sum(load for load in loads.values() if load > 1))
            assert len(heavy_counts) == 512
            minima.append(min(heavy_counts))
        assert max(steps) - min(steps) == 117
        assert minima == [5, 5, 5]
        print(f"h={h}: step interval [{min(steps)}, {max(steps)}], "
              f"27 triples, minimum H_1={sum(minima)}")


if __name__ == "__main__":
    run()

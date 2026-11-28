"""Exact cross-checks of the survivor model and three growing-window sieves."""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt, log


def coefficient(edited, c, alpha):
    """Sum the local mass at each possible cofactor m."""
    answer = F(0)
    for m in range(1, int(c / alpha) + 1):
        rem = m
        density = F(1)
        for p in edited:
            if rem % p:
                density *= F(p - 2, p - 1)
            else:
                while rem % p == 0:
                    rem //= p
        if rem == 1:
            answer += (c / m - alpha) * density
    return answer


def gain(p, s):
    if s <= 1:
        return F(0)
    k = 0
    while s >= p ** (k + 1):
        k += 1
    return k + (s / p ** k - 1) / (p - 1)


def primes_up_to(h):
    sieve = bytearray([1]) * (h + 1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(h) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((h - p*p) // p + 1)
    return [p for p, flag in enumerate(sieve) if flag]


def direct_count(h, low_primes, edits):
    alive = bytearray([1]) * (h + 1)
    alive[:2] = bytes(2)
    for p in low_primes:
        a = edits.get(p, 0)
        alive[a::p] = bytes((h - a) // p + 1)
    return sum(alive)


def factor_count(h, cutoff, primes, edits):
    smooth = [1]
    for p in edits:
        old = smooth[:]
        power = p
        while power <= h:
            smooth.extend(m * power for m in old if m <= h // power)
            power *= p

    def allowed(n):
        return all(n % p != a for p, a in edits.items())

    answer = sum(m >= 2 and allowed(m) for m in smooth)
    small = sorted(m for m in smooth if m * cutoff <= h)
    for q in primes:
        if q <= cutoff:
            continue
        for m in small:
            if m * q > h:
                break
            answer += allowed(m * q)
    return answer


def algebra_checks():
    primes = [2, 3, 5, 7, 11, 13, 17]
    tests = 0
    for alpha in [F(1, 9), F(1, 3), F(1, 2), F(7, 8)]:
        for c in [F(1), F(16, 9), F(2), F(7, 2), F(11)]:
            base = c - alpha
            for p in primes:
                drop = gain(p, c / alpha)
                assert coefficient([p], c, alpha) == base - alpha * drop
                k = int(drop)
                assert p**k * (1 + (p-1) * (drop-k)) == c / alpha
            for b in range(1, len(primes)):
                values = [coefficient(e, c, alpha) for e in combinations(primes, b)]
                assert min(values) == coefficient(primes[:b], c, alpha)
                tests += len(values)
    assert coefficient([2], F(16, 9), F(1, 3)) == F(2, 3)
    print(f'{tests} fixed-budget subset comparisons passed, plus the one-prime formulas and 16/9 crossing.')


def main():
    algebra_checks()
    print('x | edits | zero | parity | first b residues 1 | first b residues p-1 | leading count')
    alpha = F(1, 3)
    c = F(3)
    for x in [9000, 90000, 900000]:
        cutoff = x // 3
        h = 3*x
        primes = primes_up_to(h)
        low = [p for p in primes if p <= cutoff]
        b = int(log(x)/3)
        values = []
        for edits in [{}, {2: 1}, {p: 1 for p in low[:b]}, {p: p-1 for p in low[:b]}]:
            count = direct_count(h, low, edits)
            assert count == factor_count(h, cutoff, primes, edits)
            values.append(count)
        model = float(coefficient(low[:b], c, alpha)) * x / log(x)
        print(x, b, *values, round(model, 1), sep=' | ')


if __name__ == '__main__':
    main()

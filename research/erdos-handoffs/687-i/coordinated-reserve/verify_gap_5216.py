"""Verify Y(1223) >= 5215 and the exact 5216 gap at this CRT shift.
Thomas Fredrickson (@thomasfredrickson), with Codex. Seeded by Alben Weeks's
200-prime witness. Run with stock Python 3.8+; no data files are required.
"""
from math import gcd, isqrt, prod


LEFT = 229510224718725095094051352633194850468959186195442043723490607112368589529867128547761741605766275518941887416745630895389789010509452639641040091838694864342426707152899459599540902582902907874845988419447316199553301858337648808932089824469030977216996946926582596930644246653249587154034145502867912737841820196295194764517087719930336181003070765684430961592574752648384545026033721975958249319162134312372747494868730355259339493396843876358320052087099115720471554810831824844975170419533398199161878893941


def verify():
    primes = [p for p in range(2, 1224) if all(p % d for d in range(2, isqrt(p) + 1))]
    if len(primes) != 200 or primes[-1] != 1223:
        raise ValueError("Incorrect prime list")
    primorial = prod(primes)
    gap = 5216
    if not (0 <= LEFT < primorial and gcd(LEFT, primorial) == gcd(LEFT + gap, primorial) == 1):
        raise ValueError("Incorrect endpoints")
    covered = bytearray(gap)
    for p in primes:
        residue = -LEFT % p
        for n in range(residue or p, gap, p):
            covered[n] = 1
    for n in range(1, gap):
        if not covered[n] or gcd(LEFT+n, primorial) == 1:
            raise ValueError(f"Uncovered offset {n}")
    print("PASS: Y(1223) >= 5215. The two neighboring coprime integers are 5216 apart.")


if __name__ == "__main__":
    verify()

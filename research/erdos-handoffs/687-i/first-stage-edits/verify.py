"""Independent bit-mask and direct-gcd replay. Requires Python 3.10+."""
from collections import Counter
from hashlib import sha256
import json
from math import gcd, isqrt, prod
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
PINNED = "1dc0bc0d60761982b62b6524c77ada972705896badb05ff93cf10436829b1620"


def check(ok, message):
    if not ok:
        raise ValueError(message)


def primes_up_to(x):
    sieve = bytearray([1]) * (x + 1)
    sieve[:2] = bytes(2)
    for d in range(2, isqrt(x) + 1):
        if sieve[d]:
            sieve[d*d::d] = bytes((x - d*d) // d + 1)
    return [p for p, flag in enumerate(sieve) if flag]


def class_mask(p, residue, lo, length):
    offset = (residue - lo) % p
    if offset >= length:
        return 0
    repetitions = (length - 1 - offset) // p + 1
    return (((1 << (p * repetitions)) - 1) // ((1 << p) - 1)) << offset


def union(masks):
    result = 0
    for mask in masks:
        result |= mask
    return result


def alternative(primes, residues, lo, length, tail):
    all_positions = (1 << length) - 1
    masks = [class_mask(p, a, lo, length) for p, a in zip(primes, residues)]
    prefix = [0]
    suffix = [0] * (len(primes) + 1)
    for mask in masks:
        prefix.append(prefix[-1] | mask)
    for i in reversed(range(len(primes))):
        suffix[i] = suffix[i + 1] | masks[i]
    holes = length - prefix[-1].bit_count()
    best = safe = (holes, 0, 0)
    for i, p in enumerate(primes):
        # Remove p entirely and count the exposed positions in each possible class.
        exposed = all_positions ^ (prefix[i] | suffix[i + 1])
        counts = Counter()
        remaining = exposed
        while remaining:
            bit = remaining & -remaining
            counts[(bit.bit_length() - 1 + lo) % p] += 1
            remaining -= bit
        maximum = max(counts.values(), default=0)
        if maximum:
            residue = min(a for a, count in counts.items() if count == maximum)
            move = (exposed.bit_count() - maximum, p, residue)
            best = min(best, move)
            if not (exposed & masks[i] & ~tail):
                safe = min(safe, move)
    return holes, best, safe


def replay_edits(path):
    raw = path.read_bytes()
    check(sha256(raw).hexdigest() == PINNED, "source differs")
    cases = {case["cutoff"]: case for case in json.loads(raw)["cases"]}
    for row in json.loads((HERE / "edits.json").read_text()):
        case = cases[row["x"]]
        original = case["new"]
        primes = primes_up_to(row["x"])
        low = [p for p in primes if 2 * p <= row["x"]]
        lo = original["endpoints"][0] + 1
        length = original["length"]
        base = case["brunel"]["residues"][:len(low)]
        tail = union(class_mask(p, a, lo, length) for p, a in
                     zip(primes[len(low):], original["residues"][len(low):]))
        count, best, safe = alternative(low, base, lo, length, tail)
        check((count, best, safe) == (row["signed_original"], tuple(row["signed_best_one"]),
                                      tuple(row["signed_safe_one"])), "original optima")
        _, best_p, residue = best
        best_mask = union(class_mask(p, residue if p == best_p else a, lo, length)
                          for p, a in zip(low, base))
        check(length - (best_mask | tail).bit_count() == row["signed_best_tail_holes"],
              "holes left by the best edit")
        zero, one, _ = alternative(low, [0] * len(low), 2, length, 0)
        check((zero, one) == (row["zero"], tuple(row["best_one_from_zero"])), "anchored optimum")
        for budget, key in [(1, "parity"), (4, "first_four_nonzero")]:
            covered = union(class_mask(p, int(i < budget), 2, length) for i, p in enumerate(low))
            check(length - covered.bit_count() == row[key], key)
        changed = base.copy()
        for _, p, residue in row["safe_steps"]:
            changed[low.index(p)] = residue
        covered = union(class_mask(p, a, lo, length) for p, a in zip(low, changed))
        check(length - covered.bit_count() == row["signed_safe_final"] and
              (covered | tail).bit_count() == length, "tail completion")
    print("Original and anchored one-edit optima reproduced on all six intervals by exclusion masks.")


def replay_gap():
    data = json.loads((HERE / "gap-8597.json").read_text())
    primes = primes_up_to(data["x"])
    primorial = prod(primes)
    low = [p for p in primes if 2 * p <= data["x"]]
    tail = primes[len(low):]
    residues = data["residues"]
    check(len(residues) == len(primes) == 1070, "prime/residue count")
    check(residues[:len(low)] == [1, 2, 1] + [0] * (len(low) - 3), "unexpected edits")
    lo, hi = data["test"]
    survivors = [n for n in range(lo, hi + 1) if all(n % p != a for p, a in zip(low, residues))]
    check(survivors == data["survivors"] and tail == data["reserve"] and
          len(survivors) == len(tail) == 480, "singleton budget")
    check(all(n % p == a for n, p, a in zip(survivors, tail, residues[len(low):])),
          "singleton assignment")
    shift = sum(-a * (primorial // p) * pow(primorial // p, -1, p)
                for p, a in zip(primes, residues)) % primorial
    left_offset, right_offset = data["endpoints"]
    left = (shift + left_offset) % primorial
    gap = right_offset - left_offset
    check(str(left) == data["canonical_left"] and gap == data["gap"] == 22566, "CRT/endpoints")
    check(gcd(left, primorial) == gcd(left + gap, primorial) == 1, "endpoint gcd")
    check(all(gcd(left + n, primorial) > 1 for n in range(1, gap)), "interior gcd")
    print("8597: 480 assigned survivors; both endpoint gcds and all 22565 interior gcds pass.")


if __name__ == "__main__":
    replay_edits(Path(sys.argv[1]))
    replay_gap()

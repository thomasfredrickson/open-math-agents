"""Reconstruct the single-edit optima on six pinned intervals."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path

PINNED = "1dc0bc0d60761982b62b6524c77ada972705896badb05ff93cf10436829b1620"


def primes(cutoff):
    return [
        p for p in range(2, cutoff + 1)
        if all(p % d for d in range(2, isqrt(p) + 1))
    ]


def marks(lo, hi, prime_list, residues):
    counts = [0] * (hi - lo + 1)
    for p, residue in zip(prime_list, residues):
        for i in range((residue - lo) % p, len(counts), p):
            counts[i] += 1
    return counts


def options(lo, hi, prime_list, residues, tail):
    counts = marks(lo, hi, prime_list, residues)
    holes = [lo + i for i, count in enumerate(counts) if not count]
    best = safe = (len(holes), 0, 0)  # The unchanged assignment wins ties.
    for p, residue in zip(prime_list, residues):
        private = [i for i in range((residue - lo) % p, len(counts), p) if counts[i] == 1]
        new_hits = Counter(n % p for n in holes)
        if not new_hits:
            continue
        size = max(new_hits.values())
        choice = min(a for a, count in new_hits.items() if count == size)
        move = (len(holes) + len(private) - size, p, choice)
        best = min(best, move)
        if tail is not None and all(tail[i] for i in private):
            safe = min(safe, move)
    return len(holes), best, safe


def moved(prime_list, residues, move):
    result = list(residues)
    _, p, residue = move
    if p:
        result[prime_list.index(p)] = residue
    return result


def run(source):
    raw = source.read_bytes()
    if sha256(raw).hexdigest() != PINNED:
        raise ValueError("source digest mismatch")
    result = []
    for case in json.loads(raw)["cases"]:
        if "new" not in case:
            continue
        x = case["cutoff"]
        all_primes = primes(x)
        low = [p for p in all_primes if 2 * p <= x]
        original = case["brunel"]["residues"][:len(low)]
        entry = case["new"]
        left, right = entry["endpoints"]
        lo, hi = left + 1, right - 1
        tail = marks(lo, hi, all_primes[len(low):], entry["residues"][len(low):])
        if original != entry["residues"][:len(low)]:
            raise ValueError("different original first stage")
        count, best, safe = options(lo, hi, low, original, tail)
        best_marks = marks(lo, hi, low, moved(low, original, best))
        if best_marks.count(0) != best[0]:
            raise ValueError("bad best move")
        remaining = sum(not (v or t) for v, t in zip(best_marks, tail))
        residues = original.copy()
        steps = []
        move = safe
        while move[1]:
            residues = moved(low, residues, move)
            steps.append(move)
            new_count, _, next_move = options(lo, hi, low, residues, tail)
            if new_count != move[0]:
                raise ValueError("bad coverage-preserving move")
            move = next_move
        final = marks(lo, hi, low, residues)
        if any(not (v or t) for v, t in zip(final, tail)):
            raise ValueError("lost the signed interior")

        size = hi - lo + 1
        zeros = [0] * len(low)
        baseline, one, _ = options(2, size + 1, low, zeros, None)
        parity = marks(2, size + 1, low, [1] + zeros[1:]).count(0)
        four = marks(2, size + 1, low, [1] * 4 + zeros[4:]).count(0)
        result.append(dict(
            x=x, length=size, signed_original=count, signed_best_one=best,
            signed_best_tail_holes=remaining, signed_safe_one=safe, safe_steps=steps,
            signed_safe_final=final.count(0), zero=baseline, parity=parity,
            best_one_from_zero=one, first_four_nonzero=four,
        ))
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witnesses", type=Path)
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    rows = run(args.witnesses)
    if args.json:
        print(json.dumps(rows, indent=1))
    else:
        print("cutoff | anchored zero, parity, best one (count, prime), four "
              "| original, best one (count, prime), tail preserved, final, steps")
        for row in rows:
            print(row["x"], row["zero"], row["parity"], row["best_one_from_zero"][:2],
                  row["first_four_nonzero"], row["signed_original"], row["signed_best_one"][:2],
                  row["signed_safe_one"][0], row["signed_safe_final"], len(row["safe_steps"]),
                  sep=" | ")

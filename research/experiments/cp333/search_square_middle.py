"""Exact pruning of possible rough square successors in a bounded source pool."""

from collections import defaultdict, deque
from math import isqrt, prod
from platform import python_version
from sys import argv

from flint import __version__ as flint_version
from flint import fmpz


def primes_upto(limit):
    mark = bytearray(b"\x01") * (limit + 1)
    mark[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if mark[p]:
            first = p * p
            mark[first::p] = bytes((limit - first) // p + 1)
    return [p for p in range(2, limit + 1) if mark[p]]


def packet_hits(base, length, prime):
    if base % prime == 1:
        return length % prime == 0
    return pow(base, length, prime) == 1


def supports(limit, rough, palette):
    small = primes_upto(rough)
    rows = {}
    targets = defaultdict(dict)
    certified_primes = set()
    for p in primes_upto(limit):
        if p <= rough:
            continue
        for e in palette:
            if any(packet_hits(p, e + 1, ell) for ell in small):
                continue
            packet = (p ** (e + 1) - 1) // (p - 1)
            factors = tuple((int(q), val) for q, val in fmpz(packet).factor())
            assert prod(q**val for q, val in factors) == packet
            for q, _ in factors:
                if q not in certified_primes:
                    assert fmpz(q).is_prime()
                    certified_primes.add(q)
            row = (p, e)
            rows[row] = factors
            for q, val in factors:
                targets[q][row] = val
    initial = len(rows)
    pending = deque(targets)
    queued = set(targets)
    zeros = 0
    while pending:
        q = pending.popleft()
        queued.remove(q)
        local = targets[q]
        if not local:
            continue
        copies_by_base = defaultdict(list)
        for row, val in local.items():
            copies_by_base[row[0]].append(val)
        upper = sum(max(v) for v in copies_by_base.values())
        allowed = 0
        for f in range(2, upper + 1, 2):
            if all(not packet_hits(q, f + 1, ell) for ell in small):
                allowed |= 1 << f
        bad = []
        if allowed:
            by_signature = defaultdict(list)
            for row, val in local.items():
                by_signature[tuple(sorted(set(copies_by_base[row[0]])))].append((row, val))
            for signature, entries in by_signature.items():
                if all(allowed & (1 << val) for val in signature):
                    continue
                p = entries[0][0][0]
                reachable = 1
                for other, alternatives in copies_by_base.items():
                    if p == other:
                        continue
                    old = reachable
                    for count in set(alternatives):
                        reachable |= old << count
                for row, val in entries:
                    if not ((reachable << val) & allowed):
                        bad.append(row)
        else:
            bad = list(local)
            zeros += 1
        for row in bad:
            for target, _ in rows.pop(row):
                targets[target].pop(row)
                if target not in queued:
                    pending.append(target)
                    queued.add(target)
    return initial, zeros, rows


if __name__ == "__main__":
    limit = int(argv[1])
    rough = int(argv[2])
    palette = tuple(map(int, argv[3:]))
    assert limit >= rough >= 3 and all(e > 0 and e % 2 == 0 for e in palette)
    print("Python", python_version(), "python-flint", flint_version)
    count, zeros, survivors = supports(limit, rough, palette)
    print(f"Source cutoff {limit}, roughness >{rough}, exponents {palette}.")
    print(f"Initial rows: {count}. Empty admissible target masks: {zeros}. Survivors: {len(survivors)}.")
    if len(survivors) <= 40:
        print("Surviving rows:", sorted(survivors.items()))

"""Exact forest and square-parity controls for CP325."""

from collections import Counter, defaultdict
from math import isqrt, prod
from pathlib import Path
from runpy import run_path


def prime_sieve(limit):
    flag = bytearray(b"\1") * (limit + 1)
    flag[:2] = b"\0\0"
    for p in range(2, isqrt(limit) + 1):
        if flag[p]:
            flag[p * p : limit + 1 : p] = b"\0" * ((limit - p * p) // p + 1)
    return flag


def quadratic(p):
    return p * p + p + 1


def factor(n, primes):
    counts = Counter()
    for p in primes:
        if p * p > n:
            break
        while n % p == 0:
            n //= p
            counts[p] += 1
    if n > 1:
        counts[n] += 1
    return counts


def check_forest(selected, packets):
    suppliers = defaultdict(list)
    rising = {}
    valuations = Counter()
    for p in selected:
        factors = packets[p]
        assert prod(q**v for q, v in factors.items()) == quadratic(p)
        q_up = max(factors)
        assert q_up > p and factors[q_up] == 1
        rising[p] = q_up
        valuations.update(factors)
        for q in factors:
            suppliers[q].append(p)
    assert len(set(rising.values())) == len(rising)

    parent = {}
    terminal = {}
    children = defaultdict(list)
    for p, q in rising.items():
        others = [r for r in suppliers[q] if r != p]
        assert all(r > 4 * q > 4 * p for r in others)
        if others:
            r = min(others)
            parent[p] = r
            children[r].append(p)
        else:
            assert valuations[q] == 1
            terminal[p] = q

    for r, sources in children.items():
        assert prod(p for p in sources) <= prod(rising[p] for p in sources)
        assert prod(rising[p] for p in sources) <= quadratic(r) // rising[r] < r

    paths = {}
    for p in selected:
        nodes = [p]
        while nodes[-1] in parent:
            nodes.append(parent[nodes[-1]])
        paths[p] = nodes
    bins = defaultdict(list)
    for p in selected:
        start = 5
        while p >= 4 * start:
            start *= 4
        bins[start].append(p)

    # Exact product analogues of the log bounds in each of these intervals.
    for start, members in bins.items():
        by_root = defaultdict(list)
        for p in members:
            by_root[paths[p][-1]].append(p)
        for root, subset in by_root.items():
            assert prod(subset) <= root < terminal[root]
        source_product = prod(members)
        assert source_product <= prod(q for q in terminal.values() if q > start)
        for multiplier in (1, 3):
            # Complete the actual product of packets to square exponents.
            # The multiplier-3 fixture also forbids exponent 2 mod 3.
            deficit = {}
            for q, v in valuations.items():
                f = v + v % 2
                if multiplier == 3 and f % 3 == 2:
                    f += 2
                deficit[q] = f - v
            assert all(deficit[q] >= multiplier for q in terminal.values())
            assert source_product**multiplier <= prod(
                q**v for q, v in deficit.items() if q > start
            )

    return (
        len(terminal),
        len(parent),
        max(map(len, paths.values()), default=0),
        max(map(len, children.values()), default=0),
    )


def scan_square_kernels(flag):
    limit = len(flag) - 1
    reduced = {}
    for q in range(7, limit + 1, 6):
        if not flag[q]:
            continue
        a = 2
        root = pow(a, (q - 1) // 3, q)
        while root == 1:
            a += 1
            root = pow(a, (q - 1) // 3, q)
        assert root != 1 and pow(root, 3, q) == 1
        for x in (root, q - 1 - root):
            modulus = q * q
            lifted = (x - q * ((quadratic(x) // q) * pow(2 * x + 1, -1, q) % q)) % modulus
            assert quadratic(lifted) % modulus == 0
            for p in range(lifted, limit + 1, modulus):
                if p % 6 != 5 or not flag[p]:
                    continue
                value = reduced.get(p, quadratic(p))
                assert value % modulus == 0
                while value % modulus == 0:
                    value //= modulus
                reduced[p] = value

    buckets = defaultdict(list)
    for p in range(5, limit + 1, 6):
        if flag[p]:
            buckets[reduced.get(p, quadratic(p))].append(p)
    collision_count = sum(len(group) > 1 for group in buckets.values())
    print(
        f"square-kernel scan p <= {limit}: {sum(map(len, buckets.values()))} primes; "
        f"{len(reduced)} non-squarefree packets; {collision_count} collision groups"
    )
    assert collision_count == 0


def check_pell_fixture():
    project = Path(__file__).resolve().parents[3]
    base = project / "research/notes/cp104/solver-extended/slow-power/check_square_pairs.py"
    record = run_path(str(base))["pell_pair"]()
    p, r = record["source_primes"]
    root_factors = record["square_successor_root_factors"]
    assert max(root_factors) < r and max(factor(quadratic(p), (7, 13, 19))) < p
    assert p % 6 == r % 6 == 5
    print("CP104 exact Pell replay: common kernel 7 with no rising factor in either packet")


def main():
    flag = prime_sieve(1_000_000)
    trial_primes = tuple(p for p in range(2, 50_001) if flag[p])
    packets = {p: factor(quadratic(p), trial_primes) for p in trial_primes if p % 6 == 5}
    eligible = tuple(p for p, factors in packets.items() if max(factors) > p)
    for label, selected in (
        ("all rising", eligible),
        ("rising squarefree semiprime", tuple(p for p in eligible if sorted(packets[p].values()) == [1, 1])),
    ):
        roots, edges, depth, degree = check_forest(selected, packets)
        print(f"{label}, p <= 50000: rows={len(selected)} roots={roots} edges={edges} depth={depth} max_children={degree}")
        assert edges and depth > 2
    assert check_forest((5, 11, 11867), packets) == (1, 2, 2, 2)
    assert packets[11867] == {7: 1, 19: 1, 31: 1, 34159: 1}
    print("branching subfamily: rows 5 and 11 feed row 11867 via 31 and 19")
    scan_square_kernels(flag)
    check_pell_fixture()
    print("all exact CP325 controls passed")


if __name__ == "__main__":
    main()

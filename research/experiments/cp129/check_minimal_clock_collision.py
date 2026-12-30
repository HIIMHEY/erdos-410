"""Exact finite diagnostics for the cp129 minimal-clock collision lemma.

Run with the problem's pinned CPython environment. This proves no asymptotic
statement. All asserted packet-share comparisons and cardinalities use integers.
"""

from collections import Counter
from hashlib import sha256
from itertools import combinations
from math import factorial, gcd, lcm
from pathlib import Path
import json
import platform
import sympy


def valuation(n, q):
    out = 0
    while n % q == 0:
        n //= q
        out += 1
    return out


def packet(p, h):
    return (p**h - 1) // (p - 1)


def main():
    counts = Counter()
    fixtures = []
    max_orders = []
    # Full enumeration: q <= 503 and 2q-1 <= p < 3q, p prime.
    # This larger band contains any near-critical width-two column with eps<1.
    for q in sympy.primerange(3, 504):
        rows = []
        for p in sympy.primerange(2*q - 1, 3*q):
            h = int(sympy.n_order(p, q))
            if h == 1:
                continue
            r = packet(p, h)
            nu = valuation(r, q)
            assert nu == valuation(p**h - 1, q)
            above = q**(4*nu) > r**3
            rows.append((p, h, nu, above))
            counts['minimal_packets'] += 1
            counts['above_three_quarters'] += above
        for a, z in combinations(rows, 2):
            p1, h1, nu1, above1 = a
            p2, h2, nu2, above2 = z
            H = lcm(h1, h2)
            m = min(h1 - 1, h2 - 1)
            counts['supplier_pairs'] += 1
            if 9*m*m >= 64*H:
                counts['pair_gap_criterion'] += 1
                assert not (above1 and above2), (q, a, z)
            if h1 == h2 and h1 >= 9:
                counts['equal_clock_pairs_at_least_nine'] += 1
                assert not (above1 and above2), (q, a, z)
            if min(nu1, nu2) >= 2 and len(fixtures) < 8:
                fixtures.append({'q': q, 'p1': p1, 'p2': p2,
                                 'h1': h1, 'h2': h2,
                                 'nu1': nu1, 'nu2': nu2})
        if rows:
            max_orders.append(max(t[1] for t in rows))
    # Independently check that X^H=1 mod q^k has H roots for small q, k.
    for q in sympy.primerange(3, 32):
        for H in sympy.divisors(q - 1):
            for k in (1, 2, 3):
                modulus = q**k
                roots = [x for x in range(1, modulus)
                         if pow(x, H, modulus) == 1]
                assert len(roots) == H, (q, H, k, len(roots))
                counts['torsion_root_counts'] += 1
    # An explicit higher-precision same-order pair outside the narrow b=2 band.
    q, p1, p2, h, k = 7, 19, 31, 6, 2
    assert int(sympy.n_order(p1, q)) == int(sympy.n_order(p2, q)) == h
    intrinsic = [valuation(p1**h - 1, q), valuation(p2**h - 1, q)]
    assert intrinsic == [3, 2] and min(intrinsic) == k
    mod = q**k
    products = []
    for i in range(10):
        for j in range(10):
            value = p1**i * p2**j
            if value < mod:
                products.append(value)
                assert pow(value, h, mod) == 1
    assert len(set(products)) == len(set(x % mod for x in products))
    assert len(products) <= h
    # Pure integer certification of the convenient h>=9 cutoff.
    for h in range(9, 100001):
        assert 9*(h-1)**2 >= 64*h
    result = {
        'scope': 'exact finite diagnostics only; paper proof is separate',
        'python': platform.python_version(),
        'sympy': sympy.__version__,
        'script_sha256': sha256(Path(__file__).read_bytes()).hexdigest(),
        'domain': {'receiving_primes': '3 <= q <= 503',
                   'supplier_primes': '2q-1 <= p < 3q',
                   'torsion_test': 'q <= 31 prime, H|q-1, k=1,2,3',
                   'same_clock_threshold_integer_test': '9 <= h <= 100000'},
        'counts': dict(counts),
        'all_assertions_passed': True,
        'largest_order_seen': max(max_orders),
        'higher_precision_fixture': {'q': q, 'p': [p1, p2],
                                     'h': 6, 'nu': intrinsic,
                                     'products_below_qk': products},
        'additional_fixtures': fixtures,
    }
    output = Path(__file__).with_name('MINIMAL_CLOCK_CHECKS.json')
    output.write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()

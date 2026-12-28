"""Search a finite relaxation of a stationary clean {2,4} transfer system.

Logarithms are multiples of 1 / denominator. No prime or packet identity
is asserted by this search. Rising capacities apply separately by size
and by residue. Equal leading logarithms can have a strict size order.
"""

import argparse
import itertools
import json

from sympy import Rational
from sympy.solvers.simplex import InfeasibleLPError, linprog


def search(denominator, max_weight=None, strict=False):
    if max_weight is None:
        max_weight = 5 * denominator // 3
    highs = tuple(range(denominator, 2 * max_weight - 2 * denominator + 1))
    doubles = tuple(highs)
    triples = tuple(range((3 * denominator + 1) // 2, max_weight + 1))
    residues = (2, 3, 4)
    high_types = tuple(itertools.product(highs, residues))

    quartic = [
        (x, factors)
        for n in (3, 5)
        for factors in itertools.combinations_with_replacement(doubles + triples, n)
        if sum(factors) % 4 == 0 and (x := sum(factors) // 4) in highs
    ]
    quadratic = []
    for n in (2, 3):
        allowed = doubles if n == 2 else triples
        for ys in itertools.combinations_with_replacement(highs, n):
            if strict and n == 2 and ys[0] == ys[1]:
                continue
            if sum(ys) % 2 or (x := sum(ys) // 2) not in allowed:
                continue
            for rs in itertools.product(residues, repeat=n):
                product = 1
                for residue in rs:
                    product = product * residue % 5
                if product != 3:
                    continue
                factors = tuple(zip(ys, rs))
                quadratic.append((x, factors))

    # Keep one variable per row type. Split quartics by their residue at
    # the input so recipient capacities can be measured by residue too.
    rows4 = [(x, r, factors) for x, factors in quartic for r in residues]
    rows2 = quadratic
    n4 = len(rows4)

    equalities = []
    targets = []
    for x in doubles + triples:
        equalities.append([fs.count(x) for _, _, fs in rows4] + [-2 * (y == x) for y, _ in rows2])
        targets.append(0)
    for x, r in high_types:
        equalities.append([-4 * (y == x and s == r) for y, s, _ in rows4] + [fs.count((x, r)) for _, fs in rows2])
        targets.append(0)
    equalities.append([1] * n4 + [0] * len(rows2))
    targets.append(1)

    inequalities = []
    for x, r in high_types:
        # A double sends at most one rising copy, here its last entry.
        inequalities.append([-(y == x and s == r) for y, s, _ in rows4]
                            + [int(len(fs) == 2 and fs[-1] == (x, r)) for _, fs in rows2])
        # At least one incoming copy is from a strictly larger supplier
        # (a tied leading log is allowed, with the actual q > 2r).
        inequalities.append([int(y == x and s == r) for y, s, _ in rows4]
                            + [-sum((y > x if strict else y >= x) and (yy, rr) == (x, r)
                                    and (len(fs) == 3 or i == 0)
                                    for i, (yy, rr) in enumerate(fs))
                               for y, fs in rows2])

    # Ask for doubles whose high-prime endpoints differ in leading logs.
    # If this can coexist with recurrent deficits, a cost based only on
    # their size gap and stationary counts cannot suffice.
    objective = [0] * n4 + [-int(len(fs) == 2 and fs[0][0] != fs[1][0]) for _, fs in rows2]
    deficit = [-int(len(fs) == 3 and sum(q in doubles for q in fs) == 2) for _, _, fs in rows4] + [0] * len(rows2)
    inequalities.append(deficit)
    bounds = [0] * (len(inequalities) - 1) + [-Rational(1, 24)]
    scope = {"denominator": denominator, "max_weight": max_weight, "strict": strict,
             "variables": (len(rows4), len(rows2))}
    try:
        optimum, vector = linprog(objective, inequalities, bounds, equalities, targets)
    except InfeasibleLPError:
        return {**scope, "feasible": False}

    assert all(sum(x * y for x, y in zip(row, vector)) == target for row, target in zip(equalities, targets))
    assert all(sum(x * y for x, y in zip(row, vector)) <= bound for row, bound in zip(inequalities, bounds))
    assert all(value >= 0 for value in vector)
    return {**scope, "feasible": True, "far_doubles": str(-optimum),
            "deficits": str(-sum(x * y for x, y in zip(deficit, vector))),
            "quartic": [(row, str(x)) for row, x in zip(rows4, vector[:n4]) if x],
            "quadratic": [(row, str(x)) for row, x in zip(rows2, vector[n4:]) if x]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("denominator", type=int)
    parser.add_argument("--max-weight", type=int)
    parser.add_argument("--strict", action="store_true")
    args = parser.parse_args()
    print(json.dumps(search(args.denominator, args.max_weight, args.strict), indent=2))

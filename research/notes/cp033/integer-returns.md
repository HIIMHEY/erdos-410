# Charging exact growth across endpoints at different times

Consider any actual orbit segment from s through T. Split its prime-power **source occurrences** into trees. Start one tree at every occurrence at time s, every binary source, and every source with exponent at least two. An odd singleton at an interior time has exactly one incoming copy from exactly one actual source packet. Give this singleton to its parent's tree. Optional extra prime labels may always start new trees. At each new root, its arriving copies end their previous trees. At time T all copies end their trees.

This prescription is integral. For example, two parents each sending a 5 to the same future block contribute one 5 to each respective frontier. The new block with exponent two starts its own tree exactly once. If one source sends factors that arrive at multiple later times, its tree has an endpoint multiset spanning those times. There is no choice of proportional weights or conditional independence assumption.

Write B=p^e for a root and M for the product of all prime copies on its frontier, with their multiplicities. The product of the actual abundancies over its assigned source occurrences is M/B. Every transparent interior singleton cancels from numerator and denominator. Every tree has at least its root occurrence and positive gain, hence M>B. The trees partition **all** sources. In particular

    a_T/a_s = ∏_trees M/B,
    log(a_T/a_s) ≥ Σ_trees log(1 + gcd(M,B)/B).

At a tree where b=v_p(M)≥e, its gain is the logarithm of an integer at least 2. At a tree with b<e, the logarithmic lower bound is log(1+p^{b−e}). Both inequalities follow because gcd(M,B) divides the positive integer M−B. One may keep the exact gains of integer-return trees in the bound. Products for different trees multiply even when their frontiers arrive at the same later prime block. This extends the merger-free single-strand charge in cp030 to arbitrarily branching trees, varying endpoint times and shared terminal blocks. It stops at the first repeated-power block or anchor on each branch. The subsequent descendants can still be traced as separate trees with a fresh denominator.

## Test against the proposed proof

In the 293 certified edges from 2, with only 2 designated as an extra stopping label, the partition contained 2,234 trees. At 1,618 of them frontier copies reached more than one time. At 647 trees some copies of the root prime returned. Only 37 returned at least the entire original exponent. Those 37 account for 29.0601 natural log units of actual growth. Adding the integer-spacing guarantee at every other tree raises the certified arithmetic lower bound (displayed approximately) to 36.6452. The actual increase was 522.4631. Treating each of the 647 returns as a fresh integer multiple would give a false justification even when its aggregate happens to be below the observed growth. The exact tree and whole-window product equalities were checked as rational numbers. [Experiment](../../experiments/cp033_integer_returns.py) · [Saved output](integer-returns.json)

Run from the erdos-410 directory:

    computation/.venv/Scripts/python.exe -I -S research/experiments/cp033_integer_returns.py

For the target it would suffice to show the sum of these disjoint log gains, **lower bounded independently from the actual growth**, is superlinear on every fixed orbit. Integer-return counts alone cannot suffice unless their number per time diverges or they yield growing multipliers. Incomplete returns can carry large denominators, and a contribution that returns only after a merger can be split over several trees. The partition solves an accounting issue but has yet to force enough expensive returns. No asymptotic conclusion is drawn from the run.

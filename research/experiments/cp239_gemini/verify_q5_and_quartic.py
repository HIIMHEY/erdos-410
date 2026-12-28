r"""Numerical verification for Q5 (factored receiver inequality, LP bounds) and
Proposition 2 (Quartic Larger-Receiver Injection for Phi_5).

Run with:
    .\computation\.venv\Scripts\python.exe -I -B research\experiments\cp239_gemini\verify_q5_and_quartic.py
"""
from __future__ import annotations

import json
from pathlib import Path
import sympy as sp


def check_quartic_injection(q_limit: int = 5000) -> dict:
    """Exhaustively check all primes q <= q_limit for pairs of primes 1 < p1 < p2 < sqrt(q)
    both dividing Phi_5(p) = p^4 + p^3 + p^2 + p + 1 mod q."""
    checked_primes = 0
    total_roots_under_sqrt = 0
    for q in sp.primerange(2, q_limit + 1):
        if q % 5 != 1:
            continue
        checked_primes += 1
        # Find primes p < sqrt(q) with p^4 + p^3 + p^2 + p + 1 == 0 (mod q)
        bound = int(q**0.5)
        hits = []
        for p in sp.primerange(2, bound + 1):
            if p * p < q and (pow(p, 4, q) + pow(p, 3, q) + pow(p, 2, q) + p + 1) % q == 0:
                hits.append(p)
        assert len(hits) <= 1, f"Counterexample at q={q}: {hits}"
        total_roots_under_sqrt += len(hits)
    return {
        "passed": True,
        "q_limit": q_limit,
        "primes_1_mod_5_checked": checked_primes,
        "single_prime_hits_found": total_roots_under_sqrt,
        "pairs_found": 0,
    }


def check_q5_identities() -> dict:
    """Symbolically verify the factored receiver inequality and Q5 vs Q4 comparison."""
    f, lam, K, sig = sp.symbols("f lam K sig", positive=True)
    gam = (1 - sig) / sig
    diff = sp.factor(gam * (f * lam - 4 * K) + 4 * (1 + gam) * (K - lam) - f * (K - lam))
    expected = (f - 4) * (lam - K * sig) / sig
    assert sp.simplify(diff - expected) == 0

    # Verify Q5 strictly beats Q4 on (0, 1)
    q4 = (3 - sig) / (2 * (4 - sig))
    q5_low = (3 - 4 * sig) / (2 * (4 - 5 * sig))
    gap_low = sp.factor(q4 - q5_low)
    assert sp.simplify(gap_low - sig**2 / (2 * (4 - sig) * (4 - 5 * sig))) == 0
    gap_high = sp.factor(q4 - sp.Rational(1, 3))
    assert sp.simplify(gap_high - (1 - sig) / (6 * (4 - sig))) == 0

    # Sample values table
    table = []
    for s_val in (sp.Rational(1, 4), sp.Rational(1, 3), sp.Rational(1, 2), sp.Rational(2, 3), sp.Rational(3, 4)):
        q4_v = float(q4.subs(sig, s_val))
        q5_v = float((q5_low if s_val <= sp.Rational(1, 2) else sp.Rational(1, 3)).subs(sig, s_val))
        assert q5_v < q4_v
        table.append({"sigma_star": str(s_val), "Q4": round(q4_v, 6), "Q5": round(q5_v, 6)})

    return {
        "passed": True,
        "factored_receiver_diff": str(diff),
        "q4_minus_q5_low": str(gap_low),
        "q4_minus_q5_high": str(gap_high),
        "comparison_table": table,
    }


def main() -> None:
    res = {
        "quartic_injection": check_quartic_injection(5000),
        "q5_identities": check_q5_identities(),
    }
    out = Path(__file__).resolve().parent / "Q5_RESULT.json"
    out.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()

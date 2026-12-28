"""Independent witnesses for the cp246–cp250 paper audit.

Run from erdos-410 with computation/.venv/Scripts/python.exe -I -B.
This script reads the frozen copies and replay outputs and writes only to stdout.
"""

import hashlib
import itertools
import json
import math
import random
from fractions import Fraction as F
from pathlib import Path

from sympy import Matrix, isprime


PROBLEM = Path(__file__).resolve().parents[3]
RESEARCH = PROBLEM / "research"
INTAKE = RESEARCH / "notes/cp251/as-received"
RUN = RESEARCH / "experiments/cp251"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def tree_sha(folder, exclude=()):
    tree = hashlib.sha256()
    for item in sorted(p for p in folder.rglob("*") if p.is_file()):
        relative = item.relative_to(folder).as_posix()
        if relative not in exclude:
            tree.update(relative.encode("utf-8") + b"\0" + bytes.fromhex(sha(item)))
    return tree.hexdigest()


def provenance():
    result = {}
    for number in range(246, 251):
        name = f"cp{number}"
        frozen = INTAKE / name
        ledger = frozen / f"{name}.json"
        record = json.loads(ledger.read_bytes())
        original_result = frozen / "experiments/RESULT.json"
        replay_result = RUN / name / "RESULT.json"
        inputs = {}
        for section in ("notes", "experiments"):
            expected = record["reviewed_inputs"][f"research/{section}/{name}"]
            received = frozen / section
            hashes = {p.name: sha(p) for p in sorted(received.iterdir())}
            received_sha = tree_sha(received)
            without_handoff = tree_sha(received, ("CODEX_HANDOFF.md",))
            assert expected in (received_sha, without_handoff)
            inputs[section] = {
                "ledger_sha256": expected,
                "as_received_tree_sha256": received_sha,
                "tree_sha256_without_handoff": without_handoff,
                "as_received_file_sha256": hashes,
            }
        assert all(
            sha(p) == sha(RUN / name / p.name)
            for p in (frozen / "experiments").glob("*.py")
        )
        assert json.loads(original_result.read_bytes()) == json.loads(
            replay_result.read_bytes()
        )
        result[name] = {
            "checkpoint_sha256": sha(ledger),
            "inputs": inputs,
            "replay_result_sha256": sha(replay_result),
            "byte_equal_receipt": sha(original_result) == sha(replay_result),
            "json_equal_receipt": True,
        }
    return result


def m5_checks():
    # cp246 verify_m5.py vertices and even-to-odd rows.
    rows = {
        0: (8, 9, 10),
        1: (8, 12, 13),
        2: (9, 14, 15),
        3: (10, 16, 17),
        4: (11, 18, 19),
        5: (11, 12, 14),
        6: (13, 15, 16),
        7: (17, 18, 19),
    }
    quartics = (1, 5, 2, 6, 3)
    shared_q = (12, 14, 15, 16)
    for a, b, q in zip(quartics, quartics[1:], shared_q):
        assert q in rows[a] and q in rows[b]
    targets = sorted({j for i in quartics for j in rows[i]})
    source_height = sum(4 * (5 if i <= 5 else 6) for i in quartics)
    receiving_height = sum(2 * (4 if j < 12 else 8) for j in targets)
    assert receiving_height < F(3, 2) * source_height
    assert 2 * source_height - 16 * len(shared_q) < F(3, 2) * source_height

    ell = 13
    squares = {x * x % ell for x in range(1, ell)}
    s_plus = [x for x in range(1, ell) if (x * x + x + 1) % ell in squares]
    assert len(s_plus) < (ell - 3) // 2

    # An allowed mod-7 choice in the text's recipe with unequal Q marginals.
    allowed = (1, 3, 5, 6)
    triple = {
        b: next(
            ts for ts in itertools.product(allowed, repeat=3)
            if math.prod(ts) % 7 == sum(b**k for k in range(5)) % 7
        )
        for b in range(1, 7)
    }
    # Symmetrize B4 to give one marginal per P edge. For B21 use this
    # marginal, the lexicographically first eligible Q pair, then symmetrize.
    p_counts = {x: sum(ts.count(x) for ts in triple.values()) for x in allowed}
    branch_q_counts = {x: F(0) for x in allowed}
    for b, ts in triple.items():
        residue = math.prod(ts) % 7
        for p in allowed:
            pair = next(
                us for us in itertools.product(allowed, repeat=2)
                if p * math.prod(us) % 7 == residue
            )
            for x in pair:
                branch_q_counts[x] += F(p_counts[p], 18 * 6 * 2)
    b22_q_counts = {x: F(sum(ts.count(x) for ts in triple.values()), 18) for x in allowed}
    assert sum(branch_q_counts.values()) == sum(b22_q_counts.values()) == 1
    assert branch_q_counts != b22_q_counts
    return {
        "path_source_ids": quartics,
        "shared_Q_ids": shared_q,
        "receiving_height_at_M1": receiving_height,
        "receiving_height_upper_bound_on_lifted_path": 2 * source_height - 64,
        "required_height": str(F(3, 2) * source_height),
        "S_plus_mod_13": s_plus,
        "mod_7_B21_Q_marginal": {x: str(v) for x, v in branch_q_counts.items()},
        "mod_7_B22_Q_marginal": {x: str(v) for x, v in b22_q_counts.items()},
    }


def switch_checks():
    rq = F(232, 10) / (44 - 3 * F(31, 10) - F(232, 10))
    assert rq > 2
    word = "0" * 30 + "1"
    complexity = [
        len({word[i:i + k] for i in range(len(word) - k + 1)})
        for k in range(1, 7)
    ]
    assert complexity == [2] * 6
    assert all(
        any(word[i] != word[i + d] for i in range(2, len(word) - d))
        for d in (1, 2)
    )
    return {
        "upper_corner_r1_over_r2": str(rq),
        "word": word,
        "complexities_lengths_1_through_6": complexity,
        "suffix_starting_after_two_positions_has_no_period_at_most_two": True,
    }


def first_composite_angle_divisor():
    primes = [p for p in range(5, 400) if isprime(p)]
    for p, q in itertools.combinations(primes, 2):
        d = math.gcd(math.gcd(p * p + p + 1, q * q + q + 1), q - p)
        while d % 3 == 0:
            d //= 3
        if d > 1 and not isprime(d):
            return {"p1": p, "p2": q, "claimed_prime_q0": d}
    raise AssertionError("No composite divisor in the submitted search range")


def omitted_sign_sample():
    edges = [(0, 1, 5), (1, 2, 5), (2, 3, 5), (3, 4, 5),
             (0, 2, 6), (1, 3, 6), (2, 4, 6), (4, 0, 6)]
    target_columns = (0, 1, 3, 4)
    rng = random.Random(249)
    rank5_constant_samples = 0
    first = None
    for sample in range(1, 10001):
        rows = [[0] * 7 for _ in edges]
        for row, edge in zip(rows, edges):
            for col in edge:
                row[col] = rng.choice((-1, 1))
        t = tuple(rng.choice((-1, 1)) for _ in target_columns)
        kernel = Matrix(rows).nullspace()
        if len(kernel) != 2:
            continue
        values = [
            tuple(str(t[i] * v[col]) for v in kernel)
            for i, col in enumerate(target_columns)
        ]
        # For uniform s the sum(a_i s_i) condition is automatic.
        if len(set(values)) != 4:
            continue
        rank5_constant_samples += 1
        if first is None:
            first = {"sample": sample, "rows": rows, "tP": t, "kernel_signatures": values}
    assert rank5_constant_samples > 0
    return {
        "rank5_constant_s_escapes_omitted_from_reported_counters": 2 * rank5_constant_samples,
        "first_witness": first,
    }


def width3_case_check():
    # An exact transfer-matrix control for the written split in subcase 2C.
    # The test concerns its algebraic hypotheses and mass inequalities.
    m = Matrix([[2, 2, 1], [1, 1, 3], [1, 1, 0]])
    n = Matrix([[200, 202, 201], [202, 200, 201], [196, 196, 196]])
    qprime_mass = Matrix([F(4951, 10000), F(4949, 10000), F(1, 100)])
    assert list(Matrix([[1, 1, 1]]) * m) == [4, 4, 4]
    assert list(Matrix([[1, 1, 1]]) * n) == [598, 598, 598]
    w = 99 * m[0, :] - 100 * m[1, :]
    assert list(w) == [98, 98, -201] and w * n == Matrix([[0, 0, 0]])
    assert list(n[:, 2]) == [201, 201, 196]
    assert (m * n)[0, 2] > 0 and (m * n)[1, 2] > 0
    mid_mass = n * qprime_mass / 598
    start_mass = m * mid_mass / 4
    assert all(F(326, 1000) < value < F(347, 1000) for value in mid_mass)
    assert F(3, 2) * sum(sorted(mid_mass)[1:]) < F(101, 100)
    for mass, coeff in [(start_mass, F(5, 3)), (qprime_mass, 2 - F(2, 598))]:
        assert coeff * (max(mass) + min(mass)) < F(101, 100)
        assert coeff * sum(sorted(mass)[1:]) > F(101, 100)
    return {
        "M": m.tolist(),
        "N": n.tolist(),
        "w": w.tolist()[0],
        "n_third_column": list(n[:, 2]),
        "start_mass": list(map(str, start_mass)),
        "mid_mass": list(map(str, mid_mass)),
        "terminal_mass": list(map(str, qprime_mass)),
        "scope": "symbolic case exhaustion control, fails the separate single row abc test",
    }


if __name__ == "__main__":
    print(json.dumps({
        "provenance": provenance(),
        "m5": m5_checks(),
        "switch": switch_checks(),
        "cp249_composite_divisor": first_composite_angle_divisor(),
        "cp249_sign_audit": omitted_sign_sample(),
        "width3_case_audit": width3_case_check(),
    }, indent=2, default=int))

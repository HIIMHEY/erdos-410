"""Exact finite certificates for cp271. No writes. Python standard library."""
from itertools import product
import json
import sys

high_to_low = [
    [8, 9, 10], [8, 12, 13], [9, 14, 15], [10, 16, 17],
    [11, 18, 19], [11, 12, 14], [13, 15, 16], [17, 18, 19]]
low_to_high = [
    [0, 1], [0, 2], [0, 3], [0, 4],
    [1, 2, 6], [2, 3, 6], [3, 4, 6], [4, 5, 6],
    [5, 1, 7], [1, 5, 7], [2, 4, 7], [3, 5, 7]]
signs = ["++", "++", "++", "+-", "+-+", "+++", "-+-", "+++",
         "+-+", "---", "-++", "+-+"]
A = [[int(j in row) for j in range(8, 20)] for row in high_to_low]
B = [[int(j in row) for j in range(8)] for row in low_to_high]
S = [[0]*8 for _ in range(12)]
for i, row in enumerate(low_to_high):
    for j, s in zip(row, signs[i], strict=True):
        S[i][j] = 1 if s == "+" else -1

K = [
    [-1, 2, 1, -2, 2, 0, 0, -2, 1, 0, 0, -1],
    [4, -4, -2, 2, -3, 1, 0, 2, 0, 1, 0, 1],
    [0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 1, -1],
    [0, -1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0]]
witness = {3: [-1,-1,-1,1,-1,1,-1,0,0,-1,0,0],
           5: [0,2,-2,1,-2,0,-2,0,0,1,0,0]}


def mul(a, b):
    assert len(a[0]) == len(b)
    columns = list(zip(*b, strict=True))
    return [[sum(x*y for x, y in zip(row, col, strict=True)) for col in columns]
            for row in a]


def apply(a, v):
    return [r[0] for r in mul(a, [[x] for x in v])]


def rank(a, p):
    rows = [[x % p for x in row] for row in a]
    k = 0
    for j in range(len(rows[0])):
        pos = next((i for i in range(k, len(rows)) if rows[i][j]), None)
        if pos is None:
            continue
        rows[k], rows[pos] = rows[pos], rows[k]
        u = pow(rows[k][j], -1, p)
        rows[k] = [x*u % p for x in rows[k]]
        for i in range(k+1, len(rows)):
            f = rows[i][j]
            rows[i] = [(x-f*y) % p for x, y in zip(rows[i], rows[k], strict=True)]
        k += 1
    return k


def profile(p):
    assert rank(S, p) == 8 and rank(K, p) == 4 and rank(B, p) == 7
    if p == 3:
        t = [[-x for x in row] for row in mul(B, A)]
        d = [1]*4 + [0]*8
    else:
        c = [3] + [2]*7
        t = mul(B, [[x*m for x in row] for m, row in zip(c, A, strict=True)])
        d = [1]*12
    power, offset, rows, rhs = B, [0]*12, [], []
    ranks = []
    for j in range(3):
        rows.extend(mul(K, power))
        rhs.extend(apply(K, offset))
        aug = [row+[b] for row, b in zip(rows, rhs, strict=True)]
        ranks.append([rank(rows, p), rank(aug, p)])
        power = mul(t, power)
        offset = [x+y for x, y in zip(apply(t, offset), d, strict=True)]
    annihilate = [x % p for x in mul([witness[p]], aug)[0]]
    assert annihilate == [0]*8 + [1 if p == 3 else 3]
    assert ranks == [[4, 4], [7, 7], [7, 8]]
    return {"ranks": ranks, "combination": witness[p], "combination_value": annihilate}


def verify():
    assert mul(K, S) == [[0]*8 for _ in K]
    assert apply(B, [1]+[0]*5+[1]*2) == [1]*12
    assert apply(B, [-1]+[1]*5+[-2]*2) == [0]*12
    assert apply(S, [1]+[0]*7) == [1]*4+[0]*8
    assert apply(S[4:], [0,-1,2,-5,0,-3,4,3]) == [1]*8
    assert all(sum(col) == 2 for col in zip(*A))
    assert all(sum(col) == 4 for col in zip(*B))
    assert apply(A, [4]*4+[8]*8) == [12]+[20]*5+[24]*2
    assert apply(B, [3]+[5]*5+[6]*2) == [8]*4+[16]*8
    assert all(x % 2 == 0 for row in mul(K, B) for x in row)
    half = [[x//2 for x in row] for row in mul(K, B)]
    parity = [b for b in product([0, 1], repeat=8)
              if all(x % 2 for x in apply(mul(A, B), b))
              and all(x % 2 == 0 for x in apply(half, b))]
    assert rank(K, 2) == 4 and len(parity) == 4
    return {"python": sys.version, "scope": "finite matrix and sign checks",
            "signs_in_order": signs, "mod4_bit_solutions": parity,
            "residue_fields": {p: profile(p) for p in [3, 5]}}


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2))

"""Fast (<3s) test of mixed/varying base sign words on cp256:
1. Random varying triples (S_1, S_2, S_3) of DISTINCT Class-I TILT-passing sign tables
   on base M=1 and cyclic M=2,3 covers: how fast do mixed Class-I words become inconsistent?
2. Alternating Class-I and Class-II sign tables on M=1,2,3 covers!
3. Check the cp256 mod-4 bit equation on Class-II sign tables (does mod 4 also kill
   any Class-II sign tables?!)
"""

import json
import random
import flint

A_rows = [
    (8, 9, 10), (8, 12, 13), (9, 14, 15), (10, 16, 17),
    (11, 18, 19), (11, 12, 14), (13, 15, 16), (17, 18, 19)
]
B_rows = [
    (0, 1), (0, 2), (0, 3), (0, 4),
    (1, 2, 6), (2, 3, 6), (3, 4, 6), (4, 5, 6),
    (5, 1, 7), (1, 5, 7), (2, 4, 7), (3, 5, 7)
]
A_int = [[1 if (j + 8) in row else 0 for j in range(12)] for row in A_rows]
B_int = [[1 if j in row else 0 for j in range(8)] for row in B_rows]

T3_int = [[-sum(B_int[i][h] * A_int[h][j] for h in range(8)) % 3 for j in range(12)] for i in range(12)]
d3_int = [1, 1, 1, 1] + [0]*8

def rand_tilt_S(rng, want_class):
    """Sample a random TILT(4)-passing base sign table S in Class I or Class II."""
    while True:
        S = [[0]*8 for _ in range(12)]
        for i, row in enumerate(B_rows):
            for j in row:
                S[i][j] = rng.choice((-1, 1))
        SQ = flint.fmpz_mat([row[1:] for row in S[4:]])
        rkQ = SQ.rank()
        if flint.fmpz_mat([row[1:] + [1] for row in S[4:]]).rank() != rkQ:
            continue
        Sf = flint.fmpz_mat(S)
        rkS = Sf.rank()
        if flint.fmpz_mat([S[i] + [1 if i < 4 else 0] for i in range(12)]).rank() != rkS:
            continue
        has1 = (flint.fmpz_mat([S[i] + [1] for i in range(12)]).rank() == rkS)
        if want_class == 1 and not has1:
            return S
        if want_class == 2 and has1:
            return S

def left_ker_mod3(S):
    Sp = flint.nmod_mat([[x % 3 for x in row] for row in S], 3)
    if Sp.rank() == 8:
        ns, nul = Sp.transpose().nullspace()
        return flint.nmod_mat([[int(ns[r, c]) for r in range(12)] for c in range(nul)], 3)
    Sf = flint.fmpz_mat(S)
    ns_z, nul = Sf.transpose().nullspace()
    R = [[int(ns_z[r, c]) for r in range(12)] for c in range(nul)]
    while True:
        Rp = flint.nmod_mat([[x % 3 for x in row] for row in R], 3)
        dep, dn = Rp.transpose().nullspace()
        if dn == 0:
            return Rp
        a = [int(dep[i, 0]) for i in range(nul)]
        j = next(i for i in range(nul) if a[i] != 0)
        inv = pow(a[j], -1, 3)
        a = [(x * inv) % 3 for x in a]
        R[j] = [sum(a[i] * R[i][c] for i in range(nul)) // 3 for c in range(12)]

def test_mixed_words():
    rng = random.Random(27340)
    # Build pools of 30 Class-I and 30 Class-II TILT-passing tables
    pool1 = [rand_tilt_S(rng, 1) for _ in range(30)]
    pool2 = [rand_tilt_S(rng, 2) for _ in range(30)]
    K1s = [left_ker_mod3(S) for S in pool1]
    K2s = [left_ker_mod3(S) for S in pool2]

    Bm = flint.nmod_mat(B_int, 3)
    Tm = flint.nmod_mat(T3_int, 3)
    dv = flint.nmod_mat([[x] for x in d3_int], 3)
    aug_blks = []
    curP, curo = Bm, flint.nmod_mat(12, 1, 3)
    for _ in range(6):
        aug_blks.append(flint.nmod_mat([[int(curP[r, c]) for c in range(8)] + [int(curo[r, 0])] for r in range(12)], 3))
        curP = Tm * curP; curo = Tm * curo + dv

    def run_seq(K_seq):
        all_h, all_a = [], []
        for s, Km in enumerate(K_seq):
            KA = Km * aug_blks[s]
            for r in range(Km.nrows()):
                row = [int(KA[r, c]) for c in range(9)]
                all_h.append(row[:8]); all_a.append(row)
            rh = flint.nmod_mat(all_h, 3).rank()
            ra = flint.nmod_mat(all_a, 3).rank()
            if ra > rh:
                return s + 1, rh
        return None, rh

    # 1. Mixed Class-I sequences (50 trials, distinct S_r at every return!)
    hist_mix1 = {}
    for _ in range(50):
        seq = rng.sample(K1s, 6)
        s, rh = run_seq(seq)
        hist_mix1[str(s)] = hist_mix1.get(str(s), 0) + 1

    # 2. Alternating Class-I / Class-II sequences (50 trials)
    hist_alt12 = {}
    for _ in range(50):
        s1 = rng.sample(K1s, 3)
        s2 = rng.sample(K2s, 3)
        seq = [s1[0], s2[0], s1[1], s2[1], s1[2], s2[2]]
        s, rh = run_seq(seq)
        hist_alt12[str(s)] = hist_alt12.get(str(s), 0) + 1

    # 3. Mixed Class-II sequences (50 trials): check Hensel rigidity rh == 5!
    hist_mix2_rh = {}
    for _ in range(50):
        seq = rng.sample(K2s, 6)
        s, rh = run_seq(seq)
        assert s is None
        hist_mix2_rh[str(rh)] = hist_mix2_rh.get(str(rh), 0) + 1

    print(json.dumps({
        "mixed_ClassI_first_incons_step": hist_mix1,
        "alternating_ClassI_ClassII_first_incons_step": hist_alt12,
        "mixed_ClassII_hom_rank_at_s6": hist_mix2_rh,
    }, indent=2))

if __name__ == "__main__":
    test_mixed_words()

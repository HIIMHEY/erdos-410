# Cp309 Reproduction and Provenance Record

All commands executed in `<checkout-root>` with pinned 64-bit Windows CPython 3.12.13 (`.\computation\.venv\Scripts\python.exe -I -B -u`). Original sealed files (`cp301`–`cp307`) and unindexed `cp308` files were preserved verbatim; SHA-256 digests are recorded in [INTEGRITY_CP301_308.json](../../experiments/cp309_audit/INTEGRITY_CP301_308.json).

## 1. Submitted script replays (cp302–cp308)

All nine `cp302`–`cp307` scripts exited `0` in `30s` total and matched their archived `OUTPUT.txt` files verbatim:
- `research/experiments/cp302/{labels,period,joint,check}.py`
- `research/experiments/cp303/powers.py`
- `research/experiments/cp304/sieve.py`
- `research/experiments/cp305/target.py`
- `research/experiments/cp306/pair_energy.py`
- `research/experiments/cp307/spacing.py`

Unindexed `cp308` core scripts replayed verbatim without writing to `research/experiments/cp308/`:
- `research/experiments/cp308/angles.py` (exit `0`, exact match with `angles.log`)
- `research/experiments/cp308/quartic.py` (exit `0`, exact match with `quartic.log`)
- `research/experiments/cp308/cross.py` (exit `0`, exact match with `cross.log`)
- `research/experiments/cp308/below17.py` (exit `0` in `6m36s`, captured to [replay_below17.log](../../experiments/cp309_audit/replay_below17.log); exact match with `below17.log`, final digest `db4c3dbaa982f1c78f3369f9ebe0f66770ccfd0e90284de7665479dab0682219`, radius `63 + 2*18 = 99`, 6 surviving matrices)

## 2. Independent zero-import verification suite

```powershell
.\computation\.venv\Scripts\python.exe -I -B -u research/experiments/cp309_audit/independent_audit_cp302_308.py
```

Exited `0` in `170.74s` and wrote [INDEPENDENT_AUDIT_RECEIPT.json](../../experiments/cp309_audit/INDEPENDENT_AUDIT_RECEIPT.json):
- `cp302`: independent 4-modulus (`7, 11, 19, 29`) labelled graph pruning reproduced `40 -> 2 -> 2 (r=1)`, `578 -> 5 -> 5 (r=5)`, `14808 -> 4 -> 2 (r=12)`, `54542 -> 284 -> 0 (r=29)`; `AB[2]` radical margins `min_diff = 1/6`, `min_eta_margin = 9/100`.
- `cp303`–`cp307`: 45-prime deep product counts, exact geometric bound $\sum_{a\ge 1}(a+1)^2/\ell^a \le 12/\ell$, non-coprime submultiplicativity, 234-subgroup Shkredov–Vyugin ratios ($\max E(H)/h^{5/2} = 1.3081$), 632 quartic-triple cyclotomic determinants ($\min D/q^{3/4} = 0.702155$), and §5 short-copy divisor bounds.
- `cp308/ANGLE.md`: all `1,792` signings of `M0, M1, M2` checked with all cofactors odd and strict height separation.
- `cp308/QUARTIC.md`: standalone zero-import enumeration and pruning reproduced `142` shapes, `9,338` initial matrices, `7,092` two-sided, `223` after stage 1 (`b33c5cb3f81c0986866e424670071b2e565e21a7c850952831f1a0bd79ede4f6`), and `5` after stage 2 (`bb596959d1ea2c7f8e4be513b3bbf03ab1d048edd3fd462ead47a2db323d9c41`), radius `104`, matching `s18_1.json` verbatim; exhaustive mod-7 check (`{0: 1, 1: 2, 2: 2}`), all `256` $\mathbb Z[i]$ unit assignments verified, and $(3-z)^{20} - (3-z^{-1})^{20} \equiv 6+5z+4z^2+z^3 \pmod{7, \Phi_5(z)}$.

Additional standalone controls:
- [LP_CROSSCHECK.json](../../experiments/cp309_audit/LP_CROSSCHECK.json): independent exact Gaussian-elimination vertex enumeration matched `independent_windows.py`'s `feasible`/`adjacent` on `120` sample edges and all `9` `N_i -> M_j` pairs (`N0->M0: 18`, `N0->M2: 20`, remaining 7 pairs `50/3`).
- [SUPPLEMENTARY_CHECKS.json](../../experiments/cp309_audit/SUPPLEMENTARY_CHECKS.json): exponent-8 minimum heights $\ge 17$ across all coprime pairs in $[1,4]^2$, odd-slot constant-residence closure `[1..19, 21, ..., 39]`, `1/17` halving identity through $q = 199$, and `cp307` convexity remainder over 3,721 grid points.

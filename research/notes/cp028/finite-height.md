# A finite proof of the lag-height obstruction and an attempted bound for real growth

Codex cp028. This argument extracts a finite inequality from cp027. It applies to gains over a lag that can grow with the length of the observed segment. The mathematical conclusions here are paper results.

Let a_j be a σ orbit from any start above one. For integers T≥2 and ℓ≥1 take R_j=a_(j+ℓ)/a_j=u_j/v_j in lowest terms, h_j=log u_j, 0≤j<T. If ℓ=o(T) then the mean h_j tends to infinity uniformly over the starting integers, in the sequential sense for every such choice of T and ℓ. For each *fixed* ℓ and any subsequence on which log a_(T+ℓ)=O(T), the mean log denominator therefore tends to infinity: sum log R_j is a difference of ℓ terminal and ℓ initial log heights, hence O_ℓ(T). For moving ℓ we do not deduce this last conclusion.

## Why the same local bound applies at every lag

For x=a_j, y=a_(j+ℓ), r=y/x we have A(y)/A(x)=R_(j+1)/R_j. At each p|num(r)den(r) the exponent change is v_p(r). The fixed-pair proof in cp027/rational-abundancy.md used only these two rational data. Therefore if h_j and h_(j+1) are at most B, every exponent that changes between the endpoints, at either endpoint, is bounded by a finite K(B), uniformly in ℓ. Indeed both gains then belong to a finite list. For each realized pair, the S-unit argument bounds the exponents of all changed primes; take a maximum adding the known changes. All changed prime labels are at most exp B.

Put F_B(m)=Σ_{p≤exp B}min(v_p(m),K(B)) log p and M(B)=K(B)Σ_{p≤exp B}log p. Both are independent of the observed segment. On every good pair as above we have F_B(y)−F_B(x)=log R_j. On all pairs, |F_B(y)−F_B(x)|≤min(M(B),2h_j). The second bound uses the Lipschitz property of truncation on integers and Σ |v_p(r)|log p=log(u_j v_j).

## Finite accounting

Suppose Σ h_j≤CT along a sequence with T→∞ and ℓ/T→0, increasing C to at least one. Take B₀=8C. At most T/8 gains exceed B₀. For each B≥B₀ at least T/2 indices j<T−1 have h_j≤B₀ and h_(j+1)≤B once T≥4. These good pairs have log R_j≥δ=log(1+exp(−B₀)), since u_j>v_j and v_j≤exp B₀. Other good pairs have positive gain. Thus their total contribution to Σ(F_B(a_(j+ℓ))−F_B(a_j)) is at least δT/2.

For D>B, indices having either height greater than D cost at most 2M(B)CT/D in absolute value. At other bad pairs the cost is at most twice the sum of their two heights lying in (B,D]: when only the second is in the band, it is greater than the first. Each height appears at most twice. Since the sum of potential differences over 0≤j<T−1 is at most ℓ M(B) by cancellation of common indices, we obtain

    δT/2 ≤ ℓ M(B) + 2 M(B) C T/D + 4 Σ_{B<h_j≤D} h_j.

Choose D>B so that 2M(B)C/D≤δ/8. For sufficiently large T the first term is at most δT/8. Every such band therefore contributes at least δT/16. Use B₀ as the first lower cutoff, with each successive D the next B. Choose a fixed number of bands greater than 16 C/δ. All their thresholds and potentials are fixed before the limit, so summing contradicts the original height budget. No effective bound on the S-unit exponent cutoff has been established here.

## Attempt to replace the height budget with the actual counterexample budget

Bounded mean log R at fixed lag only bounds u/v. The band cost in the inequality is the negative variation of a truncated prime valuation potential, which can change by log(uv). The inequality does not permit substituting log(u/v) there. A second approach was to omit the exponent cap and use all logarithmic mass at primes ≤Z. A singleton odd prime p≤Z then sends its full output p+1 into the same cut, since every prime factor is ≤p. But high powers with small base can export almost all their mass across that cut, and unrelated large primes can return mass to it. For instance if 2^E−1 has no factor ≤Z (choose an arbitrarily large prime index E greater than Z), the entire binary source 2^(E−1) leaves, with true log gain less than log 2. On its input the uncapped potential falls by (E−1)log 2. This example uses an actual σ step. Its initial log height pays for this *one* transfer. A bound on how often such a transfer can be replenished along one fixed σ orbit is still missing. The certified lag measurements and the finite-numerator stationarity results in the other notes do not provide that estimate.

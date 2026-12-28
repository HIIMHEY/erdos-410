# Two size obstructions after the cp268 audit

Solo solver paper results, independent review pending. No formal submission. We use inclusive sigma and full merged exponents throughout. The hypotheses on consecutive dates matter. See [cp239 Q1](../cp239_draft/QUADRATIC.md), [cp243 POWERS](../cp243/POWERS.md) and [the independent audit of cp267](../cp268/AUDIT_266_267.md).

## 1. A width estimate that rules out the advertised diffuse benchmark

Consider a step from quadratic primes p to high primes q of exponent d, where d=ℓ−1 for an odd prime ℓ≥5. On a clean window with prime exponents plus one in {3,ℓ} and with 3,ℓ absent, these two blocks match exactly. Indeed a factor of Φ_r with r=3 or ℓ has order r unless it equals r. Its full exponent cannot be r−1 without producing r one step later. Each quadratic input p is 2 modulo 3. Write A for their count and B for the count of the high recipients. All dB copies must come from these rows. Put X=max p for this block, assuming A>0.

For each q at most one of the p<q supplies q. Otherwise the two roots would sum to q−1, impossible mod 3. Its multiplicity is one since F(p)=p²+p+1<(p+1)². Consequently at most B rows have an output above their own prime, and those rows each have just one such copy. Every other row has at least three copies. A triple of copies all larger than Y=(X²+X+1)^{1/3} is impossible. In particular A−B ≤ d π(Y) by charging each nonrising row to one small copy. We can get a bound also when A≤B. Among rows with every copy >Y, each has at most two factors and hence one larger recipient. There are at most B of them. A row with some copy ≤Y can still have at most two copies >Y. The number of such rows is at most d π(Y), and their small copies number at most d π(Y) in total. Thus
\[
         dB \le 2B+3d\,\pi(Y), \qquad A\le B+d\,\pi(Y).
\]
In particular A+B ≪_d X^{2/3}/log X. This is a local estimate and does not need growth or a width bound. Equivalently a large A or B forces a quadratic prime of size ≫_d ((A+B) log(A+B))^{3/2}. The statement extends to any fixed upper and lower exponents on the recipient side, with lower bound >2, when precisely the quadratic sources supply those entire powers. Keeping the small-copy count rather than π(Y) also gives a necessary charge when the upper bound is removed.

Apply at t and t+1 on four consecutive clean dates t through t+3 with all primes ≤X. The first bound controls A_t and B_{t+1}, the second controls A_{t+1} and B_{t+2}, including empty blocks since A=0 iff B=0. Thus W_{t+1} ≪_d X^{2/3}/log X. In the cp267 handoff (local archive) benchmark with P=N^{1+o(1)}, X=P^{4/3}, W≈N/(log N)² (within constant factors), this says W≤N^{8/9+o(1)}, a contradiction. It also rules out a positive proportion of such dates surrounded by clean updates along a zero-slope subsequence with these upper bounds, by the fixed-prime charge. There is no restriction here that the mean output counts equal their proposed values. The combination of the rising injection and the count of available small copies is essential. This argument does not obstruct P much larger than the width to every fixed power.

## 2. The largest high prime and a prime output's second supplier

At the same quadratic-to-high step, for every q one supplier p must exceed 2q. In fact if all supplying primes are ≤2q, two distinct ones cannot be congruent modulo q (their difference is even and has absolute value <2q). Otherwise they are opposite roots and their sum plus 1 is a positive odd multiple kq with k≡2 mod 3. This requires k≥5, impossible since 4q+1<5q. One supplier alone cannot supply q^d by F(2q)<q^4 for q≥3. This proves the assertion without any upper size bound on the whole step.

In a high-to-quadratic step suppose a prime packet q=Φ_ℓ(p) occurs. Its full exponent at the next date is two. Let z be the other high supplier. Then z≡p^j mod q for some 1≤j≤ℓ−1. The representatives p^j are strictly below q. The only prime among them is p itself, already counted once. Thus z=p^j+kq with positive even k since all primes are odd. With the preceding clean date present, p,z≡1 mod 3, so k≡0 mod 3 and z>6q. This uses the full incoming index and is stronger than just z>q in cp243.

## 3. Consequence for the entire square invertible stationary regime of cp267

Use the precise assumptions of [cp267 §1](../cp267/SPLIT_FREE_LEAF_WEIGHT_SPAN.md), including r=1, connected finite shapes, square invertible matrices, ℓ≡5 mod 6 prime, and bounded integer log weights l_i=S u_i. Use [cp263](../cp263/VANDERMONDE_WEIGHT_EXCLUSION.md) and cp260 under the audit restrictions. Let m be the least weight and m_* the least weight whose coordinate axis is absent in the selected torus. We have m_*>m by the no-repetition criterion and dimension obstruction there. We will only need that all labels below m_* have free axes.

By the color invariant type+time mod 2 the component alternates high dates and quadratic dates. On every high date at least one leaf p of its outgoing graph has weight b≥m_*. Indeed if all leaves have lower weights, the restricted splitting gives dim ker S_3^T ≥ V at the next quadratic date. Leaf signatures and one cycle signature give m_3 ≥ V+1. But 2V≥A and m_3 + dim ker S_3^T ≤ A by cp262. These contradict one another. This is the nonempty-phase argument of cp267, with no redefinition of “nonfree”.

Now take such a leaf p, q=Φ_ℓ(p), and the second supplier z. All labels here can be compared on a single fixed window in the actual realizations. Equal weights imply ratios tending to 1, even across different dates, because the component's log gain tends to zero on that window and r=1. The inequalities of §2 therefore give the strict chain of weights
\[
         m < b < d b=l(q) < l(z) < l(y),
\]
where y is a quadratic supplier of z one date before p with y>2z. There are finitely many choices on the recorded window, so one can take a subsequence for y. This excludes **all components with at most four weights**, in particular both proposed three-weight triples, and gives l_max > d m_* for every weight count. Neither the numerical formula for the parent degree nor the delicate real-block kernel invocation in cp267 line 104 is needed.

The B=18 graph from cp267 has a weight-16 leaf output with a weight-16 second supplier. It fails the strict inequality even before imposing the preceding quadratic step. It was a symbolic graph, not a counterexample to this argument. There is no assertion for a general log-share tie without r=1, since a ratio bounded below by 6 need not change the leading log fraction.

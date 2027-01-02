# Iterating the two-anchored-endpoint abundance identity

**Status.** New Solver 8 paper candidate. It removes the binary denominator restriction from the fixed-depth C to LOW chain to C theorem and removes the need to classify the LOW allocations. The quantitative version permits a slowly growing number of dates or outside factors and can retain varying full exponents and background data. It is a partial theorem about exact anchored words. The original Erdős #410 target remains open.

## The exact setup

For a positive integer $n$ put $A(n)=\sigma(n)/n$ and $U_a(q)=(q^a-1)/(q-1)$. Let $M_1,\dots,M_{d+2}>1$, $d\ge1$, with every exact update
\[
 M_{i+1}=k_i\sigma(M_i),\qquad i=1,\dots,d+1,\quad k_i\in\mathbb Z_{\ge1}.
\]
At dates $1,\dots,d$, write $M_i=b_i\prod_j p_{ij}^{e_{ij}}$. At date $d+1$, write $M_{d+1}=b_{d+1}r^{c-1}\prod_j p_{d+1,j}^{e_{d+1,j}}$. All block factorizations are unitary. Here $q,r$ are prime bases, $a,c\ge1$, and the exponents $e_{ij}\ge1$ are full. Assume the two exact endpoint anchors
\[
 M_1=b_1\left(\frac{U_a(q)}{\delta_0}\right)^{E_0},\qquad
 M_{d+2}=b_{d+2}\left(\frac{U_c(r)}{\delta_1}\right)^{E_1},
 \qquad E_0,E_1,\delta_0,\delta_1\in\mathbb Z_{\ge1}.
\]
In particular $P_0=U_a(q)/\delta_0$ is the product of all the initial LOW primes with positive multiplicities $g_j$, and their full exponents at date 1 are $E_0g_j$. A core-shared C exit for squares has $E_0=2$ and all $g_j=1$. The same observation applies to the final C exit, with $E_1=2$. Arbitrary internal routing is allowed. If the word has a preceding $M_0$ with $M_1=k_0\sigma(M_0)$, strict increase bounds $M_0$ by $M_1$. The proof below needs only the first anchor, not the other packet identities at that prior exit.

Let $\mathcal I$ be the list of all dated factors $(p_{ij},e_{ij})$ at source dates $1,\dots,d+1$. A prime repeated on different dates contributes one factor for each date. Put $m=|\mathcal I|\ge1$ and $R_*=\max_{\mathcal I} e_{ij}$. Choose one occurrence of an initial prime $R$ with initial multiplicity $g$, and put
\[
 D_0=(q-1)\delta_0\prod_{j:p_{1j}\ne R} p_{1j}^{g_j}.
\]
The marked abundance will never be divided out. Assume
\[
 D_0 R^{g-1}\ge E_0
\]
and either $E_0 g\ge2$ or $D_0>1$. For the usual two-square C exit this condition is automatic, since the other prime is at least 2. In particular it does not require $\delta_0(q-1)>1$.

## Exact identity and strict nonvanishing

Put $u=1-q^{-a}$, $v=1-r^{-c}$, $K_0=\prod_{i=1}^{d+1} k_i$ and $K_1=\prod_{i=1}^{d+1} A(b_i)$. The exact positive rational coefficient is
\[
 C_0=\frac{b_{d+2}}{b_1K_0K_1}
 \frac{((q-1)\delta_0)^{E_0}}{((r-1)\delta_1)^{E_1}}\frac{r-1}{r}.
\]
Taking the ratio $M_{d+2}/M_1$ from the two anchored endpoints and from the complete abundance product gives
\[
 \Lambda_0=C_0 r^{E_1 c}q^{-E_0 a}
   =u^{E_0}v^{1-E_1}\prod_{(p,e)\in\mathcal I}A(p^e).
 \tag{1}
\]
This uses $A(r^{c-1})=r v/(r-1)$ at the last source. Every other complete core abundance, multiplier and endpoint correction appears explicitly.

For any subset of dated occurrences $J$ omitting the marked factor, write
\[
 C_J=C_0\prod_{(p,e)\in J}A(p^e)^{-1},\qquad
 \lambda_J=\log(C_J r^{E_1 c}q^{-E_0 a}).
\]
The initial anchor gives $u^{-1}=1+1/(D_0R^g)$. Since $D_0R^{g-1}\ge E_0$, the binomial terms in $(1+1/(D_0R^g))^{E_0}$ are at most the corresponding terms of $1+1/R+\cdots+1/R^{E_0}$. For $E_0\ge2$ the quadratic coefficient is strictly less. For $E_0=1$ the assumed higher power or $D_0>1$ gives strict inequality. Thus
\[
 u^{E_0} A(R^{E_0g})>1 .
\]
The factor $v^{1-E_1}$ is at least one, and all unremoved abundances are at least one. Consequently every $\lambda_J$ is strictly positive, including when only the marked factor remains. Moreover
\[
 0<\lambda_J
 \le 2\sum_{(p,e)\notin J}\frac1p+2(E_1-1)e^{-c\log r}.
 \tag{2}
\]
For (2), $\log u<0$, $\log A(p^e)\le 1/(p-1)\le2/p$, and $-\log(1-r^{-c})\le2r^{-c}$.

## A quantitative bound

Use absolute logarithmic Weil height, so $h(x/y)=\log\max(|x|,|y|)$ for a reduced rational. Define
\[
 \begin{split}
 K&=2^{38}\log q\log r,\qquad
 L=\log\!\left(e\,\max(3,E_0 a,E_1 c)\right),\\
 H_0&=1+h(C_0),\qquad
 \rho=1+R_*\bigl(KL+\log(4m)+1\bigr),\\
 P&=KL H_0\rho^{m-1},\qquad M=\max(m,E_1).
 \end{split}
\]
**Claim.**
\[
 \min(\log R,c\log r)\ \le\ P+\log(4M).
 \tag{3}
\]

For any $J$, the rational height product inequality and $A(p^e)\le2$ give
\[
 1+h(C_J)\le \tau_J
   :=H_0+\sum_{(p,e)\in J}(e\log p+\log2).
 \tag{4}
\]
Matveev II, Corollary 2.3, printed p. 1219, applies to the nonzero real logarithmic form with arguments $q,r,C_J$ and coefficients $-E_0a,E_1c,1$. The field degree is one and its real-field parameter is one. Its admissibility rule (2.4) allows $A_1=\log q$, $A_2=\log r$, $A_3=1+h(C_J)$. Inequality (2.6) gives $C_1(3)\le2^{6\cdot3+20}$, and the allowed replacement $B^*=\max|b_i|$ is at most $\max(3,E_0a,E_1c)$. No independence assumption is used. When $C_J=1$, use argument 2 with coefficient zero and the same admissible height. Thus
\[
 \lambda_J>\exp(-KL\tau_J).
 \tag{5}
\]
The entire varying rational coefficient is one logarithm. Its prime factors need not lie in any prescribed finite set. [Matveev II, equations (2.4), (2.6), Corollary 2.3](https://www.mathnet.ru/links/11696330cc866d273c92c771a63da235/im314_eng.pdf#page=1)

Suppose (3) fails. Start with $J=\varnothing$. Whenever $|J|=j$ and $\tau_J\le H_0\rho^j$, one has $c\log r>KL\tau_J+\log(4E_1)$, so the final correction in (2) costs at most half the lower bound in (5). If all remaining labels satisfied $\log p>KL\tau_J+\log(4m)$, their aggregate contribution in (2) would cost at most the other half. Hence some remaining occurrence satisfies
\[
 \log p\le KL\tau_J+\log(4m).
\]
It is not the marked factor because $\log R>P+\log(4M)$. Adding it to $J$ yields, by (4) and $\tau_J\ge1$,
\[
 \tau_{J\cup\{(p,e)\}}\le
 \tau_J+R_*(KL\tau_J+\log(4m))+\log2
 \le \rho\tau_J.
\]
After $m-1$ removals, the same argument says that the sole remaining, marked factor can be removed. This contradiction proves (3). The induction includes $m=1$ with no preliminary removals. It also handles bounded outside labels because no divergence assumption is imposed on a label selected for removal.

## Consequences and count range

Take complete core backgrounds and multipliers in fixed finite lists, $q,r$ in one fixed finite set of primes, and $E_0=E_1=2$. Let the initial and final LOW anchors have one copy of each outside prime in their respective core packets, with at least two initial outside primes. The endpoint coefficients $\delta_0,\delta_1$ in actual C exits are bounded by the complete LOW cores. All the outside exponents at intervening source dates may differ. From the exact initial anchor,
\[
 \log R\ge\frac{a\log q-\log((q-1)\delta_0)-\log 2}{m}
\]
if $R$ is the largest initial outside label. Good cases with bounded $a$ have bounded initial $M_1$ immediately. For unbounded $a$ all the LOW source dates must have an outside label, since they exceed the bounded backgrounds. In particular $d\le m$ eventually. The explicit coefficient then has $h(C_0)=O(m+1)$ uniformly, even when the length changes. Taking logs in (1), using $0<\lambda_\varnothing=O(m+1)$ from (2), gives
\[
 c\log r=a\log q+O(m+1).
\]
The dependence of these constants is just on the stated fixed data. It is crucial that the factor $K_1$ counts every complete core at its source date. One cannot omit a changing core in an intermediate state and still assign a fixed or $O(m)$ height to $C_0$.

If $R_*$ is uniformly bounded and, for some fixed $\varepsilon>0$,
\[
 m\le (1-\varepsilon)\frac{\log a}{\log\log a},
 \tag{6}
\]
the logarithm of the right side of (3) is at most $(1-\varepsilon/2)\log a$ for all sufficiently large $a$. Indeed $L=\log a+O(1)$, $\log\rho=\log\log a+O(1)$, and $\log H_0=O(\log(m+1))$. Its left side is $\gg a/m=a^{1-o(1)}$, a contradiction. More generally, with the same plain endpoint anchors and backgrounds, if $R_*\le(\log a)^D$ for a fixed $D\ge0$, replace the right side of (6) by
\[
 \frac{1-\varepsilon}{1+D}\frac{\log a}{\log\log a}.
\]
The proof now uses $\log\rho\le(1+D)\log\log a+O(1)$. A slowly increasing date count, total outside width, or full exponent bound is therefore genuinely allowed before the limit.

In particular every fixed-depth C to LOW chain to C to LOW sector with the original two outside squares and bounded backgrounds/multipliers is finite, now including binary $\delta_0=1$ and all bounded label cases. The initial clock is uniformly bounded for any fixed word data. Then $M_1$ is bounded, the optional $M_0$ is smaller, and the fixed finite number of finite-alphabet updates bounds the entire word. No internal exact packet specification is needed, and no monic, quartic, Pell, or Yu step enters this proof. The same proof allows any fixed finite count of outside squared factors over all relevant dates, with the endpoint repunit supplying one copy of each LOW label. It also allows differing exponent bounds at intervening dates. In variants with growing $E_0,E_1$ or richer endpoint multiplicities, (3) remains valid with its explicit parameters and positivity condition. Bounds on $m$ then require corresponding estimates on the endpoint scales, $R_*$, and $\log C_0$. A varying coefficient in (1) is paid for by $h(C_0)$, so the inequality itself makes no fixed-background assumption.

## Remaining original-orbit obligation

The two endpoint identities, including all copies and the specified power alignment, are substantive. They are available in the indicated C returns and are not consequences of bounded mean $\log(a_t)$ on a fixed orbit. A mixed exit can contain a free label of independent scale, and a cofactor omitted from $C_0$ can have logarithmic height of order the full clock. Neither issue is addressed by stripping. The induction also pays essentially a factor $\log a$ for each new abundance factor, so its displayed estimate is insufficient when the total number of relevant dated factors is much larger than (6). Even keeping every exponent at 2 does not remove that count restriction. It is a finite-word obstruction, with a range of growing complexities, rather than a fresh-gain lower bound or a fixed-seed disproof.

The method starts from Solver 7's exact abundance identity and single thin-branch normalization. Its new step is retaining one marked factor as a common strict witness through an arbitrary sequence of removals, together with the quantitative count. Authorship of the antecedent identity and the original two-normalization proof remains with the Solver 7 contributors. Repository search found that antecedent and related uses of a second normalization. No claim of literature novelty is made. [cp116 longer original proof](../../canonical/noether/CORE_SHARED_BOUNDED_LOW_CHAIN_FINITE.md) · [cp116 quartic shortcut](../../canonical/noether/QUARTIC_PREIMAGE_INFLOW_AND_DIRECT_T_MAPS.md)


## Finite replay

Run the command from this directory using Python 3.12 or later with the standard library.

```powershell
& 'python' -I -B verify_abundance_stripping.py
```

The run exited zero on Python 3.12.14 under Windows 11. It checks 7,246 coefficient-wise positivity cases and four exact anchored words, covering unequal endpoint exponents, equal bases, a binary $D=1$ exit, and the negative singleton when the marked positivity hypothesis is removed. Every displayed update in a word is recomputed by direct divisor summation. The arithmetic replay supports the exact identities and scope. It is not formal verification of the Matveev argument. [Driver](verify_abundance_stripping.py) · [Output](abundance-regression.json)


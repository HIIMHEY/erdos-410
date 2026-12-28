# Cp243. A cost for unequal output sizes when the number of copies varies

Unconditional solo paper proof. There is no bound on width, exponents or sizes. This is the normalized dispersion computation of [cp238 §6](../../../paper/cp238/spacing.tex) with changing numbers of entries, a moving comparison state, and a charge for each change in multiplicity. The charge is defined at the current date.

## 1. The inequality

Use consecutive dates $t=0,\ldots,N$ of any actual orbit. At a source $p_i^{e_i}$ put $x_i=\log p_i$, $g_i=\log(U_{e_i}(p_i)/p_i^{e_i})$ and $n_i=\Omega(U_{e_i}(p_i))$ with $U_e=1+\cdots+X^e$. Every $n_i$ is positive. The row consists of $n_i$ output copies, of log sizes $y_{ij}$. They include each factor with its true multiplicity. Then
\[
     \sum_j y_{ij}=e_i x_i+g_i,\quad
     s_t=\Omega(a_t)=\sum_i e_i,\quad s_{t+1}=\sum_i n_i .
\]
Write $X_t$ for the list with $e_i$ copies of $x_i$, so $X_{t+1}$ is the concatenation of the output lists. For any nonempty list $X$ define
\[
  G(X)=\frac1{|X|}\sum_{u,v}|X_u-X_v|,
       \qquad 0\le G(X_t)\le 2L_t .
\]
Let $Z_t$ consist of $n_i$ copies of $e_i x_i/n_i$ in each row. It gives that row exactly its starting log mass, divided equally among the outgoing copies. Put
\[
 C_t=(G(X_t)-G(Z_t))_+,\qquad
 D_t=\sum_i\sum_{j,k}|y_{ij}-y_{ik}|.
\]
Then
\[
 \boxed{\displaystyle\sum_{t<N}\frac{D_t}{s_{t+1}}\le
              4L_N+\sum_{t<N} C_t.}                                      \tag{1}
\]
In particular the mean over dates of the fraction of output copies satisfying
$|\log q-(e_i/n_i)\log p_i|\ge\eta$ is bounded by
\[
                      \frac{5L_N+\sum C_t}{N\eta}.                       \tag{2}
\]
These are copy counts, with each date weighted equally. An unrestricted change of sampling to log mass is unjustified.

Indeed averaging the $y$ within rows removes the entire within-row contribution $D_t/s_{t+1}$ to $G$, with all cross-row contributions nonincreasing by convexity. The averaged list is within $\sum_i g_i$ of $Z_t$ in the 1-norm. The functional $G$ on fixed-length lists is $2$-Lipschitz for this norm. Thus
\[
 \frac{D_t}{s_{t+1}}\le
     G(X_{t+1})-G(X_t)+C_t+2\sum_i g_i .
\]
Sum and telescope, using $\sum g_i=L_{t+1}-L_t$. Also $\sum_{ij}|y_{ij}-e_i x_i/n_i|\le D_t+\sum_i g_i$ by comparison with the actual row averages. This proves (2).

There is a simpler upper bound with one charge per discrepancy,
\[
                 C_t\le 4\sum_i |n_i-e_i|(x_i+L_t/s_t).                \tag{3}
\]
Replace the multiplicities $e_i$ of $x_i$ by $n_i$ to obtain a list $W$. Pair the $\min(n_i,e_i)$ identical copies at each index. In the ordered double sum defining $G(X_t)$ discard every pair involving a deleted position, at cost at most $2\sum_{e_i>n_i}(e_i-n_i)(x_i+L_t/s_t)$. On the common sublist changing the normalization from $1/s_t$ to $1/s_{t+1}$ can decrease the sum only if $s_{t+1}>s_t$, by at most $2(s_{t+1}-s_t)L_t/s_t$. The new cross terms are nonnegative. Finally $\|W-Z_t\|_1=\sum |e_i-n_i|x_i$. Combining the estimates proves (3).

## 2. Meaning for zero slope

In a band of residence $N$ and log height at most $2H$, if $N/H\to\infty$ and $\sum C_t=o(N)$ then for every fixed $\eta>0$ almost every output copy in the above sampling satisfies
\[
                    e^{-\eta}< q / p_i^{e_i/n_i}< e^\eta .
\]
A moving tolerance is valid if $\eta\to0$ sufficiently slowly in (2). This is an absolute ratio, stronger than a statement comparing only the leading logarithms. In the special case $n_i=e_i$ row by row, $C_t=0$ exactly and the ratio is $q/p_i$. No bound on the common $s_t$ is needed even if it grows across the bands. Compare [cp235 ESCAPE](../cp235/ESCAPE.md), which bounded lengths by a power of log height depending on a fixed slot count, and [cp239 S1](../cp239_draft/SPACING.md), which needed a separate bound on the dispersion cost.

The loss $C_t$ can be large. Formally take two inputs of log sizes $u,3u$ with exponents $2,2$ and split into $1,3$ copies respectively. Then $G(X_t)=4u$ and $G(Z_t)=0$ while the total number of copies is unchanged. This is a counterexample to cancellation by total copy count in the comparison lists, without an assertion of actual primality. In particular the zero-slope hypothesis alone has not been shown to imply $\sum C_t=o(N)$.

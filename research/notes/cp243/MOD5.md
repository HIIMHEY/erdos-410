# Cp243. A modulo five contradiction to the count equilibrium

Solo paper argument, audit pending. This strengthens [TWO_SCALES](TWO_SCALES.md) decisively. Its hypotheses cannot all hold. The concentration calculation there is a diagnostic for the real size and count equations with the residue information weakened. It does not describe a surviving actual regime.

## 1. Main inequality

Use $A,B,W$ and good dates as in TWO_SCALES, including the four clean dates $t-1$ through $t+2$. Let
\[
 h_t=\mathbf 1_{\rm bad}\big(1+(\log(W_t/W_{t+1}))_+\big).
\]
On good dates let $v_t=(V_2+V_4)/W_t$ count rows whose output packet is a prime. Use zero on bad dates. With $C_t$ as in [SPREAD](SPREAD.md), there is an absolute constant such that
\[
     \boxed{\displaystyle N\ll 1+L_N+\sum_{t<N}(h_t+v_t+C_t).}      \tag{1}
\]
No bound is imposed on the width. Unlike the indicator in [CAPACITY](CAPACITY.md), this estimate permits every row to change count at every update. It proves an exponential lower rate under control of the three charges. For instance if on prefixes the sum of the charges is $o(N)$ then $\liminf L_N/N>0$.

## 2. A fixed positive cost of a good update

Use unprimed and primed counts at $t,t+1$ and the variables in TWO_SCALES §2. The input primes at exponent two are one modulo five and the output primes at exponent four are different from one modulo five. Consequently each quadratic packet is three modulo five. Its two-factor case must have residues two and four, in either order. Its three-factor case with all factors two or four modulo five must have all three equal to two modulo five. Indeed the number $j$ of factors four gives product $2^{3+j}$, congruent to three only for $j=0$ among $0,1,2,3$.

By [CAPACITY §2](CAPACITY.md) the nonfailing copies of the two-factor rows land at distinct quartic targets. Here a failure for such a row means $|\log(q/p)|\ge1/200$. Let $F_2$ count these failed copies. Define the nonnegative integer $D=B'-2U+F_2$. It counts the quartic targets without a nonfailing two-factor copy. In particular the number of quartic targets three modulo five is at most $D$.

At least $U-F_2$ quartic targets are four modulo five, from the nonfailing copies alone. In total $U$ copies of residue four come from two-factor rows. No prime packet of a quadratic supplies such a copy. At most $4E_2$ copies come from rows with at least four factors. Any three-factor row sending to residue four must also send to residue three. There are at most $4D$ copies available at residue three, and each such row can supply at most two copies of residue four. Thus
\[
 4(U-F_2)\le U+4E_2+8D,\qquad
 B'\le 2U+D\ll F_2+E_2+D .                                         \tag{2}
\]
All copies are counted, including repetitions. The estimate uses only the full counts at the receiving date.

Substituting into the exact count formula from TWO_SCALES gives
\[
 W'-W=D/6+E_2/3+E_4/2-F_2/6-2V_2/3-V_4.
\]
Consequently, for absolute positive $c,K$,
\[
           W'-W\ge c B'-K(F_2+V_2+V_4).                            \tag{3}
\]
Only quadratic rows of output count two need a size test. All other rows may split into unrelated scales.

## 3. Telescoping

The elementary bound $\log(W'/W)\ge (W'-W)/W'$ and the lower bound $W'\gg W$ on good dates give
\[
 c B'/W'\le\log(W'/W)+K'(F_2/W'+v_t).
\]
At bad dates the same inequality holds with the error replaced by $K'h_t$. Summing gives
\[
     \sum_{t<N} B_{t+1}/W_{t+1}\ll
          1+L_N+\sum_{t<N}(h_t+v_t+C_t)
\]
by SPREAD and the comparability of $W'$ and $s_{t+1}$. On a good step $A\le4B'$ since every quadratic source sends a nonempty row. When $W'\le2W$ this gives $1=A/W+3B/(2W)\le8B'/W'+3B/(2W)$. Dates with $W'>2W$ are bounded in count by the sum of the positive log jumps divided by $\log2$. That sum is the net log jump plus the total negative log jumps, already bounded by (3) and the definition of $h_t$. The two endpoint terms cost at most a constant in the shifted fractions. These estimates give (1).

## 4. Scope and a necessary check

If $F_2/W'$ is charged directly in (3), no estimate of $C_t$ is required. A row of output count two can send two different primes of residues two and four, so reducing modulo five only after multiplying all rows would lose the obstruction. In the [twenty-role control](../cp159/COVERS.md), the two-factor inputs can send many copies to one receiver. Some of these copies must then violate the nearby test. Both the integer size and the congruence are needed. The clean exponent restriction and positive densities of prime packets remain serious escape routes. This is distinct from [cp063](../cp063/clean-bands.md), whose inequality charges the total gain in a clean band.

# Testing a Pell construction for odd-square divisor-sum chains

7 December 2026, Singapore. Solver6 extension, independently derived after cp102. The new work tests an actual-state construction beyond the fast rough-clock estimate. It proves finiteness for two types of rational template and certifies two actual three-state words. It does not supply an infinite fixed-seed word.

## The needed two-square step

A tail with every occupied clock at least polynomially rough eventually consists of odd squares. All clocks are then odd, all full exponents are even, and order in the complete packets excludes small primes in the successor. Write
$$
U_D(X)=1+X+\cdots+X^{D-1}.
$$
If $P,Q$ are distinct primes with full clocks $D,E$, the actual divisor sum of $P^{D-1}Q^{E-1}$ is $U_D(P)U_E(Q)$. For that successor to be square, the two complete packets must have identical squarefree kernels. This permits exact Pell type constructions at clock 3, but the following checks restrict how one can parametrize them.

## Affine parametrizations at fixed odd clocks

Fix pairwise distinct rational affine forms $A_i(X)=a_iX+b_i$ of positive slope and odd integers $D_i\ge3$. The polynomial $\prod_i U_{D_i}(A_i(X))$ is squarefree. To see this, expand each complete packet into $\Phi_d(A_i(X))$ for $d\mid D_i,\ d>1$. Each factor is irreducible over $\mathbb Q$ because $\Phi_d$ is irreducible and the affine change is invertible over $\mathbb Q$. If two such factors share a root, the factors are equal up to scale, so the induced rational affine map of positive slope sends one complete primitive root set to the other. For degree at least three, the images of three points determine the unit circle: its centre must be zero and its radius one, so the affine map is the identity. For degree two the only odd index is 3, and the two imaginary parts $\pm\sqrt3/2$ force slope one and equal centres force translation zero. Thus the indices and affine forms would be identical. This is excluded across distinct bases, and a single packet has distinct divisor indices.

Consequently there are only finitely many positive integer parameters giving a square packet product whenever its degree is at least four, by Siegel's theorem. A fixed nonzero rational multiplier on the product has the same finiteness conclusion. With exactly one factor at clock 3 and no added multiplier, $U_3(P)=P^2+P+1$ lies strictly between $P^2$ and $(P+1)^2$. A fixed nonsquare multiplier in that degree-two case instead leads to a Pell equation, tested below. The finiteness conclusion addresses a fixed tuple of affine forms with fixed clocks and whose bases give coprime blocks. It applies even if the prime-value part is granted. [Siegel's original hyperelliptic finiteness paper](https://doi.org/10.1112/jlms/s1-1.2.66) · [Mason, exact hyperelliptic statement](https://doi.org/10.1017/S0305004100060497)

## A single rational partner at higher clocks

Let $3\le D\le E$ be fixed odd integers with $E\ge5$. Let $Q(X)\in\mathbb Q(X)$ be nonconstant and distinct from $X$. There are only finitely many positive integers $x$ with $Q(x)$ a positive integer and $U_D(x)U_E(Q(x))$ a square.

First, infinitely many such $x$ require that $Q$ is a polynomial. Indeed write $Q=A+B/C$ by polynomial division. If $B\ne0$ and $\deg B<\deg C$, then on all sufficiently large integers $x$, the nonzero difference $Q(x)-A(x)$ has magnitude smaller than the reciprocal of a single common denominator for the values $A(x)$ on integers. It cannot then be a difference of an integer and such an $A(x)$. A polynomial of degree one is covered by the preceding affine argument, since it must have positive slope to take positive values at infinitely many positive integers.

Suppose $d=\deg Q\ge2$. Put $m=D-1$ and $n=E-1$. The polynomial $U_E(Q(X))$ has degree $nd$. For a root $z$ of multiplicity $v_z$, its derivative shows that $Q'(X)$ has multiplicity at least $v_z-1$ at $z$, since $U_E$ has only simple roots. Hence
$$
\sum_z(v_z-1)\le d-1,\qquad
\#\{z:v_z\text{ odd}\}
=\sum_z(v_z-2\lfloor v_z/2\rfloor)
\ge nd-2(d-1).
$$
Multiplying by $U_D(X)$ can remove at most $m$ roots of odd multiplicity. The squarefree polynomial part of the product therefore has degree at least $(n-2)d+2-m$. This is at least four except when $D=E=5$ and $d=2$. In that case, if the factors have no common root then the count is already at least four. Otherwise $U_5(X)=\Phi_5(X)$ is irreducible, so for one primitive fifth root $\zeta$, $Q(\zeta)$ is another primitive fifth root. In the basis $1,\zeta,\zeta^2,\zeta^3$, the only degree-two choice is $\zeta^2$. Thus $Q(X)=X^2$ and the product is $\Phi_5(X)^2\Phi_{10}(X)$, whose squarefree part has degree four.

To apply Siegel after removing even factors, write the product as $A(X)B(X)^2$ with $A$ squarefree in $\mathbb Q[X]$. At an integer $x$ with nonzero $B(x)$, a square product makes $A(x)$ a rational square. Its denominator is bounded by a fixed common denominator $c$ of the coefficients. Hence $c^2A(x)$ is an integer square. The polynomial $c^2A(X)$ is squarefree up to its scalar and has degree at least four, so only finitely many such $x$ exist. The discarded zeros of $B$ form a finite set. [Siegel's finiteness input in the squarefree case](https://doi.org/10.1017/S0305004100060497)

This defeats a fixed rational relation between two source primes at equal or increasing odd clocks of size at least five on the partner. The single-parameter arithmetic restriction matters. Arbitrary variable clock values and independently moving source primes lie outside its scope.

## Clock 3 polynomial pairing, with a compulsory factor 3

Here $4U_3(P)=(2P+1)^2+3$. Set $X=2P+1$. To get a rational square quotient through an integer polynomial partner $Q(P)$, one can seek polynomials $Y,K\in\mathbb Q[X]$ satisfying
$$
Y^2-(X^2+3)K^2=-3,\qquad Q=(Y-1)/2.
$$
In the ring $\mathbb Q[X,W]/(W^2-X^2-3)$ put $T=X+W$. Since $(X+W)(X-W)=-3$, the ring is the Laurent-polynomial ring $\mathbb Q[T,T^{-1}]$. The involution $W\mapsto-W$ sends $T\mapsto-3/T$. Every $Y+KW$ of norm $-3$ is a Laurent unit, so it is $aT^j$ with $a\in\mathbb Q^\times$, $j$ odd and $a^2(-3)^j=-3$. Conjugation lets us take $j>0$ without changing $Y$. For $j=1$, $Y=\pm X$, which gives either $Q=P$ or a negative partner. For $j=2m+1>1$ the real component has denominator $3^m$ up to sign, and its integral numerator is
$$
\sum_{i=0}^m \binom{2m+1}{2i} X^{2m+1-2i}(X^2+3)^i .
$$
At an integer $X$ coprime to 3 this is congruent to $2^{2m} X^{2m+1}\not\equiv0\pmod3$. Thus any nontrivial integral input must have $3\mid X$. The first source $P=(X-1)/2$ is then 1 modulo 3, and its complete packet inserts 3. This blocks the polynomial-pairing mechanism from producing a 3-free successor.

The first useful odd-prime example takes $j=5$ and $X=3w$, giving
$$
Y=432w^5+180w^3+15w,\qquad K=144w^4+36w^2+1.
$$
At $P=37$ this gives $Q=2110781437$ and $K=56272501$. Both bases are prime by exact trial division. Their square successor has root $3\cdot7\cdot67\cdot56272501$. Its next term is odd and nonsquare. Keeping these exact bases and replacing both clocks by 5, 7, 9, 11 or 13 destroys the square successor in each case. [Exact word and clock test](square_pairs.json)

## An actual 3-free odd-square edge beyond the polynomial pairing

On the Pell curve $X^2-7Y^2=-3$, start at $(5,2)$ and multiply $X+Y\sqrt7$ successively by the unit $127+48\sqrt7$. At steps 1 and 13 the values $P=(X-1)/2$ are respectively
$$
653,\qquad 47116128896261596331524418282573.
$$
Both are prime and congruent to 2 modulo 3. The verified full packets have the form $U_3(P)=7(Y/2)^2$, with the same squarefree kernel 7. Thus their product gives an actual edge between two odd squares both coprime to 3. This falsifies a general 3-insertion assertion based only on the initial two source clocks being 3 and the first successor being square. At the next step this particular word *does* acquire 3 and its value is nonsquare. In fact the square successor has the full factor $13^2$ and its complete packet is $183$.

The Pell search used SymPy to locate and factor candidate witnesses. The saved replay uses only Python 3.13 standard-library arithmetic and does not trust the search's primality decisions. It verifies 14 recursive exact Lucas certificates by complete factorizations of $p-1$, with trial division at the leaves. Both complete three-state words and their square and congruence tests replayed with exit 0. [Exact replay program](check_square_pairs.py) · [Complete output](square_pairs.json)

## Remaining bridge

An eventual clock floor $t^\alpha$ would require changing clocks and escape from every fixed prime, including both 3 and the fixed kernel in the displayed Pell edge. The fibration supplies neither a lift to increasing clock floors nor a mechanism for realizing a third consecutive odd square on the same seed. The higher-clock finiteness theorem eliminates the fixed rational partner construction, while the independent arithmetic Pell edge shows that a polynomial-template obstruction cannot be applied to arbitrary pairs of actual primes. The existence of a slower polynomially rough tail remains open in this work.

## Literature check on repeated packet compatibility

The two exact square steps leave a many-date pairing problem. The fixed-base theorem of Bugeaud, Corvaja and Zannier gives a subexponential upper bound on $\gcd(p^m-1,q^m-1)$ for fixed multiplicatively independent bases. Its large-exponent cutoff can depend on the bases. This cannot be applied uniformly to successive source primes on the proposed rough tail, where each fixed prime eventually disappears. Moreover the relevant two full exponents can differ. Later almost-$S$-unit refinements fix a finite set of places. A new prime power $p^D$ with $p$ outside that set has its entire log height outside the set in the required absolute valuation measure. It does not become an almost unit by increasing $D$. A moving subgroup or an arithmetic estimate uniform over the actual source pairs would be needed before using these gcd bounds to control successive cancellations. [Bugeaud–Corvaja–Zannier, Theorem 1](https://doi.org/10.1007/s00209-002-0449-z) · [Explicit almost-unit hypothesis, Definition 1](https://arxiv.org/html/2611.11341v1#S2.Def1)

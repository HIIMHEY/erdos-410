# Cp243. A local test at different relative sizes

Use the full matrix at any one date. Choose a receiving odd prime $q$ and any set of distinct odd suppliers $p_i$ having $m_{iq}\ge k$, where $k$ is a positive integer. Put $d_i=e_i+1$ and $r_i=n_i/e_i$ as in [SPREAD](SPREAD.md). Choose $D$ divisible by all $d_i$. Each $p_i^{d_i}$ equals one modulo $q^k$. Suppose
\[
                 |\log p_i-r_i\log q|\le \delta r_i
\]
for all chosen suppliers, with $\delta k<\log 2$. Then unconditionally
\[
 \#\{(a_i)\in\mathbb N_0^{I}:\sum_i a_i r_i\le k\}\ \le\ D.            \tag{1}
\]
Indeed each corresponding product of powers of the distinct bases is odd and strictly less than $2q^k$. Two such products in the same residue class could differ in absolute value only by zero or $q^k$, and parity excludes the latter. Unique factorization identifies the vectors. All the images are killed by $D$ in the cyclic group of units modulo an odd prime power, yielding (1). At a single prime there is no need to assume $\gcd(D,q)=1$. With $q$ larger than all $d_i$ the same bound follows by reducing the roots modulo $q$ and uniqueness of lifting. Taking just one exponent $e$, and $r_i\le r$, gives $\binom{|I|+\lfloor k/r\rfloor}{|I|}\le e+1$.

The test keeps powers, mixtures of orders, the full valuation threshold $k$, and the boundary $\sum a_i r_i=k$. Compare [cp239, Proposition 2b](../cp239_draft/Q5_WIDTH_AND_ATG.md). For two different quartic suppliers each sending two copies near $p_i/q=1$, the left side already contains six monomials at $k=2$. The count is also six at $k=1$ when both suppliers have $n_i=2,e_i=4$, hence $p_i$ is near $\sqrt q$. These examples use a tolerance smaller than $\log(2)/2$.

For fixed $k$ the size hypothesis fails on at most a vanishing mean fraction of output copies on slow windows with $\sum C_t=o(N)$, by SPREAD (2). Thus one may apply the test to the accurately scaled suppliers at each $q$, keeping the omitted copies as exceptions. A large least common multiple gives a weak bound. In particular (1) does not rule out many different large source indices.

## Two restrictions on prime packets in the two and four regime

Consider successive odd squares with exponents two or four and primes above 100. Retain enough dates for the type alternation and residue tests of [MOD5](MOD5.md). Write $F=U_2$, $G=U_4$. If $r=G(p)$ is prime, the other supplier of $r$ is quartic of output count at least five, or its count-three row has a large error in the size test. Indeed two prime packets giving $r$ coincide by monotonicity. Quartic counts are odd. For a count-three supplier $z$ passing the test, $z<r$ and $z$ is a root of $G$ modulo $r$. These roots are exactly $p,p^2,p^3,p^4$ in $[1,r)$, and only $p$ is prime. In fact any other supplier prime must exceed $r$, whether or not the size test is imposed.

The next full row at $r$ has exponent two. It contains the factor $p^2-p+1$ because $p^2=p-1$ and $p^3=-1$ modulo this factor, giving $G(p)=p-1$ modulo it and $F(p-1)=0$. If all its output copies pass the size test then $n(r)\ge4$ for all sufficiently large $p$. Otherwise each copy has size at least $e^{-1/200}r^{2/3}$, exceeding the nonunit factor just obtained. For every **fixed** $n(r)$ that occurs with unbounded $p$ and passing copies, $4\mid n(r)$. In fact if the factor has $h$ copies, its log size is $2\log p+O(1)$ and also $(8h/n(r))\log p+O_{n(r)}(1)$.

These observations require an actual prime output at $p$ and the merged exponent two at $r$. They do not dispose of all prime packets. A count-five companion could support more than one prime-packet output, and the argument leaves the prime values of $F$ as a separate possibility.

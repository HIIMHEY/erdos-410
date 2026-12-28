# A low-degree cover by following the positive inverse

L2. A strengthening of [L1](LOCAL_RANK.md) for polynomial parameter ranges. Solo paper proof. Let $X,b\ge2$, $h=\log X$, $0<\eta\le1$, $\theta=\eta/(100b^2)$ and $M=\lceil(10^5 b^4/\theta)^b\rceil$. There is an absolute $C$ such that for
\[
                 h\ge C b^{12}\eta^{-2}
\]
the realizations of any fixed ordered word of length $\ell\le X^{1/8}$ admit a partition into at most $X^\eta$ classes. Each class with a pair differing at every prime coordinate lies on one irreducible representation of degree at most $M$ in the full array of prime coordinates. There is no initial Taylor dimension cost. The local determinant in L1 remains, applied at intermediate stages. All constants below are absolute.

## 1. Procedure and bounds

Start with the entire affine space of the terminal list. At every node we have an irreducible variety $V$ in the coordinates of a suffix, with the rows of that suffix imposed and a selected set of actual samples of the **whole** word projecting into $V$. Write $d=\dim V\le b$ and $\Delta=\deg V$. The dimension bound holds because every earlier coordinate is algebraic over the terminal ones. We will either extend the suffix, finish a class, or cut to strictly smaller dimension by a polynomial of degree $\le M$. Discard empty classes and stop on a point, where no pair can differ everywhere. The following bounds will hold throughout,
\[
      \Delta\le (bM)^{b+2},\qquad
      \log(2\Delta)=O(b^2\log(b/\eta)),\qquad
      r\le b(1+\ell)\le X^{1/4}
\]
where $r$ counts all the coordinates of the current suffix. Indeed we extend only until the **first** complete layer at which degree exceeds $M$. Adjoining one coordinate via a monic equation of degree at most $b$ in the new and later coordinates costs a factor at most $b$ in degree by Lemma 4.1 on the cylinder (adjoining a free coordinate retains degree by the Hilbert series). There are at most $b$ rows per layer. Thus any crossing has degree $\le b^b M$. Each proper cut costs at most $M$, there are at most $b$ dimension drops, and an extension always restarts from degree $\le M$. These arguments apply to each component selected. The dimension and degree do not require a bound on the number of unselected components.

## 2. At high degree

If $\Delta>M$, use the projection of L1 §2 with integral coefficients bounded by $\Delta^2$. Its projected sample coordinates have size at most $X^{b+1}$ by §1. Make the matrix of monomials of degree $\le\Delta$ as in L1 §3. Choose **any** nonzero integer relation $F$ of that degree on the projected samples by minors with the coefficient bound there. A kernel exists over $\mathbb C$ by the projected equation and hence over $\mathbb Q$ by rationality of the matrix. We need not identify $F$ with that equation.

For each sample, take a derivative of $F$ of minimal order nonzero there. This order is positive since $F$ vanishes there, and at most $\Delta$. Remove one differentiation to obtain a polynomial $G$ vanishing at that point with one first derivative nonzero. Classify by the chosen derivative multi-index and the removed index, with at most $(d+1)\binom{\Delta+d+1}{d+1}$ choices. Differentiation increases the previous log coefficient bound by at most $\Delta\log(2\Delta)$. With $Q=\binom{\Delta+d+1}{d+1}$, the log of the absolute nonzero derivative value is $\le C_1 Q\Delta(bh+\log(2Q\Delta))$, whose own logarithm is $O(b^3\log(b/\eta)+\log h)$. This is $o(\theta h)$ in the joint range as $b/\eta\to\infty$, or at most $\theta h/10$ on increasing $C$ throughout the range. Thus there is a prime as in L1 on which the derivative is a unit. Split by that prime and residue. Apply L1 §3 with $G$ for the implicit expansion, obtaining a nonzero relation of degree $\le M$ on each group. Since the actual hypersurface image has degree $>\!M$, the relation cuts $V$ properly, and gives components of degree at most $\Delta M$. This avoids repeated squaring of the degrees at singular points. The count here is at most
\[
       X^{2\theta(b+2)}\exp(O(b^3\log(b/\eta)))
\]
including the choice of component.

## 3. A smooth part accessible in few coordinates

At $\Delta\le M$ finish if the word is exhausted. Otherwise use the same projection with coordinates $(f_1,\ldots,f_d,g)$ and monic projected equation $F(f,g)$ of degree $\Delta$ in $g$. On the open set $F_g\ne0$ the projection is an isomorphism to the corresponding part of the hypersurface. The inverse has each original coordinate of the form $-A_j(f,g)/F_g(f,g)$ with $\deg A_j\le\Delta$.

Here is a verification. In the finite field extension over the $d$ affine forms take the characteristic polynomial of $g+s x_j$ with $s$ an indeterminate and $x_j$ any original coordinate. In homogeneous coordinates this element is integral over $\mathbb C[x_0,f_1,\ldots,f_d,s]$ by the finite module proof of L1 §2. Each coefficient is integral and in the fraction field of this polynomial ring, hence lies in it by integral closedness. The coefficient of $Y^{\Delta-i}$ is homogeneous of degree $i$ in $x_0,f_1,\ldots,f_d$ by simultaneous scaling of the forms and coordinates ($s$ stays fixed). Equivalently use the elementary symmetric functions of the conjugates under scaling. Dehomogenize by $x_0=1$. At $s=0$ the polynomial is $F$ because $g$ generates the extension. Differentiate the identity at $Y=g+s x_j$ with respect to $s$ at zero. This gives $A_j+F_g x_j=0$, with $A_j$ the partial derivative in $s$ of the polynomial evaluated at $s=0,Y=g$. The inverse identities hold on the whole indicated open set by density, and it is smooth by the nonzero partial. The remaining points are handled by the proper cut $F_g=0$ of degree at most $M$. Constants in the equation, including those of the inverse, may be complex.

## 4. Selecting a single component over each connected set

Split the terminal log primes in $[h,bh]$ into closed boxes of side at most $1/(8b)$, assigning shared boundaries once. Use the whole closed box in the argument, and keep each selected sample assigned to its original box. There are at most $(2+8b^2 h)^b$ choices. On the real points of the smooth part over such a box the number of connected components is at most $\exp(O(b\log(2M)))$.

In fact work in the $d+1$ real projection coordinates. Impose the two real equations for $F=0$, introduce one real auxiliary variable for $1/|F_g|^2$ by a polynomial equation, and impose reality of each reconstructed coordinate using the imaginary part of $A_j\overline{F_g}$. Each box inequality becomes an inequality for the real part of $-A_j\overline{F_g}$ after multiplication by $|F_g|^2$ and exponentiation of the two constant endpoints. Realize each inequality by a square of one additional real variable. There are at most $2b$ such variables and all degrees are at most $2M+2$. These equations define a real algebraic set in at most $3b+2$ variables whose continuous rational reconstruction covers the required set. By [Milnor, On the Betti numbers of real varieties, Theorem 2](https://www.math.uchicago.edu/~shmuel/QuantCourse%20/Milnor%2C%20betti%20numbers%20of%20real%20varieties.pdf#page=1) the number of connected components is at most $(2M+2)(4M+3)^{3b+1}$, regardless of the number of equations. The sum-of-squares trick or this theorem applies even if many reality equations are needed. The projection and reconstruction are inverse on the indicated real set, as required.

Consider a connected set so obtained containing a sample. Relative to that sample, every terminal mass perturbation in the box has $\ell^1$ norm $\le 1/8$. By [D1](DIMENSION.md) §D1, the positive backward branches extend analytically in those terminal coordinates through **every** earlier layer and remain positive. Here only the dimension-independent inverse estimate is used. At a real point already in the suffix, require the known suffix coordinates to agree with these positive branches. This equality propagates on the entire connected set. The equality locus is closed by continuity and open by uniqueness locally at a positive root (each row has derivative $U'_e(p)>0$). It is nonempty by the sample. Thus the extension gives a continuous lift of this entire set to any longer suffix.

At each new layer the positive lifted point is smooth in the variety cut out by the previous variety and the new rows, since the new Jacobian in the adjoined variables is diagonal with nonzero entries. Hence it belongs to a unique irreducible component at that stage, of the same dimension. The finitely many components are closed, so the selection is constant on this connected lift. This applies successively to the selected component, not the union of the other branches. We can therefore extend the suffix arbitrarily many times up to the first degree crossing or exhaustion **without another selection**. At a crossing use §2, dropping dimension. On exhaustion at low degree the resulting variety is the desired representation if two samples differ everywhere. No point on the unused components needs to be counted.

## 5. Total cost

One round is either a high-degree cut, or a low-degree stage ending in completion, a bad-locus cut, or a first high-degree cut. Its total number of children or finished pieces is at most
\[
            X^{2\theta(b+2)}\exp(O(b^3\log(b/\eta)+b\log h)).
\]
Indeed the cut counts include splitting into irreducible components, and the low-degree stage uses just one choice of box and connected piece. The crossing date is determined by successive component choices on that connected lift. Even an ambiguous covering component can be assigned once. At most $b+1$ rounds occur. The resulting log cost is $\le\eta h$ since $2\theta(b+2)(b+1)<\eta/4$ and $C$ can absorb every absolute constant in the error. The procedure chooses its partition for the full sample set, as needed in G2 of the first draft.

**What this resolves.** In contrast to the previous initial cover, $b$ and $\eta^{-1}$ may both grow as small powers of $h$. The assertion is about a fixed word with many samples. The exponential sizes of $M$ and the number of possible words still matter elsewhere.

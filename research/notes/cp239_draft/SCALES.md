# One-step rigidity of varying scales

**V2. Solo paper result.** Let $C$ be a smooth projective complex curve and let $f_i$ be a fixed list of $w\le b$ nonconstant functions of degree $\le D$, with the same nonempty set of poles. Consider the scaled list $r_i f_i$, $r_i\in\mathbb C^\times$. Require a fixed preceding row product constraint
\[
                      \prod_i r_i^{a_i}=c\ne0,\qquad 1\le a_i\le b.
\]
This includes the total product constraint obtained from a common previous date. The next transfer has fixed coefficients $m_{ij}$, input exponents $e_i\le b$, nonempty rows and columns, even column sums, and nonconstant output functions $Y_j$ on $C$ such that
\[
              U_{e_i}(r_i f_i)=\prod_j Y_j^{m_{ij}}
\]
and the steps are exact in pole orders. If the bipartite graph of this **single** transfer is connected, there are at most $(10 b^3(D+1))^{O(b^2)}$ possible scale vectors. Actual prime samples are unnecessary. Bounding only the total degree of the common list does not replace the common-pole-set hypothesis in this argument.

## Proof

Each $Y_j$ has a zero on $C$, which cannot be at a pole of any of its suppliers by exactness there. Elsewhere no output of that supplier row has a pole, again by exactness. For any two different suppliers $i,k$ to the same column take a zero of its output. At this point both row products vanish, so
\[
          (f_i(x),f_k(x))=(\alpha/r_i,\beta/r_k)
\]
for a pair of nontrivial roots of unity of orders dividing $e_i+1,e_k+1$. For each incidence of two suppliers record one such pair. We may use just the edges of a spanning tree on the input vertices joining rows that share a column, which exists by connectedness. There are at most $b^{2(w-1)}$ records.

Each pair $(f_i,f_k)$ has an irreducible relation of bidegrees at most $D$ by the tower law as in [cp238 §8](../../../paper/cp238/heights.tex). A record therefore puts $(u_i,u_k)=(1/r_i,1/r_k)$ on a fixed irreducible plane curve obtained by scaling its two coordinates. Each coordinate is nonconstant and the pole sets on its normalized projective curve coincide, by pulling back to $C$ and surjectivity. Impose these relations for the tree and $\prod u_i^{a_i}=1/c$ in affine $w$-space.

If any component of the resulting set is positive dimensional, one coordinate varies on it. The plane relations force every coordinate to vary, because every finite fiber under either projection is finite. These relations also make all coordinates algebraic over the first, so the component is a curve. On its normalization a pole of one coordinate gives a pole of every neighbor, by the common pole sets on the pair curves. Thus the fixed product has a pole, impossible. All components are points, numbering at most $(2D)^{w-1}b^2$ per record by successive affine sections. For $w=1$ the product alone suffices.

Thus the bound in the connected case is $b^{2(w-1)}(2D)^{w-1}b^2$ for every genus, even without the parity restriction on the column sums. In a disconnected graph an isolated source with even outgoing column sums has only finitely many possible scales as well. A zero of any output then forces a multiple zero of the input row product, so some critical value of $f_i$ times $r_i$ is a nontrivial root of unity of order dividing $e_i+1$. There are finitely many critical values since $f_i$ is nonconstant in characteristic zero.

## More general immediate conclusion

For a disconnected transfer use a spanning forest. On any positive-dimensional irreducible scale family on which the incidence relations of the chosen record hold, an input component is either constant in all scales or has a common set of poles of all inverse scales (as valuations of the family field). The same proof works by restricting to the pair field. A preceding product supported exactly on a union of constant components and one varying component is impossible if all coefficients of that varying component in the product are positive, or even if one such coefficient is positive. At a pole of an inverse scale in that component the product would have a pole. This also applies to individual preceding rows, allowing zero exponents.

**Limit of iteration.** At a pole of an inverse scale an entire connected group of functions tends to zero. Its outgoing products tend to one. Even in a polynomial model where each normalized outgoing factor then becomes constant, a later row can have that constant equal to a nontrivial root of unity. For example $Y=\zeta+y t$, $U_2(\zeta)=0$, has both a constant limit and a nonconstant normalized limit of $U_2(Y)/y$ as $y\to0$. This prevents simply repeating the argument over a long connected interval. This example is a local algebraic test only.

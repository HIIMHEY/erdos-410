# Simultaneous control of poles in a matched word

Solo solver. Paper result pending review. Use the exact inclusive-sigma transfer notation, bounds b and X, and linked contraction (1) of [cp237 RANK](../cp237/RANK.md). No uniform connectivity time is assumed. The word must be realized by actual rough integers of height at most \(X^B\). Let V be an irreducible affine variety over \(\mathbb C\) of degree at most D in affine space of dimension at most R. Suppose the prime coordinates of this realized word are represented by nonzero affine functions \(P_{ti}\) on V satisfying the full row equations identically. This means the exponents and transfer matrices match, with the polynomial identities
\[
        U_{e_i+1}(P_{ti})=\prod_j P_{t+1,j}^{m_{ij}} .
\]
For example take one component with samples in cp237 RANK §3. Constants are allowed. Every bound below is uniform in the number of dates, the coefficients of the functions, and the particular variety.

## 1. Boundedly many changes for all valuations at once

Write \(E=\mathbb C(V)\). For a discrete valuation v of E trivial on \(\mathbb C\), put \(\ell_v(f)=\max(0,-v(f))\) for \(f\ne0\), and set \(\ell_v(0)=0\). Write
\[
        H_t(v)=\sum_i e_{ti}\ell_v(P_{ti}).
\]
Each row gives \(e_i\ell_v(P_{ti})\le\sum_j m_{ij}\ell_v(P_{t+1,j})\), because the polynomial is monic and a product can have cancellations of poles. Hence \(H_t(v)\) is nondecreasing.

In fact outside at most \(D_1=\binom{R+b}b\) steps **all** these inequalities for **all** v are equalities. Let W consist of the restrictions of polynomials of degree at most b in the ambient variables. Use the subspaces
\[
        W_t=\{f\in W:\ \ell_v(f)\le H_t(v)\text{ for every such }v\}.
\]
They are increasing by monotonicity and linear by the valuation inequality. For any u and v the maximum of \(\ell_v\) on \(W_u\) is exactly \(H_u(v)\). The product of the full powers at u over just the indices with a pole at v attains it, and belongs to \(W_u\) since its degree is at most b and it meets every other valuation bound. Thus any strict increase at even one v forces a strict dimension increase. Equal total forces equality on each row. No enumeration of poles or choice of a compactification is involved.

## 2. Collapse to one algebraic parameter

Call a stretch exact if all inequalities of §1 are equalities throughout it. There is a constant \(K=K(b,D)\) with the following property. In a given exact stretch discard the part at the end with fewer than K disjoint connected segments still available in that stretch. On **all remaining dates together** the coordinate functions have transcendence degree at most one over \(\mathbb C\).

Here is a proof avoiding any assumption on divisors in higher codimension. Suppose f and g are two algebraically independent coordinates of the retained dates. Write \(s=\dim V\ge2\). Extend f and g to a transcendence basis by \(s-2\) coordinate linear forms z. Let \(k=\mathbb C(f,z)\). Then E is a function field of one variable over k, of degree at most D over \(k(g)\), by the linear projection argument in cp237 RANK §3. Take a discrete valuation v over the pole at infinity of g on \(k(g)\), normalized to have value group \(\mathbb Z\). It is trivial on k and has \(\ell_v(g)>0\). Every affine coordinate P in the word has \(\ell_v(P)\le D\). This is automatic if v has no pole on P. Otherwise P is transcendental over k, \([E:k(P)]\le D\) by the same linear projection argument with P in place of g, and the ramification index \(\ell_v(P)\) is at most this degree. For the inequality alone, powers 0 through \(\ell_v(P)-1\) of a uniformizer are linearly independent over \(k(P)\) by their distinct valuation classes. The valuation extension used here is the ordinary extension of the infinity place to a finite extension, recalled below.

Now \(H_t(v)\) on this entire exact stretch is the same positive integer \(S\le bD\), since g has a pole. The probability vector \(y_{ti}=e_{ti}\ell_v(P_{ti})/S\) transports by F with exact equality. Compare with the actual log masses \(h_t/L_t\) from a realization of the word using cp237 RANK (1). From any retained t to the right end u,
\[
      \|y_t-h_t/L_t\|_1\le C_b e^{-c_b K}+O_b((u-t)/X).
\]
Here length is at most \(X^{1/8}\). Choose K so the first term is below \(1/(3b)\). At large X every entry of y at every retained date is then positive, as \(h_{ti}/L_t\ge1/b\). This contradicts \(\ell_v(f)=0\). If transcendence degree were at least two such a pair of generators would exist. This proves the assertion.

For completeness the needed extension can be obtained by taking the integral closure of \(A=k[1/g]_{(1/g)}\) in E. It is finite over A, since an integral field basis exists after clearing denominators and its trace dual contains the integral closure by separability. A maximal ideal above \(1/g\) exists by integrality. Localization there is a Noetherian integrally closed local domain of dimension one, hence a discrete valuation ring. This gives the stated v. None of these arguments needs k to be algebraically closed.

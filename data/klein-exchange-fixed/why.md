Keep the sextic and pole order of the [conjugate Klein solution](../klein-conjugate-invariant/solution.md) by `fqlx` and change the character of just one symmetry. Write
\[
 Q=\sum_i X_i\cdot Y_i,\qquad K(Z)=\sum_i Z_i^3\cdot Z_{i+1},\qquad
 A=Q\cdot\bigl(K(X)-K(Y)\bigr),
\]
with indices modulo three. Both \(A\) and the numerator \(Q^3\) are fixed by the simple group \(\mathrm{PSL}_2(\mathbb F_7)\) on the dual blocks and negated by \(\tau\), the sign of \(Y\). The exchange \(\sigma\) fixes \(Q^3\) and negates \(A\). Since both \(\tau\) and \(\sigma\) negate the residue volume, the residue of \(A\) is fixed by the entire group \(\mathrm{PGL}_2(\mathbb F_7)\times\langle\tau\rangle\).

In the [decomposition of the Klein pencil](../klein-conjugate-invariant/why.md), the character of \(Q^3\) has Hodge numbers \((3,3,3)\). The fully invariant primitive part has type \((1,3,1)\). The sum of its plane classes accounts for one middle direction after primitive projection, leaving type \((1,2,1)\). This target tests the **only** \((3,1)\) direction left in that part.

The infinitesimal variation of this line can be checked directly. Write \(B=P_{4,2}+P_{2,4}\) for the mixed part of the fixed equation divided by five, so that \(B\) is the tangent to the pencil. Modulo five the partial derivatives are a permutation of the six pure fifth powers. This gives smooth reduction, and multiplication in the reduced Jacobian ring gives
\[
 A^2\cdot B^2 = 2(X_0\cdot X_1\cdot X_2\cdot Y_0\cdot Y_1\cdot Y_2)^4.
\]
One can check the coefficient simply by dropping every product with an exponent above four. The graded pieces are free over \(\mathbb Z_{(5)}\) by the complete intersection description. Thus \(A,A\cdot B,A\cdot B^2\) are all nonzero in characteristic zero. In particular the second iterated infinitesimal variation along this one pencil is nonzero.

The dihedral subgroup used for \(Q^3\) contains an order-eight element \(g\) outside the simple subgroup and an involution \(j\) inside it with \(jgj=g^{-1}\). In the [coordinates of §3B.13](../../docs/03b-weighted-threefolds.md#dihedral-quotients-deck-involution-descent-and-squared-jacobian-pullback), the residues of \(Q^3\) and \(A\) have signs \((-1,1,1)\) and \((1,1,1)\) on \((g,j,\tau)\), respectively. Thus the first projector and all its conjugates kill the line tested here. The projectors onto nontrivial paired-sign characters kill it as well.

To see what happens to the branch, write
\[
 R=a^2+b^2,\quad S=u+v,\quad c=a\cdot b,\quad d=a^2-b^2,\quad e=u-v.
\]
The pencil for \(Q^3\) uses \(\lambda=e/d\) and \(p=(R,S,c,w)\). Put
\[
 D=d^2=R^2-4c^2,\qquad Z=m\cdot(U-V),\qquad Z^2=H_\lambda(p).
\]
Here \(H_\lambda\) has degree eight. The element \(g\) negates both \(Z\) and \(d\). Keeping the \(g\)-invariant product \(z=d\cdot Z\) therefore gives
\[
 z^2=D\cdot H_\lambda(p).
\]
The same change appears in the residue. Write \(A=A_0+A_4+A_{-4}\) by angular weight. With \(s=F\) and \((\lambda,p)\) fixed, direct differentiation gives
\[
 \left.\partial_s\frac{A}{m\cdot(U-V)}\right|_{s=0}
 =\frac{m^2\cdot\bigl(F_0\cdot A_0-2(A_4\cdot V+A_{-4}\cdot U)\bigr)}{Z\cdot H_\lambda}.
\]
The numerator on the right has weight zero, is fixed by \(j\) and is negated by \(g\). It is \(d\cdot R_7(p)\) over \(\mathbb C(\lambda)\). Indeed, in the weight-zero calculation of §3B.13 the two exchange differences are \(d\) and \(\lambda\cdot d\), and their even products reduce using \(d^2=D\). Thus the same coefficient is
\[
 \frac{D^2\cdot R_7(p)}{z\cdot D\cdot H_\lambda(p)} .
\]
Neither plane \(p_0=\pm2p_2\) divides \(H_\lambda\). Indeed \(m^2=p_3^2-p_1^2+\lambda^2\cdot D\) restricts to a nonzero polynomial on each. The other factor \(F_0^2-4U\cdot V\) specializes at \(p_1=p_3=0\) on these planes to the square of the binary restriction \(F(a,0,0,b,0,0)\) at \(a=\pm b\). The binary form has simple roots since \(g^2\) fixes this line pointwise and forces all transverse derivatives there to vanish. Neither \(a=b\) nor \(a=-b\) can be a root, since exchange symmetry and homogeneity would then force both binary derivatives to vanish.

Thus this presentation gains exactly two branch planes. The double-octic theorem allows singularities but requires degree eight.

For \(A\), take the ratio of the **sums** instead. Put
\[
 \mu=S/R,\qquad p'=(d,e,c,w).
\]
The normal derivative is unchanged because both sets of base coordinates generate fields over which the angular weight-zero field is algebraic. The product \(g\tau\) fixes \(R\) and negates all of \(p'\). Both the branch expression \(m^2\cdot(F_0^2-4U\cdot V)\) and the numerator of the normal derivative above are fixed by \(g\tau\). By the weight-zero calculation each has degree eight in \(R,p'\) after putting \(S=\mu\cdot R\). Each can therefore be written using only even powers of \(R\), which disappear by \(R^2=d^2+4c^2\). The branch is an octic in \(p'\), and the derivative numerator is an octic odd under the sign of \(c,w\).

The [dihedral theorem](../../docs/03b-weighted-threefolds.md#proof-of-the-dihedral-sector-theorem) gives divisor support for the full \((13,60,13)\) primitive sector containing this line, as well as the \((18,60,18)\) sector containing the residue of \(Q^3\). Together with paired signs it supports all \(\tau\)-invariant fourth cohomology on every smooth member of the Klein pencil. In particular [§3.5](../../docs/03-geometric-support.md#35-from-divisor-support-to-every-pole-order) gives existence of a rational certificate for this target.

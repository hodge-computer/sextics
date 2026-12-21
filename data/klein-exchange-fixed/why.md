Keep the sextic and pole order of [the conjugate Klein solution](../klein-conjugate-invariant/solution.md) and change the character of just one symmetry. Write
\[
 Q=\sum_i X_i\cdot Y_i,\qquad K(Z)=\sum_i Z_i^3\cdot Z_{i+1},\qquad
 A=Q\cdot\bigl(K(X)-K(Y)\bigr),
\]
with indices modulo three. Both \(A\) and the solved numerator \(Q^3\) are fixed by the simple group \(\mathrm{PSL}_2(\mathbb F_7)\) on the dual blocks and negated by \(\tau\), the sign of \(Y\). The exchange \(\sigma\) fixes \(Q^3\) and negates \(A\). Since both \(\tau\) and \(\sigma\) negate the residue volume, the new residue is fixed by the entire group \(\mathrm{PGL}_2(\mathbb F_7)\times\langle\tau\rangle\).

In the [decomposition of the Klein pencil](../klein-conjugate-invariant/why.md), the solved character has Hodge numbers \((3,3,3)\). The fully invariant primitive part has type \((1,3,1)\). The sum of its plane classes accounts for one middle direction after primitive projection, leaving type \((1,2,1)\). This target tests the **only** \((3,1)\) direction left in that part.

The infinitesimal variation of this line can be checked directly. Write \(B=P_{4,2}+P_{2,4}\) for the mixed part of the fixed equation divided by five, so that \(B\) is the tangent to the pencil. Modulo five the partial derivatives are a permutation of the six pure fifth powers. This gives smooth reduction, and multiplication in the reduced Jacobian ring gives
\[
 A^2\cdot B^2 = 2(X_0\cdot X_1\cdot X_2\cdot Y_0\cdot Y_1\cdot Y_2)^4.
\]
One can check the coefficient simply by dropping every product with an exponent above four. The graded pieces are free over \(\mathbb Z_{(5)}\) by the complete intersection description. Thus \(A,A\cdot B,A\cdot B^2\) are all nonzero in characteristic zero. In particular the second iterated infinitesimal variation along this one pencil is nonzero.

### What changes on the dihedral chart

Use the [dihedral chart of §3B.13](../../docs/03b-weighted-threefolds.md#dihedral-quotients-deck-involution-descent-and-squared-jacobian-pullback) and its order-eight element \(g\) outside the simple subgroup. The theorem supports the character \((g,j,\tau)=(-1,1,1)\) on cohomology. The new character is \((1,1,1)\), so every conjugate of that projector in the displayed group kills the new line. The projectors onto nontrivial paired-sign characters also kill it. The mixed ranks, Hessian symmetrizer and ages calculated for [this same sextic](../klein-conjugate-invariant/why.md) are unchanged. Every element of order three in this group lies in the simple subgroup and has eigenvalues \(1,\omega,\omega^2\) on each block. This excludes both order-three pencil types of [Chapter 3D](../../docs/03d-hodge-loci.md). The paired signs lie in the simple subgroup, where each involution has centralizer of order eight. Thus no order-three element centralizes a paired sign as required in the [surface quotient of §4.2](../../docs/04-known-locus-and-frontier.md#paired-signs-and-a-surface-quotient).

The sign has a concrete effect on the branch equation. In the notation of the chart put
\[
 d=a^2-b^2,\qquad D=d^2=p_0^2-4p_2^2,\qquad
 Z=m\cdot(U-V),\qquad Z^2=H_\lambda(p).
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

The branch polynomial on this chart has therefore gained exactly two planes. The double-octic theorem allows singular branch equations, but requires degree eight. The displayed degree-ten presentation pinpoints the missing hypothesis without ruling out another presentation.

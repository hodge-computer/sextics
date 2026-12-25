Take the same sextic as in [the degree-six cyclic instance](../cycle-three/why.md), with indices modulo three,
\[
 F=\sum_{i=0}^2(X_i^6+Y_i^6)
 +\frac12\cdot\sum_{i=0}^2 X_i^3\cdot X_{i+1}\cdot Y_i\cdot Y_{i+1}.
\]
Here
\[
 q=2,\qquad
 A=X_0^2\cdot X_1^2\cdot X_2^3\cdot Y_0^2\cdot Y_1^2\cdot Y_2.
\]
The unequal exponents in the last pair distinguish one position in the cycle. Rotation gives two companion targets. A triple pole requires a field of degree seven, and multiplying a field for a double pole by a polynomial introduces a derivative of the multiplier.

The diagonal sixth-root symmetry of weights \((2,1,0,3,2,1)\) distinguishes the two targets. The projective volume has weight \(9\). The degree-six numerator \(X_0^3\cdot Y_0^3\) has weight \(15\), so its residue is invariant and the [surface quotient](../../docs/04-known-locus-and-frontier.md#paired-signs-and-a-surface-quotient) applies. Here \(A\) has weight \(17\). The residue has character \(\zeta_6^{26}=\zeta_6^2\), so averaging over this symmetry kills it.

The three paired signs still fix the residue. On the chart \(X_2=1\), keep the ratios \(p=Y_0/X_0\), \(q'=X_1/Y_1\), \(v=Y_2\) fixed. Write \(x=X_0^2\), \(y=Y_1^2\). The equation becomes a plane cubic \(U(x,y)\) whose Newton triangle has a unique interior monomial \(x\cdot y\). The choice of exponents in \(A\) now gives precisely its square up to a factor in the parameters.
\[
 A=v\cdot p^2\cdot (q')^2\cdot (x\cdot y)^2,\qquad
 \frac{A}{U^3}=v\cdot p^2\cdot(q')^2\cdot [h^2]\frac{1}{U+h\cdot x\cdot y}.
\]
Thus it is natural to move the cubic by its interior monomial and integrate a simple pole before taking the coefficient. One must carry the volume through the change of coordinates as well. The [solution](solution.md) rescales the parameters so that both the Weierstrass equation and the transformed density descend through the same cube map. The equation has weighted degree at most \(24\) in weights \((1,1,3,8,12)\), exactly one below their sum, as in [integration on variable levels](../../docs/02-explicit-constructions.md#210-integration-on-variable-levels).

There is an independent reason to expect support for a whole sector. Put \(\omega=\zeta_6^2\) and
\[
 s_2:(X_2,Y_2)\mapsto(-X_2,-Y_2),\qquad
 \gamma=\operatorname{diag}(\omega^2,\omega^2,1,\omega,1,1).
\]
Both fix \(F\). The \(\gamma\)-weights of \(A\) and the volume are \(1\) and \(2\) modulo three, so the residue is fixed by both symmetries. The pencil \(Y_2=\lambda X_2\) modulo \(s_2\) has weighted sextic threefold fibers. The [invariant-sector theorem and cyclic example](../../docs/03d-hodge-loci.md#3d5-sextic-fourfolds-with-a-paired-sign-and-an-order-three-symmetry) give support for the joint invariants and locate this target in one of six characters of Hodge type \((6,26,6)\).

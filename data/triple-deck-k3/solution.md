# Three slopes and weighted integration

Fixing a ratio of deck coordinates and a root of a cubic leaves a sextic in four variables of weights \((1,1,2,3)\). Their weights sum to seven, so [weighted integration](../../docs/04-explicit-constructions.md#412-integration-on-variable-levels) applies on each sheet. Summing the contributions with the logarithmic derivatives of the three roots then recovers the prescribed numerator.

## A cubic of slopes

Use \((x,y,p,a,q,r)=(X_0,X_1,X_2,Y_0,Y_1,Y_2)\). Here \(q\) denotes a coordinate and [the prescribed pole index](instance.rec) is one. Write
\[
 C=5/7,\quad U=q^3,\quad V=r^3,\quad z=a^2,\quad t=p^3,\quad h=q\cdot r/p^2.
\]
We want to integrate \(A/F^2=x^3\cdot a^3/F^2\) in the ambient function field. The terms involving \(U,V\) in \(F\) are
\[
 U^2+V^2+C\cdot a\cdot(y^2\cdot U+x^2\cdot V),\qquad U\cdot V=h^3\cdot t^2.
\]
Extend the coordinate derivations to a splitting field of the cubic
\[
 P(d)=b\cdot(U+d\cdot V)+C\cdot a\cdot d\cdot(x^2-d\cdot y^2),\qquad b=1-d^2.
\]
Since \(P(0)=U\), all roots are nonzero. Put \(Z=q\cdot\partial_q-r\cdot\partial_r\). A root with \(Z(d)=0\) contributes zero in the sum below. For any remaining root \(d\), \(b\ne0\). The first factor below vanishes by \(P(d)=0\), so we can trade the two squares for a multiple of \(U\cdot V\) by expanding
\[
 \left(U+d\cdot V+\frac{C\cdot a\cdot d\cdot(x^2-d\cdot y^2)}{b}\right)\cdot\left(U+d^{-1}\cdot V+\frac{C\cdot a\cdot(y^2-d\cdot x^2)}{b}\right)=0.
\]
This gives \(F=H_d(x,y,z,t)\), where
\[
\begin{aligned}
 H_d&=x^6+y^6+z^3+\lambda\cdot t^2\\
    &\quad+C\cdot(x\cdot y^3\cdot z+x\cdot y\cdot z^2+x\cdot z\cdot t)\\
    &\quad+\big(B\cdot(x^4+y^4)+E\cdot x^2\cdot y^2\big)\cdot z,\\
 \lambda&=1-(d+d^{-1})\cdot h^3,\\
 B&=\frac{C^2\cdot d^2}{b^2},\qquad E=-\frac{C^2\cdot d\cdot(1+d^2)}{b^2}.
\end{aligned}
\]
This identity holds **before** imposing \(F=0\). See [`Resolvent.lean`](Resolvent.lean).

## Integration at fixed slope

For a root with \(Z(d)\ne0\), set \(\phi_d=(x,y,z,t,h,d)\). In the original coordinate order \((x,y,p,a,q,r)\), expansion along the first four rows gives
\[
 \det(D\phi_d)=-2a\cdot 3p^2\cdot
 \det\begin{pmatrix}
 r/p^2 & q/p^2\\
 \partial_q d & \partial_r d
 \end{pmatrix}
 =6a\cdot Z(d).
\]
Thus we have coordinate derivations in this chart. Take the common constant field of the first four, so \(h,d\) are coefficients. The variables \(x,y,z,t\) are algebraically independent over that field. Indeed, differentiating a polynomial relation of least degree in a variable on which it depends would give a nonzero relation of smaller degree.

By Vieta's formula, counting roots with multiplicity,
\[
 \prod_d d=U/V,\qquad \sum_d\frac{Z(d)}d=\frac{Z(U/V)}{U/V}=6.
\]
To cancel both factors of six we use the density \(x^3\cdot z/(36\cdot d)\). Since \(H_d\) has weighted degree at most \(6<1+1+2+3\), [weighted integration](../../docs/04-explicit-constructions.md#412-integration-on-variable-levels) supplies a rational field \(T\) in the four moving variables satisfying
\[
 T(H_d)=0,\qquad \operatorname{div}T=\frac{x^3\cdot z}{36\cdot d}.
\]
Consequently \(w_d=T/H_d^2\) has divergence \(x^3\cdot z/(36\cdot d\cdot H_d^2)\). Independence makes substitution into the splitting field injective. This is `integrate_sheet` in [`WeightedSheet.lean`](WeightedSheet.lean).

## Adding the three contributions

Extend \(w_d\) by zero in the \(h,d\) directions. By [cofactor transport](../../docs/04-explicit-constructions.md#41-cofactor-transport), pulling back multiplies its divergence by the Jacobian, giving
\[
 6a\cdot Z(d)\cdot\frac{x^3\cdot z}{36\cdot d\cdot H_d^2}
 =\frac{Z(d)}d\cdot\frac{A}{6\cdot F^2}.
\]
For \(Z(d)=0\) take the zero field. Summing over the three roots gives divergence \(A/F^2\). Normalized trace back to the original field commutes with the extended derivations, so the resulting field \(W\) still satisfies \(\operatorname{div}W=A/F^2\). See [`Resolvent.lean`](Resolvent.lean) and [`Solution.lean`](Solution.lean).

## A legal clearing

[`DeckSextic.lean`](DeckSextic.lean) proves that \(F\) is prime, using the specialization \(x^6+(T+1)^6-1\) and Eisenstein at \(T\). The formal conclusion uses [pole reduction](../../formal/lean/HodgeComputer/Constructions/DoubleOctic/PoleReduction.lean). Starting with the least \(m\ge0\) for which \(F^{m+1}\cdot W\) is regular at \((F)\), it reduces the bound to zero by divergence-free corrections. For the resulting field \(W'\), set \(e=\operatorname{div}(F\cdot W')\) and choose a regular \(U_0\) with \(U_0(F)=1\). Then \(L=F\cdot e\cdot U_0-F\cdot W'\) satisfies
\[
 L(F)=A,\qquad \operatorname{div}L=F\cdot\operatorname{div}(e\cdot U_0).
\]
[`Legal.lean`](../../formal/lean/HodgeComputer/Constructions/DoubleOctic/Legal.lean) clears denominators away from \(F\) and extracts homogeneous data for `Submission.certificate`.

## Credits

The original three-deck solution, pencil parameter and primality proof are due to `kejace`. The [instance and sector analysis](why.md) are due to `benediamond` and the project contributors. The [cubic of slopes](../../docs/11-weighted-threefolds.md#integration-using-the-three-slopes) and the [weighted integration argument](../../docs/04-explicit-constructions.md#412-integration-on-variable-levels) are due to `benediamond`. The [`PolynomialCurves`](../../formal/lean/HodgeComputer/Constructions/PolynomialCurves/README.md), [`ResidueCalculus`](../../formal/lean/HodgeComputer/Constructions/ResidueCalculus/README.md) and [`DoubleOctic`](../../formal/lean/HodgeComputer/Constructions/DoubleOctic/README.md) libraries build on work of `fqlx`, Jason Long (`HeadOfNaps`) and `hodgepodgeconjecture`. OpenAI Codex assisted with the construction, Lean implementation and exposition.

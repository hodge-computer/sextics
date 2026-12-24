The curve \(t=0\) is where the two sheets meet. The [solution](../../data/one-reflection-y2-sector/solution.md) clears a product of the 28 bitangents of a moving plane quartic on each sheet. On this section the square root splits, and both degree-204 factors of the denominator become real polynomials.

## A section that splits the square root

Take \((X_0,X_1,X_2,Y_0,Y_1,Y_2)=(it,y,0,ia,b,it)\). Then
\[
 F=y^6+b^6-a^6-2t^6+t^3\cdot y\cdot a\cdot b,
 \qquad R^2=2t^6.
\]
The section is smooth. Indeed, at a singular point put \(m=t^3\cdot y\cdot a\cdot b\). The partial derivatives give \(y^6=b^6=-m/6,\ a^6=m/6,\ t^6=m/4\). Substituting in \(m^6\) forces \(m=0\), hence all coordinates vanish.

The chart in the solution uses \(X_2\) in denominators. We first descend to the cleared polynomial \(L_R\) and only then put \(X_2=0\).

## Factoring the restriction

For \(\delta=\pm\sqrt2\), put \(R=\delta\cdot t^3\) and
\[
 Z=\frac{4t^3-y\cdot a\cdot b}{\delta}-2y^3,
 \qquad (U,V,W)=(Z\cdot b^2,y\cdot a^4,a^3\cdot b^2).
\]
Then
\[
\begin{aligned}
 L_R={}&-2^{22}\cdot t^{102}\cdot Z\cdot(Z^2+4a^6)^9\\
 &\cdot C(U,V)\cdot M(U,V,W),\\
 C(U,V)={}&2U^3-U\cdot V^2-32V^3,\\
 M(U,V,W)={}&1024U^6+64U^5\cdot V+8193U^4\cdot V^2\\
 &+262400U^3\cdot V^3+24576U^2\cdot V^4\\
 &+1048576U\cdot V^5+16777216V^6\\
 &+W^2\cdot(-36856U^4+2560U^3\cdot V\\
 &\qquad +294920U^2\cdot V^2+9438208U\cdot V^3+32768V^4)\\
 &+W^4\cdot(442432U^2+9216U\cdot V+16V^2)\\
 &-1769344W^6.
\end{aligned}
\]
The display uses the product over both choices of \(\delta\). It includes the common factor \(t^{204}\) with its zero set drawn once. At \((t,y,a,b)=(1,1,0,1)\) the sextic vanishes while both factors are nonzero.

## Checking the coefficients

Take a term \(c\cdot z^j\cdot p^k\cdot u^l\cdot K^n\) of the normalized product \(\mathcal H\) in [`PlaneData.lean`](../../data/one-reflection-y2-sector/PlaneData.lean), writing \(K\) for its fourth variable. Put \(d=3k-l\). After the [monomial shifts in `Weights.lean`](../../data/one-reflection-y2-sector/Weights.lean) with [`eH` in `TableWeights.lean`](../../data/one-reflection-y2-sector/TableWeights.lean), the exponent of \(X_2\) is \(40-j+d-2n\). Retain just the terms for which this is zero. The shifted numerator \(2R^2-X_0^3\cdot Y_0\cdot Y_1\cdot y-2R\cdot y^3\) is \(R\cdot Z\). The contribution is therefore
\[
\begin{aligned}
 &c\cdot 2^{57-j-3l}\cdot(-1)^{(84-3j+d)/2}\\
 &\quad{}\cdot t^{102}\cdot Z^j\cdot y^d\cdot a^{84-3j+d}\cdot b^{18-2d}.
\end{aligned}
\]
Collecting by \((j,d)\) gives precisely the expansion above. This polynomial calculation includes \(t=0\).

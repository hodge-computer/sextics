The two spheres are antipodal copies of one real projective section. On each sphere the curve \(X_0=0\) marks where the two square roots in the [solution](../../data/one-reflection-y2-sector/solution.md) coincide. Each root contributes a degree-\(204\) factor from the product of the 28 bitangents of a moving plane quartic.

## Why two spheres appear

The [saved section](../one-reflection-y2-sector.json) has
\[
 (X_0,X_1,X_2,Y_0,Y_1,Y_2)=(x,y,0,ia,ib,2ix).
\]
Put \(\rho=2^6-1=63\). Then
\[
 F=y^6-a^6-b^6-\rho\cdot x^6-x^3\cdot y\cdot a\cdot b,
 \qquad R^2=\rho\cdot x^6.
\]
The coordinate \(y\) cannot vanish at a real projective point. Set \(y=1\). On the ray through a unit direction \((x,a,b)\), the equation becomes
\[
 1-(x^3\cdot a\cdot b)\cdot s^5
   -(\rho\cdot x^6+a^6+b^6)\cdot s^6=0.
\]
The last coefficient is strictly negative. Either sign of the middle coefficient gives exactly one sign change, so there is a unique simple positive root. This identifies the projective section with a smooth sphere, with one lift for each sign of \(y\).

## Factoring the restriction

The chart in the solution divides by \(X_2\). We first form the cleared polynomial \(L_R\) and only then impose \(X_2=0\).

For \(\delta=\pm\sqrt\rho\), take \(R=\delta\cdot x^3\) and set
\[
 Z=\frac{2\rho\cdot x^3+y\cdot a\cdot b}{\delta}-2y^3,
 \qquad (U,V,W)=(Z\cdot b^2,y\cdot a^4,a^3\cdot b^2).
\]
With these variables put
\[
\begin{aligned}
 B&=U^2+4W^2,\\
 G&=U\cdot(U^2+36W^2)-128V^3,\\
 C&=\rho\cdot(U^3+16V^3)+U\cdot V^2,\\
 J&=8\rho^2\cdot G-64\rho\cdot U\cdot V^2-V\cdot B,\\
 M&=J^2-4\rho\cdot(1728\rho^3+1)\cdot W^2\cdot B^2.
\end{aligned}
\]
In particular \(M\) splits into two real cubics in \(U,V,W\). The [display polynomial](../divisors/one-reflection-y2-sector.json) is the product over the two signs of
\[
 L_R=2^{10}\cdot\rho^{12}\cdot x^{102}\cdot Z
 \cdot(Z^2+4a^6)^9\cdot C\cdot M.
\]
The common factor \(x^{204}\) contributes its zero set once. At \((x,y,a,b)=(1,2,1,0)\) the sextic vanishes while both sheet factors are nonzero.

## Checking the coefficients

Take a term \(c\cdot z^i\cdot p^j\cdot u^k\cdot K^l\) of the normalized bitangent product \(H\) in [`PlaneData.lean`](../../data/one-reflection-y2-sector/PlaneData.lean), writing \(K\) for its fourth variable. Put \(d=3j-k\). The [monomial shifts](../../data/one-reflection-y2-sector/Weights.lean) starting at [`eH`](../../data/one-reflection-y2-sector/TableWeights.lean) give exponent \(40-i+d-2l\) on \(X_2\). Retain only terms for which this exponent is zero.

The shifted numerator \(2R^2-x^3\cdot Y_0\cdot Y_1\cdot y-2R\cdot y^3\) equals \(R\cdot Z\). The exponents of \(Y_0,Y_1\) are \(84-3i+d,18-2d\). Substituting \(ia,ib\) gives the contribution
\[
\begin{aligned}
 &c\cdot 2^{40-i-2k}\cdot(-1)^{k+51-(3i+d)/2}\cdot\rho^{17-k}\\
 &\quad{}\cdot x^{102}\cdot Z^i\cdot y^d\cdot a^{84-3i+d}\cdot b^{18-2d}.
\end{aligned}
\]
Collecting by \((i,d)\) gives the expansion of \(L_R\) above, including at \(x=0\).

The two reflections in the [solution](../../data/holdout-q2/solution.md), due to Jason Long (`HeadOfNaps`), give two degree-\(42\) denominators. Both have real equations on this section, even though the second reflection uses a primitive cube root of unity \(\omega\). They share the curve \(X_1=0\).

## Why both equations are real

On the [saved section](../holdout-q2.json) write
\[
 (X_0,X_1,X_2,Y_0,Y_1,Y_2)=(ix,a,c,iy,\rho\cdot a,c),
 \qquad \rho=\tfrac12.
\]
Put \(u=a^2,\ h=c^2,\ r=x^3\cdot y\) and \(\alpha=1+\rho^6=65/64\). Then
\[
 F=-x^6-y^6+\alpha\cdot u^3+2h^3+\rho\cdot u\cdot r+\rho\cdot u^2\cdot h.
\]
For \(k=1,\omega\), the Taylor resultant \(H\) in the solution uses
\[
 \begin{aligned}
 M&=(1+k^2)\cdot h,& N&=k\cdot h,\\
 J&=\rho\cdot u\cdot r,& L&=\alpha\cdot u^3,& K&=k^2\cdot\rho\cdot u^2.
 \end{aligned}
\]
The weights of \((M,N,J,L,K)\) are \((1,1,3,3,2)\). Scaling by \(k^2\) preserves \(H\) because its weight is \(21\). This replaces \(M,N,K\) by \(s\cdot h,h,\rho\cdot u^2\), where \(s=k^2+k\) is \(2\) or \(-1\). The other two inputs stay fixed.

## One cubic evaluated twice

Set
\[
 G(U,V,W)=\alpha\cdot U^3+\rho\cdot U^2\cdot W+V^3-3V\cdot W^2+\rho\cdot r\cdot U.
\]
Let \(P_s\) be the resultant of its linear, quadratic and cubic Taylor terms at \((u,s\cdot h,h)\). After the scaling above, the cubic of the solution is \(G(u\cdot X,Y,Z)\), expanded at \((1,s\cdot h,h)\). Scaling the first increment by \(u\) multiplies the resultant by \(u^{1\cdot 2\cdot 3}\). This polynomial identity holds even at \(u=0\). Thus
\[
 D_k=4a^{12}\cdot P_s,\qquad D=16a^{24}\cdot P_2\cdot P_{-1}.
\]
The viewer follows the common coordinate factor once and evaluates the two degree-\(30\) resultants separately. Although \(X_2=Y_2\) makes the first summand of the target vanish on this plane, the displayed denominator clears the sum of the fields on the fourfold.

To see that neither resultant vanishes identically, take \(a=1,\ c=y=0,\ x^6=\alpha\). Then \(F=0\) and both Taylor expansions are at \((1,0,0)\). In the increments \((l,m,n)\), the linear equation gives \(\rho\cdot n=-3\alpha\cdot l\). The quadratic term becomes \(-3\alpha\cdot l^2\), forcing \(l=n=0\). The cubic term then gives \(m^3=0\), so there is no common projective zero.

## Smoothness of the section

At a singular point, \(a=0\) forces all four coordinates to vanish. Otherwise normalize \(a=1\). The other partial derivatives give \(c=0\) or \(c^4=-1/12\), and either \(x=y=0\) or \(x^3=y/4,\ y^4=1/48\). Hence \(|r|+2|h|<1\), contradicting \(6\alpha+r+2h=0\) from the derivative in \(a\).

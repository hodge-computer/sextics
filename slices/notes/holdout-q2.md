The two reflections in the [solution](../../data/holdout-q2/solution.md), due to Jason Long (`HeadOfNaps`), give two degree-\(42\) denominators. On this section both have real equations, including the one obtained with a primitive cube root of unity \(\omega\). Both vanish along \(a=0\).

## Why both equations are real

Take \((X_0,X_1,X_2,Y_0,Y_1,Y_2)=(ix,a,c,iy,a,c)\). Put \(u=a^2,\ h=c^2,\ r=x^3\cdot y\). Then
\[
 F=-x^6-y^6+2u^3+2h^3+u\cdot r+u^2\cdot h.
\]
For \(k=1,\omega\), the Taylor resultant \(H\) in the solution uses
\[
 (M,N,J,L,K)=((1+k^2)\cdot h,k\cdot h,u\cdot r,2u^3,k^2\cdot u^2).
\]
It has weight \(21\) for weights \((1,1,3,3,2)\). Scaling by \(k^2\) preserves \(H\) and replaces this tuple by
\[
 (s\cdot h,h,u\cdot r,2u^3,u^2),
 \qquad s=k^2+k\in\{2,-1\}.
\]
Even though \(c=d\) in the notation of the solution, we retain both endpoint denominators from its common clearing.

## One cubic evaluated twice

Set
\[
 G(U,V,W)=2U^3+U^2\cdot W+V^3-3V\cdot W^2+r\cdot U.
\]
Let \(P_s\) be the resultant of its linear, quadratic and cubic Taylor terms at \((u,s\cdot h,h)\). After the scaling above, the cubic of the solution is \(G(u\cdot X,Y,Z)\), expanded at \((1,s\cdot h,h)\). Scaling the first increment by \(u\) multiplies the resultant by \(u^{1\cdot 2\cdot 3}\). This polynomial identity holds even at \(u=0\). Thus
\[
 D_k=4a^{12}\cdot P_s,\qquad D=16a^{24}\cdot P_2\cdot P_{-1}.
\]
The viewer follows the common factor once and evaluates each degree-\(30\) resultant separately. At \(a=1,\ c=y=0,\ x^6=2\), the sextic vanishes and both resultants equal \(-216\).

## Smoothness of the section

At a singular point, \(a=0\) forces all four coordinates to vanish. Otherwise normalize \(a=1\). The other partial derivatives give \(c=0\) or \(c^4=-1/6\), and either \(x=y=0\) or \(x^3=y/2,\ y^4=1/12\). Hence \(|r|+2|h|<6\), contradicting \(6+r+2h=0\) from the derivative in \(a\).

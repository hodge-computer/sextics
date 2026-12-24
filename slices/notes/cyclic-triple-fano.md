The highlight comes from the hyperplane \(X_1=0\) and the \(240\) exceptional curves on a moving degree-one del Pezzo surface. Eight of those curves are real. A nonreal curve can still contribute a real point where it meets its conjugate.

On the sphere covering the saved slice, the numerical trace gives **18 closed loops**, including the hyperplane cut, and **152 isolated point marks**. These counts describe the sampling. Small features can escape it.

## From paths to exceptional curves

Write \((a,b,T)=(X_0,X_1,X_2)\) and \((x,y,z)=(Y_0,Y_1,Y_2)\). As in the [solution](../../data/cyclic-triple-fano/solution.md), replace \(T^3\) by \(Z\) in \(F\) and multiply each term of total \(Y\)-degree \(2j\) by \(S^j\). Call the result \(H\). Hold \(b,x,y,z\) fixed and take the path
\[
\begin{aligned}
a(t)&=a+u\cdot t,\\
S(t)&=1+v\cdot t+w\cdot t^2,\\
Z(t)&=T^3+r\cdot t+s\cdot t^2+\ell\cdot t^3.
\end{aligned}
\]
Let \(f_i\) be the coefficient of \(t^i\) in \(H\) along the path. The displayed denominator is the weighted resultant
\[
D=R(f_1,\ldots,f_6).
\]
At a point of \(F=0\) it vanishes exactly when a nonconstant path of this form stays on \(H=0\).

For \(b=0\), take weighted scaling by \(1+t\) with weights \(1,2,3\). For \(b\ne0\) on the saved slice, a path with \(u=0\) would lie in a smooth elliptic fiber of the anticanonical pencil. No such nonconstant polynomial path exists, since it would extend to a map from the projective line. So we can use \(a(t)\) as the parameter. Homogenizing with \(b\) makes \(S,Z\) binary forms of degrees two and three. Conversely every such graph through the point gives a path.

These graphs are the exceptional curves. Each has anticanonical degree one and hence self-intersection \(-1\) by adjunction. Conversely an exceptional curve misses the base point of the pencil. Otherwise a pencil member through a second point of the curve would have to contain it, impossible since members are integral by ampleness and degree one. Thus the curve maps isomorphically to the base.

## Why the degree is 492

The weights of \((u,v,w,r,s,\ell)\) are \((1,1,2,1,2,3)\). Substitute \(w=W^2,\ s=U^2,\ \ell=L^3\). The ordinary resultant of six general weighted forms after this substitution is the twelfth power of \(R\), up to a constant.

Indeed the incidence over the projective torus is irreducible, with six independent conditions at a fixed point. A generic tuple in its image has one simple zero. Two points with different weight-one ratios impose twelve conditions with ten parameters. With the same ratios the second point adds at most three parameters and the forms of degrees three through six still separate them. In the chart \(u=1\) one can prescribe the other five coordinates in successive equations, giving full rank. Boundary strata with a weight-one coordinate present have smaller dimension with the same six conditions. With only weight two, only weight three or both present there are respectively \(3,2,5\) conditions on strata of dimensions \(1,0,2\). Thus the only divisor comes from the torus, with twelve simple lifts at its generic point.

It follows that \(R\) has degree \(60/i\) in equation \(i\) and scaling exponent \(60/j\) in each jet of weight \(j\). Scaling the six ambient coordinates, give the six jets exponents \((1,0,0,3,3,3)\) so each \(f_i\) scales in degree six. Hence
\[
\begin{aligned}
\deg D
&=360\sum_{i=1}^6\frac1i-60\left(1+3+\frac32+\frac33\right)\\
&=492.
\end{aligned}
\]

## Why this denominator clears the field

Let \(g_i\) be the coefficient of \(t^i\) in \(a(t)\cdot S(t)^2\). The equations in the proof are \(f_i+x^4\cdot g_{i-1}+c_i=0\), with \(c_1=0\) and the remaining constants independent. Homogenize these equations with a weight-one variable \(h\), multiplying the two added terms by \(h\) and \(h^i\), respectively. Where \(D\ne0\) there is no solution at infinity. Bézout after the finite free substitution of degree \(12\) gives \(6!/12=60\) affine solutions counted with multiplicity. The incidence over the generic ambient point is irreducible since the first equation solves for one jet and the remaining equations solve for the five constants. Thus the normalized field trace used in the proof averages all \(60\) solutions.

For \(d=u,v,r\), put
\[
U_d=\frac{1}{60D}\left.\frac{d}{d\lambda}
R\bigl((f_i+\lambda\cdot d\cdot g_{i-1})_{i=1}^6\bigr)
\right|_{\lambda=0}.
\]
Substitute \(h=\lambda\cdot d\) in the homogenized equations and divide their weighted resultant by \(D\). This gives the product of \(1-\lambda\cdot d\) over the \(60\) affine solutions. Indeed, eliminating \(h-\lambda\cdot d\) by the ordinary resultant product formula gives equality of twelfth powers, and both sides equal one at zero. Comparing linear terms gives the mean \(\overline d=-x^4\cdot U_d\), independently of the constants. This cancels the division by \(x\) in the proof. With \(E_Y\) the Euler field in the \(Y\) coordinates, the resulting primitive is \(W=-L/F\), where
\[
\begin{aligned}
L=x^3\cdot\Bigl(&T^2\cdot U_u\cdot\partial_a
 +\tfrac13 U_r\cdot\partial_T\\
 &+\tfrac12 T^2\cdot U_v\cdot E_Y\Bigr).
\end{aligned}
\]
The trace identities give \(L(F)=A\) and \(\operatorname{div}L=0\). The same scaling gives degrees \(-4,-5,-2\) for \(U_u,U_v,U_r\). Thus \(D\cdot L\) has polynomial entries of degree \(493\).

To see that \(D\) is coprime to the irreducible \(F\), take \(Y=i\sqrt{\sigma}\cdot(1,0,0)\), rescale \(S\) by \(\sigma\) and center \(P=Z+k\cdot a^3/2\), with \(k=5/7\). We obtain
\[
P^2=S^3-(1-k^2/4)\cdot a^6-b^6.
\]
There are finitely many graphs. Their binary forms \(P,S\) are coprime by squarefreeness of the sextic. Linearizing gives \(2P\cdot\delta P=3S^2\cdot\delta S\), so \(P\mid\delta S\) forces both variations to vanish. At \((a,b)=(0,1)\) the fiber is smooth. Choose \(T^3\) outside the finitely many graph values and \(\sigma^3=1+T^6\ne0\). This gives a point on \(F=0\) with \(D\ne0\).

Thus \(F\cdot W=-L\) is regular at the generic point of \(F=0\). The pole bound in the solution can be taken to be zero, and \(\operatorname{div}(F\cdot W)=0\). Its normalized field is exactly \(L\), with \((D,D\cdot L)\) a homogeneous clearing. There is no minimality claim.

## Why the real trace works

The saved phases make \(X\) real and \(Y\) purely imaginary. Completing the square excludes \(Y=0\). Write \(Y=i\sqrt S\cdot(p,q,r)\) with \(p^6+q^6+r^6=1\), absorbing the scale into \(S\). Center \(Z\) by adding \(k\cdot(a^3-(a\cdot q\cdot r+b\cdot p\cdot q)\cdot S)/2\), obtaining \(P\). The equation is
\[
\begin{aligned}
P^2={}&S^3+(e\cdot a^2+f\cdot a\cdot b+g\cdot b^2)\cdot S^2\\
 &+(c\cdot a^3\cdot b+d\cdot a^4)\cdot S\\
 &-(1-k^2/4)\cdot a^6-b^6.
\end{aligned}
\]
For \(0\le k\le5/7\), weighted AM–GM bounds the absolute values of \(c,d,e,f,g\) by \(0.365,0.203,0.439,0.620,0.081\), respectively. At a singular point \(P=0\). Normalize \(\max(|a|,|b|,\sqrt{|S|})=1\). In the derivative for a variable attaining the maximum, its pure power dominates all other terms. This proves smoothness throughout the deformation.

For a real base point normalize \(a^6+b^6=1\). The cubic in \(S\) has quadratic and linear coefficients bounded in absolute value by \(1.14,0.46\) and constant term \(-h\) with \(h\ge171/196\). Its discriminant is bounded above by
\[
\begin{aligned}
 &-27h^2+(18\cdot1.14\cdot0.46+4\cdot1.14^3)\cdot h\\
 &\quad+1.14^2\cdot0.46^2+4\cdot0.46^3<0.
\end{aligned}
\]
Hence every real base point has smooth elliptic fiber. Replacing \(h\) by \(h+P^2\) preserves the bound, so each real \(P\) determines a unique real \(S\).

The tracer follows all \(240\) graphs from \(k=0\). They continue uniquely since their normal bundles are \(\mathcal O(-1)\) and the count is constant. It follows the eight real graphs separately and tests each nonreal graph for real intersections with its conjugate.

The cyclic quotient is due to `rbajaj5`. The calculation uses the normalized trace construction of `fqlx`.

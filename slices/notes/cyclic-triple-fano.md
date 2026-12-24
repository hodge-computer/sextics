Each bright loop winds around a torus. On the [saved section](../cyclic-triple-fano.json) put \(X=(0,b,T)\) and \(Y=i\cdot(p,0,q)\). The equation becomes
\[
                   b^6+T^6=p^6+q^6.
\]
Normalize both sides to one, then project radially onto the unit sphere. This identifies the surface with the product of two smooth ovals. The divisor restricts the direction \([b:T]\) to a finite set and leaves the second oval free.

## Which loops appear?

Write \(M=T^6,\ N=b^6\) and put
\[
 Q(M,N)=M^3-225M^2\cdot N-405M\cdot N^2-243N^3.
\]
Up to a nonzero constant, the denominator on this section is
\[
 D=M^4\cdot N^{12}\cdot(M+N)^{33}\cdot(M+9N)^6
      \cdot(M-3N)^9\cdot Q^6 .
\]
Consequently \(b=0\) and \(T=0\) each give one direction. The ratio \(M/N=3\) gives two more. The cubic \(Q(t,1)\) has exactly one positive root by Descartes’ rule of signs, giving another two. Every direction selects two antipodal points on the first oval. Thus there are twelve disjoint loops on the sphere cover, paired under the antipodal map.

## From paths to exceptional curves

The target numerator \(A=X_0\cdot X_2^2\cdot Y_0^3\) vanishes identically on this plane. We form the denominator on the fourfold before restricting it to the plane. The loops therefore record the zeros of that particular clearing. They make no claim about which poles are necessary on the plane.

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

For \(b=0\), take weighted scaling by \(1+t\) with weights \(1,2,3\). For \(b\ne0\) on this section, a path with \(u=0\) lies in the smooth elliptic fiber \(Z^2=(p^6+q^6)\cdot S^3-b^6\). No such nonconstant polynomial path exists, since it would extend to a map from the projective line. So we can use \(a(t)\) as the parameter. Homogenizing with \(b\) makes \(S,Z\) binary forms of degrees two and three. Conversely every such graph through the point gives a path.

With \(Y\) fixed, completing the square and rescaling gives a diagonal sextic in \(\mathbb P(1,1,2,3)\), a smooth degree-one del Pezzo surface. The graphs are its exceptional curves. Each has anticanonical degree one and hence self-intersection \(-1\) by adjunction. Conversely an exceptional curve misses the base point of the pencil. Otherwise a pencil member through a second point of the curve would have to contain it, impossible since members are integral by ampleness and degree one. Thus the curve maps isomorphically to the base.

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

The factorization on this section gives \(D\ne0\) when \(M=N=1\). Since \(F\) is irreducible, it is coprime to \(D\). Thus \(F\cdot W=-L\) is regular at the generic point of \(F=0\). The pole bound in the solution can be taken to be zero, and \(\operatorname{div}(F\cdot W)=0\). Its normalized field is exactly \(L\), with \((D,D\cdot L)\) a homogeneous clearing. There is no minimality claim.

## Factoring the resultant on this section

Set \(a=y=0\). Although \(a\) vanishes at the starting point, it varies along the path as \(u\cdot t\). Completing the square gives
\[
 H(P(t))=\bigl(Z(t)+\tfrac{5}{14}u^3\cdot t^3\bigr)^2
       +\tfrac{171}{196}u^6\cdot t^6+N-(M+N)\cdot S(t)^3 .
\]
Here \(P(t)=(a(t),S(t),Z(t))\). Work first with \(T\ne0\). The first three equations uniquely prescribe the centered cubic as \(T^3\cdot C(t)\), where \(C\) is the truncation through degree three of
\[
 \left(1+\frac{M+N}{M}\cdot(S(t)^3-1)\right)^{1/2}.
\]
Define \(G_j(v,w)=[t^j]\bigl((M+N)\cdot S(t)^3-M\cdot C(t)^2\bigr)\) for \(j=4,5,6\). The remaining forms, up to sign, are
\[
                   G_4,\qquad G_5,\qquad G_6-\tfrac{171}{196}u^6.
\]

For the multiplicities, subtract the prescribed values from \(r,s,\ell\) and eliminate the translated jets successively, in order of increasing weight. These triangular changes preserve the weighted resultant. Indeed, adding a weighted polynomial in earlier variables to a jet, or a homogeneous multiple of an earlier equation to a later one, preserves the common-zero locus in coefficient space. The irreducible equation of that locus therefore changes by a scalar. This scalar is a polynomial unit in the amount added and is one at zero.

The first three rows now give \(2T^3\) times the translated jets. Removing these scalars gives a factor \((2T^3)^{60+30+20}\), proportional to \(M^{55}\). In the ordinary resultant computing the twelfth power, the three coordinate equations have exponents \(1,2,3\). Their elimination raises the resultant in \(u,v,W\), with \(w=W^2\), to the sixth power. Since only the last equation involves \(u\), through \(u^6\) with constant coefficient, eliminating \(u\) gives a further sixth power of the binary resultant. Thus up to constant factors
\[
 D=M^{55}\cdot \operatorname{Res}_{v,W}\bigl(G_4(v,W^2),G_5(v,W^2)\bigr)^3.
\]

The odd weight forces \(v\mid G_5\). Removing \(v\) and setting \(v=1\) gives the binary resultant as \(\alpha\cdot\beta^2\), with the square from \(w=W^2\). Expansion of the truncated square root and the \(4\times4\) Sylvester determinant of two quadratics give
\[
 \begin{aligned}
 \alpha&=G_4(0,1)=\frac{3(M+N)\cdot(M-3N)}{4M},\\
 \beta&=\operatorname{Res}_w\bigl(G_4(1,w),G_5(1,w)\bigr)\\
 &=\frac{81N^2\cdot(M+N)^5\cdot(M-3N)\cdot(M+9N)\cdot Q}{4096M^8}.
 \end{aligned}
\]
Substituting into \(M^{55}\cdot\alpha^3\cdot\beta^6\) gives the displayed factorization. It extends to \(T=0\) by polynomial identity.

The cyclic quotient is due to `rbajaj5`. The calculation uses the normalized trace construction of `fqlx`.

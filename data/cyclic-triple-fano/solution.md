# Weighted Taylor directions on a degree-one del Pezzo surface

Fix the direction of \((Y_0,Y_1,Y_2)\) and use the two symmetries to replace the scale of this triple by its square and \(X_2\) by its cube. This leaves three moving coordinates of weights \(1,2,3\). Their weights add to six, so a weighted polynomial path has exactly enough coefficients to prescribe the six positive Taylor coefficients of a sextic. A shift of these coefficients gives the divergence identity in [§2.4B](../../docs/02-explicit-constructions.md#weighted-taylor-directions).

## The two substitutions

Write \((x,y,a,b,z,T)=(Y_0,Y_1,X_0,X_1,Y_2,X_2)\), in the coordinate order of the proof, and \(k=5/7\). Introduce \(S,Z\) of weights two and three, respectively. With \(b,x,y,z\) as parameters put
\[
\begin{aligned}
H(a,S,Z)={}& Z^2+k\cdot\bigl(a^3+(a\cdot y\cdot z+b\cdot x\cdot y)\cdot S\bigr)\cdot Z\\
 &+a^6+b^6+(x^6+y^6+z^6)\cdot S^3\\
 &+k\cdot\bigl(a^3\cdot b\cdot x\cdot y\cdot S+(a^2\cdot x\cdot y\cdot z^2+a\cdot b\cdot y^3\cdot z)\cdot S^2\bigr).
\end{aligned}
\]
Then \(F=H(a,1,T^3)\) and the source is \(A=a\cdot T^2\cdot x^3\). The identity \(H(a,S,Z;cY)=H(a,c^2 S,Z;Y)\) explains the role of \(S\). For fixed \(Y\), the equation is a sextic in \(\mathbb P(1,1,2,3)\) with coordinates \((a,b,S,Z)\), the degree-one del Pezzo model. Only the affine polynomial calculation will be needed.

## A simple point of the six equations

Use six unknowns \(q=(u,v,w,r,s,\ell)\) and the path
\[
P(t)=(a+u\cdot t,\ 1+v\cdot t+w\cdot t^2,\ T^3+r\cdot t+s\cdot t^2+\ell\cdot t^3).
\]
Write its first two components as \(a(t),S(t)\). Impose vanishing of the coefficients of \(t,\ldots,t^6\) in
\[
H(P(t))+t\cdot x^4\cdot a(t)\cdot S(t)^2+\sum_{j=2}^6 c_j\cdot t^j .
\]
The point \((x,y,a,b,z,T)\) varies freely in affine space. The constant coefficient is \(F\), with no vanishing condition. The \(c_j\) are independent parameters held constant under all six coordinate derivations. The formal definitions are in [`DelPezzo.lean`](DelPezzo.lean) and [`JetLift.lean`](JetLift.lean).

At \((x,y,a,b,z,T)=(0,1,0,0,0,1)\), take \(q=(1,0,0,0,0,0)\). The polynomial before adding the \(c_j\) is \(2+k\cdot t^3+t^6\), so take \(c_3=-k,\ c_6=-1\) and all other \(c_j=0\). The Jacobian \(J\) in the six unknowns, with equations in increasing order, is
\[
\begin{pmatrix}
0&3&0&2&0&0\\
0&0&3&0&2&0\\
3k&0&0&0&0&2\\
0&0&0&k&0&0\\
0&0&0&0&k&0\\
6&0&0&0&0&k
\end{pmatrix}.
\]
Its determinant is \(9k^2(3k^2-12)=-115425/2401\). [`JetLift.lean`](JetLift.lean) checks an explicit inverse. Localizing at the Jacobian determinant therefore gives a nonzero étale algebra. Flatness over the integral parameter ring preserves nontriviality at the generic point. We can therefore work with a simple solution in a finite separable extension of the ambient function field with the \(c_j\) adjoined.

## Why the divergence cancels

Extend the coordinate derivations to this field and set \(E=x\partial_x+y\partial_y+z\partial_z\). The first equation gives
\[
H_a\cdot u+H_S\cdot v+H_Z\cdot r=-x^4\cdot a
\]
at \((a,1,T^3)\). Since \(EF=2H_S\) and \(\partial_T F=3T^2\cdot H_Z\), the field
\[
B=6T^2\cdot u\cdot \partial_a+3T^2\cdot v\cdot E+2r\cdot \partial_T
\]
satisfies \(B(F)=-6x\cdot A\).

For the other identity let \(G_a,G_S,G_Z\) denote the partials of \(H+t\,x^4\cdot a\cdot S^2\) evaluated along \(P(t)\). Their degrees in \(t\) are at most \(5,4,3\). The columns of \(J\) are the positive coefficients of
\[
t\cdot G_a,\quad t\cdot G_S,\quad t^2\cdot G_S,\quad t\cdot G_Z,\quad t^2\cdot G_Z,\quad t^3\cdot G_Z.
\]
Let \(N\) drop the first entry of a column and append zero. Differentiating the equations gives
\[
\begin{aligned}
J\,\partial_a q&=-NJ e_1,\\
J\bigl(Eq+2v e_2+2w e_3\bigr)&=-2NJ e_2,\\
J\,\partial_T q&=-3T^2 NJ e_4.
\end{aligned}
\]
Here \(e_i\) are the coordinate vectors in the displayed column order. In the middle equation radial differentiation acts on the coefficients of the form as a variation of the second component by \(2S(t)\), since the perturbation \(x^4 a S^2\) has the same rescaling law as \(H\). Its constant term contributes the factor two on the right.

The higher jets satisfy \(NJ e_3=J e_2,\ NJ e_5=J e_4,\ NJ e_6=J e_5\). Thus the third, fifth and sixth diagonal entries of \(J^{-1}NJ\) vanish. The trace of \(-6T^2 J^{-1}NJ\) is zero, so
\[
6T^2\partial_a u+3T^2(Ev+2v)+2\partial_T r=0 .
\]
This is `weighted_trace` in [`JetField.lean`](JetField.lean). As \(\operatorname{div}E=3\), it follows that \(\operatorname{div}B=3T^2\cdot v=B(x)/x\). Consequently
\[
V=\frac{B}{6x},\qquad V(F)=-A,\qquad \operatorname{div}V=0,\qquad
\operatorname{div}\frac{V}{F}=\frac{A}{F^2}.
\]
The extra power of \(x\) in the perturbation has supplied precisely the factor needed for this division. The same module proves these identities by the product rule.

## Descent to the ambient field

Take the normalized field trace of \(V/F\) componentwise. It commutes with the six derivations, so the traced field has the same divergence. To remove the auxiliary parameters, write the trace as \(M/d\) over the polynomial ring and clear denominators. The resulting identity is
\[
F^2\bigl(d\,\operatorname{div}M-M(d)\bigr)=d^2\cdot A .
\]
Some coefficient of \(d\) in the six ambient variables is a nonzero polynomial in the parameters. Choose complex values at which it remains nonzero. [`JetDescent.lean`](JetDescent.lean) thus supplies a rational field \(W\) in the original coordinates with \(\operatorname{div} W=A/F^2\).

## Pole reduction and homogeneous extraction

The sextic is prime by [`CyclicDomain.lean`](CyclicDomain.lean). It is monic in \(x\), and setting \((y,a,b,z,T)=(0,0,h+1,0,i)\), where \(i^2=-1\), gives \(x^6+(h+1)^6-1\), Eisenstein at \(h\). Work in the local ring at \((F)\). Choose any bound \(m\ge0\) such that \(F^{m+1}\cdot W\) is regular there. [`PoleReduction.lean`](../../formal/lean/HodgeComputer/Constructions/DoubleOctic/PoleReduction.lean) reduces this bound to zero by adding divergence-free corrections, one step per unit of the bound. In particular, when \(m=0\) we keep the original primitive. Write \(W\) for the resulting primitive, so that \(F\cdot W\) is regular. Put \(e=\operatorname{div}(FW)\) and choose a regular field \(U\) with \(U(F)=1\), using a partial derivative of \(F\) nonzero modulo \(F\). Then
\[
L=F\cdot e\cdot U-F\cdot W,\qquad L(F)=A,\qquad
\operatorname{div} L=F\cdot \operatorname{div}(e\cdot U).
\]
All six components of \(L\) and the divergence quotient are regular there.

[`Legal.lean`](../../formal/lean/HodgeComputer/Constructions/DoubleOctic/Legal.lean) and [`HomogeneousCertificate.lean`](../../formal/lean/HodgeComputer/Constructions/ResidueCalculus/HomogeneousCertificate.lean) clear a common denominator outside \((F)\) and extract homogeneous data \(D,N\) of the required degrees with \(D\ne0\), \(\gcd(F,D)=1\), \(N(F)=A\cdot D\) and \(D\cdot\operatorname{div}N-N(D)=F\cdot Q\). These identities give the required cleared defect \(F^2\cdot Q\). [`Certificate.lean`](Certificate.lean) assembles the argument. [`Solution.lean`](Solution.lean) returns the certificate to the prescribed coordinate order.

## Credits

The cyclic quotient and the earlier free-line calculation are due to `rbajaj5`. The generic lifting and normalized trace use the work of `fqlx` on [`reflection-coupled-fano`](../reflection-coupled-fano/solution.md) and [the central holdout](../holdout/solution.md), including the shared [`ResidueCalculus`](../../formal/lean/HodgeComputer/Constructions/ResidueCalculus/README.md) library. Jason Long (`HeadOfNaps`) contributed fraction derivations. Benjamin E. Diamond supplied the problem and certificate formalism. OpenAI Codex assisted `benediamond` with the weighted direction argument, Lean formalization and exposition, using Lean and mathlib.

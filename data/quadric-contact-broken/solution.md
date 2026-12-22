# A cubic resultant in three moving coordinates

Write the coordinates as \((x,a,c,y,b,d)\). The target is \(A=a^2\cdot x\cdot y\cdot(x^2-y^2)\). We keep \(a,b\) fixed, so the factor \(a^2\) can pass through the divergence. The other two factors suggest the coordinates \(S=2(x^2+y^2)\) and \(T=4x\cdot y\). Their Jacobian is \(16(x^2-y^2)\), leaving a source proportional to \(T\).

## The cubic

Put \(r=a\cdot b\). Introduce a third coordinate \(Z\) by scaling \(c,d\) together by \(\sqrt Z\). With \(r,c,d\) as parameters, the resulting cubic is
\[
\begin{aligned}
G(S,T,Z)={}&14S^3+7S\cdot T^2
 +280S\cdot(r^2+r\cdot c\cdot d\cdot Z+c^2\cdot d^2\cdot Z^2)\\
&+20T\cdot r\cdot(c^2+2d^2)\cdot Z
 +112(c^6+d^6)\cdot Z^3.
\end{aligned}
\]
Indeed \(G(S,T,1)=112(F-a^6-b^6)\). Homogenize \(G\) and [keep the homogenizing coordinate fixed](../../docs/02-explicit-constructions.md#keeping-one-coordinate-fixed). The [directional resultant](../../docs/02-explicit-constructions.md#a-directional-resultant) gives a divergence-free field sending \(G\) to \(42T\). Its denominator is the resultant of the three nonconstant Taylor terms of \(G\) in the moving directions.

At \(Z=1\) write the field as \((B,C,L)/H\), with \(H\) the resultant normalized by \(H(2,0,0,1,0)=2220967984329916416\) in the order \(S,T,r,c,d\). To differentiate the third component, note that replacing \(Z\) by \(\lambda\cdot Z\) in \(G\) replaces \(c,d\) by \(\sqrt{\lambda}\cdot c,\sqrt{\lambda}\cdot d\). The field in the original third coordinate acquires a factor \(\lambda\). Thus, writing \(E=c\cdot\partial_c+d\cdot\partial_d\), the two identities at \(Z=1\) are
\[
\begin{aligned}
B\cdot G_S+C\cdot G_T+L\cdot G_Z&=42T\cdot H,\\
\partial_S(B/H)+\partial_T(C/H)+(1+E/2)(L/H)&=0.
\end{aligned}
\]

## The field on the sextic

Set \(\delta=x^2-y^2\) and
\[
U=x\cdot\partial_x-y\cdot\partial_y,\qquad
V=-y\cdot\partial_x+x\cdot\partial_y.
\]
On functions of \(S,T\) these act as \(4\delta\cdot\partial_S,4\delta\cdot\partial_T\). Scaling \(c,d\) rescales \(Z\) with weight two, so \(56E(F)=G_Z\). Use the denominator and numerator field
\[
D=6H,\qquad
W=a^2\cdot(B\cdot U+C\cdot V+2\delta\cdot L\cdot E).
\]
Then
\[
W(F)=\frac{a^2\cdot\delta}{28}\cdot 42T\cdot H=A\cdot D.
\]
Since \(U,V,E\) have divergences \(0,0,2\), the second identity gives \(\operatorname{div}(W/D)=0\). The quotient in the cleared identity is zero.

## Computing the field

[§2.4B](../../docs/02-explicit-constructions.md#a-directional-resultant) gives all four polynomials from one resultant. Write \(f_1,f_2,f_3\) for the terms of positive degree in the increment \(v\) at \((S,T,1)\). Define
\[
R_i(\epsilon)=\operatorname{Res}_v\big(
f_1+\epsilon\cdot T\cdot v_i,\,
f_2+\epsilon\cdot v_T\cdot v_i,\,
f_3/7\big).
\]
The common scale is immaterial. With the normalization above,
\[
H=R_i(0)/256,\qquad
(B,C,L)_i=7R_i'(0)/256.
\]
The factor \(7\) is \(42/3!\). Dividing the last form by seven changes both expressions by the same constant.

[`Resultant.lean`](Resultant.lean) generates these polynomials from the three Taylor terms. For weights \(2,2,2,1,1\) on \(S,T,r,c,d\), they have degrees \(42,40,40,38\), respectively. Thus \(D\) has degree \(42\) and the six entries of \(W\) have degree \(43\).

[`Proof.lean`](Proof.lean) verifies both identities directly after clearing denominators. On \(d=1\) substitute \(T=t\cdot c,\ r=u\cdot c\). Each polynomial then involves only \(S,t,u,c^2\) up to a single factor of \(c\) fixed by parity. Kronecker encoding in [`Tables.lean`](Tables.lean) reduces the two identities to integer equalities. [`Lift.lean`](Lift.lean) uses homogeneity to recover the full polynomial identities, and [`Transport.lean`](Transport.lean) applies the chain rule to transport them to \(F\).

On the line \((1,a,1,0,0,0)\), the sextic retains degree six and \(D\) is a nonzero constant by the chosen normalization. Every nonconstant factor of \(F\) retains its degree on this line, which proves coprimality. [`Assembly.lean`](Assembly.lean) uses this line and the differential identities to verify the strict certificate in [`Solution.lean`](Solution.lean).

The cubic coordinates are due to Jason Long (`HeadOfNaps`) with ChatGPT assistance. OpenAI Codex assisted with the resultant calculation and formalization.

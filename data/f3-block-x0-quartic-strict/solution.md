# A contact conic for a ternary sextic

Write \(x=X_0,\ y=X_1,\ z=Y_0\). The cubic \(p(u,v,w)=u^3+v^3+w^3+u\cdot v\cdot w\) satisfies
\[
p(s\cdot t,s^2,t^2)=(s^3+t^3)^2.
\]
The conic \(u^2=v\cdot w\) therefore pulls back in the squared coordinates to the divisor
\[
D=x^4-y^2\cdot z^2.
\]
Use the degree-five numerator with nonzero components
\[
6\cdot(N_x,N_y,N_z)=
\bigl(z\cdot(x^2\cdot z^2-y^4),\,2x\cdot y\cdot z^3,\,-2x^3\cdot y^2\bigr).
\]
Only \(p(x^2,y^2,z^2)\) contributes to \(N(F)\). Differentiating and factoring gives
\[
\begin{aligned}
N(F)&=\left(x^3\cdot z^3-\frac53\cdot x\cdot y^4\cdot z\right)\cdot D,\\
N(D)&=\frac23\cdot x\cdot z^3\cdot D
     =D\cdot\operatorname{div}N.
\end{aligned}
\]
The first identity gives the coefficient \(-5/3\) in \(A\). [`Solution.lean`](Solution.lean) verifies both identities with \(Q=0\). The quartic \(D\) is nonzero and independent of \(X_2\), in which \(F\) is monic, so the two are coprime.

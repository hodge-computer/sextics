# A field tangent to the contact quadric

Put \(u=X_0^2,\ w=Y_0^2,\ x=X_1^2\), and write \(L=u-2w,\ D=L+x\). The terms of \(F\) involving these variables form the cubic
\[
p=L^3+D\cdot Q,\qquad Q=2u^2+3u\cdot w+5w^2+7u\cdot x+12w\cdot x+13x^2.
\]

Take
\[
N=-2Y_0\cdot L\cdot\partial_{X_0}+X_0\cdot x\cdot\partial_{Y_0}.
\]
Since \(N(x)=0\), we have
\[
N(D)=N(L)=-4X_0\cdot Y_0\cdot D=D\cdot\operatorname{div}N.
\]
Thus \(N/D\) has zero divergence. The remaining sixth powers in \(F\) are constant along \(N\), so differentiating \(p\) gives
\[
\begin{aligned}
\frac{N(F)}D&=N(Q)-4X_0\cdot Y_0\cdot(3L^2+Q)\\
&=X_0\cdot Y_0\cdot(-36u^2+56u\cdot w-44w^2-50u\cdot x+28w\cdot x-28x^2)\\
&=A.
\end{aligned}
\]

The quadric \(D\) is nonzero and coprime to \(F\) since it omits \(X_2\) and \(F\) is monic in \(X_2\). The cubic numerator gives quotient zero in the cleared identity verified by `witness` in [`Solution.lean`](Solution.lean).

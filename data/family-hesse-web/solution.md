# Three conjugate tangents to a Hesse cubic

Set \(u=X_0^2,\ w=Y_0^2,\ x=X_1^2,\ a=u+w\). The part of \(F\) involving these variables is
\[
G=u^3+w^3+x^3-2u\cdot w\cdot x.
\]
For each root of \(C^3+2C^2-4=0\), the line \(a+C\cdot x=0\) is [tangent to the cubic](why.md) at \(u=w\). Take the product of these three linear forms as denominator,
\[
D=a^3-2a^2\cdot x+4x^3.
\]
We can work over \(\mathbb Q\) throughout by using the following numerator, with all unlisted components zero.
\[
\begin{aligned}
N(X_0)&=\frac{Y_0}{18}\cdot(2u\cdot x\cdot a+3w\cdot a^2-6x^3),\\
N(Y_0)&=\frac{X_0}{18}\cdot(2w\cdot x\cdot a+3u\cdot a^2-6x^3),\\
N(X_1)&=\frac{X_0\cdot Y_0\cdot X_1}{9}\cdot a\cdot(3a-2x).
\end{aligned}
\]
Differentiation gives
\[
\begin{aligned}
N(F)=N(G)&=X_0^3\cdot Y_0^3\cdot D,\\
N(D)&=X_0\cdot Y_0\cdot a^2\cdot D,\qquad
\operatorname{div}N=X_0\cdot Y_0\cdot a^2.
\end{aligned}
\]
Thus the quotient is zero. The sextic \(D\) is coprime to \(F\) since \(D\) omits \(X_2\) and the coefficient of \(X_2^6\) in \(F\) is \(2\). [`Solution.lean`](Solution.lean) checks the expanded degree-seven numerator in [`witness.json`](witness.json).

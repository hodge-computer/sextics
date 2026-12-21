# A two-term target from a fixed denominator

Write \(x=X_0,\ y=Y_0,\ t=X_1\) and \(u=x^2,\ w=y^2,\ h=t^6,\ L=u+w\). The identity
\[
L^3-\tfrac12\cdot p=\tfrac18\cdot u\cdot(2u+5w)^2
\]
for the binary block \(p\) suggests \(D=L^3+h/2\). Then \(D-F/2\) loses its \(t\)-term and retains the displayed square factor in the binary block.

To see where the target comes from, write \(M=348N\). Its only nonzero components are
\[
\begin{aligned}
M_x&=-10x\cdot t\cdot y\cdot L^2,\\
M_y&=t\cdot\bigl(L^2\cdot(30u+29w)+12h\bigr),\\
M_t&=-t^2\cdot y\cdot L\cdot(4u-5w).
\end{aligned}
\]
Differentiating gives
\[
\begin{aligned}
M(D)&=6t\cdot y\cdot L\cdot(20u+29w)\cdot D=D\cdot\operatorname{div}M,\\
M(F)&=12t\cdot y\cdot w\cdot(29w-u)\cdot D.
\end{aligned}
\]
Dividing by \(348D\) gives a divergence-free field with derivative \(A\) on \(F\). This supplies the combination with coefficient \(-1/29\) without isolating either summand.

The numerator components have degree seven and the certificate quotient is zero. The nonzero sextic \(D\) omits \(X_2\), in which \(F\) is monic. [`Solution.lean`](Solution.lean) checks the field in [`witness.json`](witness.json).

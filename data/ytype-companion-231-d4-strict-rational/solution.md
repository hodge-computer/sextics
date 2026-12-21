# A cube minus a square

Put \(x=X_0,\ y=Y_0,\ z=Y_1\) and \(u=x^2,\ w=y^2\). With \(L=u+w,\ H=u\cdot y\), the three-variable part of \(F\) is \(L^3+z^6-H^2\). As in the [companion example](../ytype-companion-fiberA-d4-strict-rational/solution.md), take the quartic factor of \(L^3+z^6\),
\[
D=L^2-L\cdot z^2+z^4.
\]
The three nonzero components of \(N\) are
\[
\begin{aligned}
N_x&=z\cdot\bigl(w\cdot(L-z^2)+z^4\bigr)/14,\\
N_y&=x\cdot y\cdot z\cdot(L-z^2)/7,\\
N_z&=-x\cdot(u-2w)\cdot L/14.
\end{aligned}
\]
Now \(v=N/D\) gives
\[
v(H)=\tfrac17\cdot x\cdot y\cdot z,\qquad
v(L^3+z^6)=\tfrac97\cdot x\cdot w\cdot z\cdot L.
\]
Subtracting \(2H\cdot v(H)\) leaves \(x\cdot w\cdot z\cdot(9L-2u)/7=A\).

Both \(N(D)/D\) and \(\operatorname{div}N\) equal \(x\cdot z\cdot(u+4w-z^2)/7\), so the degree-one field has zero divergence and the quotient vanishes. The nonzero quartic \(D\) omits \(X_1\), in which \(F\) is monic. [`Solution.lean`](Solution.lean) verifies the certificate.

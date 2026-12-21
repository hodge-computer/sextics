# A Hessian field with one component zero

Write \(x=X_0,\ y=Y_1,\ u=x^2,\ w=y^2\). The two ternary blocks of \(F=P+Q\) are cubics \(P(u)\) and \(Q(w)\) with coefficients in \(\mathbb Q[X_1,Y_0]\) and \(\mathbb Q[X_2,Y_2]\), respectively. Let \(B\) be the Euler field in \(X_1,Y_0\), and \(E\) the Euler field in \(X_2,y,Y_2\). In particular,
\[
B(P)=6P-2u\cdot P',\qquad E(Q)=6Q.
\]
A prime denotes differentiation in the squared variable. We will keep \(x\) fixed. The derivative of \(F\) then determines the coefficient of \(E\), leaving one scalar identity to check for the divergence.

## The two cubic identities

For a cubic \(f(t)=a\cdot t^3+b\cdot t^2+c\cdot t+d\), use its discriminant \(\Delta_f\) and put
\[
\begin{aligned}
h_f&=c^2-3b\cdot d,\\
H_f&=(b^2-3a\cdot c)\cdot t^2+(b\cdot c-9a\cdot d)\cdot t+h_f,\\
T_f&=3H_f'\cdot f-2H_f\cdot f'.
\end{aligned}
\]
These satisfy \(T_f^2=4H_f^3-27\Delta_f\cdot f^2\). The difference
\[
G=H_P^3\cdot\Delta_Q\cdot Q^2-H_Q^3\cdot\Delta_P\cdot P^2
\]
has bidegree \((24,24)\) in the two blocks. With \(a,b,c,d\) now the coefficients of \(P\), put
\[
\begin{aligned}
K&=(b\cdot c^2-6b^2\cdot d+9a\cdot c\cdot d)\cdot u+2c^3-9b\cdot c\cdot d+27a\cdot d^2,\\
L&=u\cdot(b\cdot u^2+2c\cdot u+3d),\\
W&=\frac{K\cdot H_Q^3\cdot P^2-3\Delta_Q\cdot Q^2\cdot H_P^2\cdot L}{G},\\
J&=\frac{h_P\cdot H_P\cdot H_Q\cdot T_Q}{G}.
\end{aligned}
\]
The key calculation is that the function
\[
S=6W-6u\cdot\partial_u W+u\cdot P\cdot(2Q'\cdot J+6Q\cdot\partial_w J)
\]
satisfies
\[
\begin{aligned}
G\cdot S&=P\cdot H_Q^3\cdot(B(P)\cdot K-6u^3\cdot\Delta_P)
-18u\cdot\Delta_Q\cdot Q^2\cdot H_P^2\cdot(u\cdot c+3d),\\
P\cdot S-B(P)\cdot W&=6u^3.
\end{aligned}
\]
Both identities can be checked in the two indeterminates \(u,w\), keeping the eight coefficients independent. For the first, multiply by \(G\) and replace each \(G^2\cdot\partial_t(M/G)\) by \(G\cdot\partial_t M-M\cdot\partial_t G\). For the second, multiply by \(G\) and substitute the first line. In particular the derivatives in \(S\) introduce no double pole along \(G=0\).

## The field and its divergence

Take
\[
v=\frac{1}{36x}\cdot\left(
-6y\cdot W\cdot B+\frac{y\cdot P}{Q}\cdot S\cdot E
+2u\cdot P\cdot J\cdot(y\cdot Q'\cdot E-3Q\cdot\partial_y)
\right).
\]
The last derivation kills \(Q\). The second cubic identity gives
\[
v(F)=\frac{y}{6x}\cdot(P\cdot S-B(P)\cdot W)=x^5\cdot y=A.
\]
The bidegrees of \(W,S,J\) are \((0,0),(0,0),(-8,-4)\). Hence \(B(W)=-2u\cdot\partial_u W\) and \(E(J)=-4J\). Using \(\operatorname{div}B=2\) and \(\operatorname{div}E=3\), the product rule gives
\[
\begin{aligned}
\frac{36x}{y}\cdot\operatorname{div}v
&=-12W+12u\cdot\partial_u W-2\frac{P}{Q}\cdot S
-2u\cdot P\cdot(2Q'\cdot J+6Q\cdot\partial_w J)\\
&=-2S-2\frac{P}{Q}\cdot S=-\frac{2F}{Q}\cdot S.
\end{aligned}
\]
Thus the divergence contributes a second factor of \(F\) to the defect at \(q=1\).

## Clearing denominators

Set \(D=36x\cdot Q\cdot G\), of degree \(55\). The formula for \(G\cdot S\) shows that \(N=D\cdot v\) is polynomial, with components of degree \(56\). The quotient in the cleared equation is
\[
C=D^2\cdot\operatorname{div}v/F=-2y\cdot D\cdot(G\cdot S).
\]
On setting all variables except \(x\) to one, \(F\) becomes \(14x^6+28x^4+58x^2+634\). The specialized \(D\) has degree thirteen and is coprime to this sextic by the Euclidean algorithm. Since \(F\) retains its full degree, so does every factor of \(F\), proving coprimality over \(\mathbb C\).

In [`PExplicitWitnessDefinitions.lean`](PExplicitWitnessDefinitions.lean), `V`, `U1` and `R0` are \(G\cdot W,\ Q\cdot G\cdot J,\ G\cdot S\). The [`BinaryCubic` identities](../../formal/lean/HodgeComputer/Constructions/BinaryCubic/README.md) give the radial calculation in [`PEllipticAmbientActualScalar.lean`](PEllipticAmbientActualScalar.lean). [`PEllipticAmbientActualEquations.lean`](PEllipticAmbientActualEquations.lean) transports it from the chart to the homogeneous field, and [`PDenseP0.lean`](PDenseP0.lean) verifies the complex certificate.

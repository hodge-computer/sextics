# A contact field with two first integrals
In three variables define
\[
r=z_0^3+2\cdot z_0^2\cdot z_1+3\cdot z_0\cdot z_1^2+5\cdot z_1^3,
\]
\[
Q=z_0^5+2\cdot z_0^4\cdot z_1+3\cdot z_0^3\cdot z_1^2+5\cdot z_0^2\cdot z_1^3+7\cdot z_0\cdot z_1^4+11\cdot z_1^5+z_2^5,
\qquad f=r^2+z_2\cdot Q.
\]
The Hamiltonian field \(W=(-r_{z_1},r_{z_0},0)\) has zero divergence and annihilates both \(r\) and \(z_2\). With \(g=W(Q)\), it satisfies \(W(f)=z_2\cdot g\).

## Couple the two polarized copies without changing the field
Set \(U=X+Y\), \(V=X-Y\), and
\[
F=f(U)+f(V)+1000003\,r(U)r(V),\quad
A=g(U)-g(V),\quad D=U_2\cdot V_2=X_2^2-Y_2^2.
\]
The coupling is large and genuinely mixed, but both contact fields annihilate it because they preserve their respective \(r\)'s. Define
\[
N_X=\frac{V_2\cdot W(U)-U_2\cdot W(V)}2,\qquad
N_Y=\frac{V_2\cdot W(U)+U_2\cdot W(V)}2.
\]
In polarized coordinates this is \((V_2\cdot W(U),-U_2\cdot W(V))\). Its derivative of \(F\) is \(A\cdot D\), its divergence is zero, and it annihilates \(D\). This proves the strict certificate, with the expanded witness recorded in [`witness.json`](witness.json) and checked in [`Solution.lean`](Solution.lean).

## Independent geometric and target checks
The coupling coefficient vanishes modulo \(1000003\), so reduction at that prime recovers the uncoupled control. This makes finite-field comparison a useful way to study the deformation. Smoothness and primitivity are separate questions from the certificate identity proved here; neither follows from the rendered surface.

The lesson is precise: a coupling built from common first integrals can preserve the rational field even when it destroys visible separation. Arbitrary mixed couplings do not share this property.

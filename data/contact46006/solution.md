# Start with a plane contact presentation
In three variables \(z\), the retained sextic has form
\[
f=h^2+C\cdot k,\qquad h=z_0^3+2\cdot z_2^3,
\]
where
\[
C=z_1^3+5\cdot z_1^2\cdot z_2-22\cdot z_1\cdot z_2^2-56\cdot z_2^3.
\]
Take the polynomial field \(W=\nabla C\times\nabla h\). A cross product of gradients has zero divergence and annihilates both \(C\) and \(h\). Therefore
\[
W(f)=C\cdot W(k)=C A_C,\qquad W(C)=0,\qquad \operatorname{div}W=0.
\]
The contact presentation is doing all the work: it turns the derivative of the sextic into a multiple of the contact divisor.

## Polarize two copies
Let \(U=X+Y\), \(V=X-Y\). The six-variable instance is
\[
F=f(U)+f(V),\quad A=A_C(U)-A_C(V),\quad D=C(U)C(V).
\]
The involution \(Y\mapsto-Y\) exchanges \(U,V\), making \(F,D\) even and \(A\) odd. In the original coordinate slots the numerator is
\[
N_X=\frac{W(U)C(V)-W(V)C(U)}2,\qquad
N_Y=\frac{W(U)C(V)+W(V)C(U)}2.
\]
These are vector identities with three components each.

## Verification and scope
In \((U,V)\) coordinates, the two field components are \(W(U)C(V)\) and \(-W(V)C(U)\). Their derivative of \(F\) is \(A\cdot D\); their divergence is zero; and they annihilate \(D\). Linear coordinate transport preserves those statements. Thus the certificate is strict.

The construction requires the special contact presentation \(f=h^2+C\cdot k\). It does not establish such a presentation for an arbitrary plane sextic, nor solve every target on the polarized fourfold. The expanded tuple in [`witness.json`](witness.json) serves the specific Hamiltonian target difference and preserves its exact plane data, with the full certificate verified in [`Solution.lean`](Solution.lean).

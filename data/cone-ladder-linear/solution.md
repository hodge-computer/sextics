# A hyperplane certificate from the contact ladder

## How this example arose

The mathematical sequence began with contact presentations, rather than a search for a hyperplane denominator for this prescribed target. A cubic-contact construction used \(f=h^2+C\cdot k\). A subsequent quartic construction used \(f=c\cdot e^3+P_4\cdot k_2\), with \(e\) a conic, and the field \(\nabla P_4\times\nabla e\).

The quartic step was recorded as a test of a contact-and-twist criterion developed from earlier positive and negative examples. The resulting field both supplied a certificate and identified the target it served.

The next observation was that the same identity does not depend on \(P\) having degree four. For \(f=c\cdot e^3+P\cdot k\), it works for each \(1\leq\deg P\leq5\), with \(\deg k=6-\deg P\). The field determines the served target \(A=Y_0\cdot(\nabla P\times\nabla e)(k)\). The hyperplane case is one specialization of that degree ladder.

The equation displayed here is a simple representative, obtained by choosing \(e=X_0^2\), \(P=X_1-X_2\), and \(k=X_1^5+X_2^5\). Thus its target and certificate come from the construction together; the degree-one pole is a consequence of that choice, not a condition imposed on a previously unsolved tuple.

## A hyperplane contact presentation
In the \(X\) variables put
\[
e=X_0^2,\qquad P=X_1-X_2,\qquad k=X_1^5+X_2^5,\qquad f=e^3+P\cdot k.
\]
The six-variable sextic is \(F=f(X)+f(Y)\). The vector field
\[
W=\nabla P\times\nabla e=(0,-2\cdot X_0,-2\cdot X_0)
\]
annihilates both \(P\) and \(e\) and has zero divergence. Consequently \(W(f)=P\cdot W(k)\).

## A passive odd multiplier
Multiply the field by \(Y_0\), keeping its components in the \(X\) slots. Then
\[
D=X_1-X_2,\qquad
N=(0,-2\cdot X_0\cdot Y_0,-2\cdot X_0\cdot Y_0,0,0,0),
\]
\[
A=Y_0\cdot W(k)=-10\cdot X_0\cdot Y_0\cdot (X_1^4+X_2^4).
\]
Since the field differentiates none of the \(Y\) variables, the second sextic copy and the multiplier are passive. We obtain \(N(F)=A\cdot D\), \(N(D)=0\), and \(\operatorname{div}N=0\). These are the strict equations with a degree-one denominator and degree-two numerator.

## Why the pole is legal
The contact presentation does not make \(P\) a component of the smooth sextic: on \(P=0\), the surviving cubic-power and second-block terms are not identically zero. The independent legality checks are retained with the record. The construction relies on \(W\) preserving the contact data; it does not assert that every sextic admits a hyperplane certificate or that a small pole makes the target Jacobian-trivial.

## The retained numerator

In the fixed order \(X_0,X_1,X_2,Y_0,Y_1,Y_2\), the nonzero components are shown below; omitted components are zero. These are the literal rational tuple in [`witness.json`](witness.json), checked in [`Solution.lean`](Solution.lean).

\[
\begin{aligned}
N_{1}&=- 2\cdot X_{0}\cdot Y_{0}\\
N_{2}&=- 2\cdot X_{0}\cdot Y_{0}
\end{aligned}
\]

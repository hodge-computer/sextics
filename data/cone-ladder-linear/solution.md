# A linear denominator from a contact presentation

For \(I=\{X_1,X_2\}\), both target monomials have \(\deg_I A+|I|=4+2=6\). The [Euler formula](../../docs/04-explicit-constructions.md#42-euler-and-nambu-fields) uses the whole binary sextic in that pair. We can use just one linear factor.

Write \(F=f(X)+f(Y)\), where
\[
f(X)=e^3+P\cdot k,\qquad e=X_0^2,\qquad P=X_1-X_2,\qquad k=X_1^5+X_2^5.
\]
The [contact construction](../../docs/04-explicit-constructions.md#43-perfect-power-contact-and-its-source-surface) uses the field
\[
W=\nabla P\times\nabla e=(0,-2X_0,-2X_0).
\]
It has zero divergence and kills both \(e\) and \(P\), so \(W(f)=P\cdot W(k)\). Take \(D=P\) and the quadratic numerator \(N=(Y_0\cdot W,0,0,0)\), with the three components of \(W\) in the \(X\) slots. Then
\[
N(F)=A\cdot D,\qquad A=Y_0\cdot W(k)=-10X_0\cdot Y_0\cdot(X_1^4+X_2^4).
\]
Both \(N(D)\) and \(\operatorname{div}N\) vanish. The restriction of \(F\) to the hyperplane \(D=0\) is \(X_0^6+f(Y)\), so \(D\) is coprime to \(F\). This is the zero-quotient certificate checked in [`Solution.lean`](Solution.lean).

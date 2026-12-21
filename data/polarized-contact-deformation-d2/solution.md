# Adding a multiple of the denominator

Let \(F_0,A_0\) be the [coupled example](../polarized-contact-coupled-d2/solution.md). With \(U=X+Y,\ V=X-Y\), its denominator and cubic numerator are
\[
D=U_2\cdot V_2=X_2^2-Y_2^2,\qquad
N(U)=V_2\cdot W(U),\qquad N(V)=-U_2\cdot W(V),
\]
where
\[
W(z)=(-2z_0^2-6z_0\cdot z_1-15z_1^2,\ 3z_0^2+4z_0\cdot z_1+3z_1^2,\ 0).
\]
They satisfy \(N(F_0)=A_0\cdot D\) and \(N(D)=\operatorname{div}N=0\).

Keep this field and put \(F=F_0+s\cdot D\cdot Y_1^4\) with \(s=101000303\). The product rule gives
\[
N(F)=D\cdot\bigl(A_0+4s\cdot Y_1^3\cdot N(Y_1)\bigr),\qquad
N(Y_1)=\frac{V_2\cdot W_1(U)+U_2\cdot W_1(V)}2.
\]
The expression in parentheses is exactly the new sextic target \(A\). Since \(F\equiv F_0\pmod D\), we still have \(\gcd(D,F)=1\). The quotient remains zero, as checked for the expanded tuple in [`witness.json`](witness.json) by [`Solution.lean`](Solution.lean).

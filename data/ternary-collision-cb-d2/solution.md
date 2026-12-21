# Triple contact on \(X_1=0\)

Put \(a=X_0,\ b=Y_0,\ x=X_1^2,\ D=a^2-b^2-x\). The ternary block is \(-2x^3+D\cdot K\), with
\[
K=-3a^4-2a^2\cdot x+a^2\cdot b^2-x^2-b^4.
\]
Use the field
\[
v=\tfrac12\cdot b\cdot\partial_a+a\cdot\partial_b
+\frac{2x}{5D}\cdot(b\cdot\partial_a+a\cdot\partial_b).
\]
The derivation in parentheses kills both \(x\) and \(D\), so the rational summand has zero divergence. The polynomial part also has zero divergence and sends \(D\) to \(-a\cdot b\). Since \(v(x)=0\),
\[
v(F)=D\cdot v(K)-a\cdot b\cdot K=A.
\]
Thus \(N=D\cdot v\) is the cubic numerator of [`witness.json`](witness.json), supported on \(a,b\), and the quotient is zero. The nonzero quadric \(D\) is coprime to \(F\) since it omits \(X_2\), in which \(F\) is monic. [`Solution.lean`](Solution.lean) verifies these claims.

# Triple contact on \(X_0=0\)

Set \(a=X_1,\ b=Y_0,\ u=X_0^2,\ D=a^2-b^2-u\). The [contact identity](why.md) writes the ternary block as \(4u^3+D\cdot K\), where
\[
K=3u^2+2u\cdot a^2-4u\cdot b^2+a^4-7a^2\cdot b^2+3b^4.
\]
The field
\[
v=-\tfrac1{34}\cdot(40b\cdot\partial_a+15a\cdot\partial_b)
-\frac{19u}{34D}\cdot(b\cdot\partial_a+a\cdot\partial_b)
\]
fixes \(u\). Both summands are divergence-free because the last derivation also kills \(D\). The first summand gives \(v(D)=-25a\cdot b/17\), so
\[
v(F)=D\cdot v(K)-\tfrac{25}{17}\cdot a\cdot b\cdot K=A.
\]
Multiplying by \(D\) recovers the cubic numerator in [`witness.json`](witness.json), with all four other components zero. The quotient is zero. The nonzero quadric omits \(X_2\), in which \(F\) is monic. [`Solution.lean`](Solution.lean) checks the result.

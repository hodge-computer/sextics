# Averaging two conjugate fields

Put \(u=X_0^2,\ v=Y_0^2\) and write \(F=p+H+K\), where
\[
p=u^3+2u^2\cdot v+3u\cdot v^2+5v^3
\]
and \(H,K\) are the binary blocks in \((X_1,Y_1)\) and \((X_2,Y_2)\), respectively. The Hessian of \(p\), up to scale, splits as
\[
H_p=5u^2+39u\cdot v+21v^2=5R\cdot S,\qquad
R=u+r\cdot v,\quad S=u+s\cdot v,
\]
where \(r,s=(39\pm\sqrt{1101})/10\). Taking \(\alpha=(2/3-s)/(r-s)\) gives
\[
p=\alpha\cdot R^3+(1-\alpha)\cdot S^3.
\]

Replace \(X_0,Y_0\) by \(R,S\), with Jacobian \(J=4(s-r)\cdot X_0\cdot Y_0\). For \(d=\alpha\cdot R^3+H\), take
\[
E=\frac R3\cdot\partial_R+\frac{X_1}6\cdot\partial_{X_1}+\frac{Y_1}6\cdot\partial_{Y_1},
\qquad b=\frac{X_1^2\cdot X_2^2}{4(s-r)}.
\]
Then \(E(F)=E(d)=d\). Since \(\operatorname{div}E=2/3\) and \(E(b)=b/3\), the field \((b/d)\cdot E\) has zero divergence. Its [cofactor transport](../../docs/04-explicit-constructions.md#41-cofactor-transport) \(P/d\) sends \(F\) to \(J\cdot b=A\).

Conjugation exchanges \(r,s\) and fixes \(F,A\). Averaging the two fields preserves both identities and gives the rational certificate
\[
\frac{P\cdot\bar d+\bar P\cdot d}{2D},\qquad
D=d\cdot\bar d=H^2+p\cdot H+\frac{H_p^3}{9909}.
\]

The norm \(D\) has degree twelve with \(X_1^{12}\) coefficient \(4\). Since \(D\) omits \(X_2\) and \(F\) has leading coefficient \(11\) in \(X_2\), they are coprime. The averaged numerator has degree thirteen and the quotient is zero, as verified by `witness` in [`Solution.lean`](Solution.lean).

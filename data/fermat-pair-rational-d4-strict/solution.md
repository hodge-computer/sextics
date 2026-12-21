# From a sextic denominator to a quartic

Put \(x=X_0,\ y=X_1,\ B=X_2\cdot Y_0\), so \(A=x^3\cdot y\cdot B\).
[Diamond, Lemma 3.6](https://arxiv.org/pdf/2603.29157#page=20) gives the [subset Euler field](../../docs/02-explicit-constructions.md#22-euler-and-nambu-fields)
\[
E=x\cdot\partial_x+y\cdot\partial_y,\qquad
D_6=E(F)=6(x^6+y^6),\qquad v_6=\frac{A}{D_6}\cdot E.
\]
Then \(v_6(F)=A\). Since \(E(A)=4A\), \(\operatorname{div}E=2\) and \(E(D_6)=6D_6\), the product rule gives
\[
\operatorname{div}v_6=\frac{A}{D_6}\cdot(4+2-6)=0.
\]

We can lower the degree by changing the numerator. Factor \(x^6+y^6=(x^2+y^2)\cdot D\) and take
\[
D=x^4-x^2\cdot y^2+y^4,\qquad
N=\frac{B}{6}\cdot\bigl(y\cdot(x^2-y^2)\cdot\partial_x+x^3\cdot\partial_y\bigr).
\]
Differentiating gives
\[
N(F)=B\cdot\bigl(x^5\cdot y\cdot(x^2-y^2)+x^3\cdot y^5\bigr)=A\cdot D.
\]
Also \(N(D)=D\cdot\operatorname{div}N\), since both sides equal \(x\cdot y\cdot B\cdot D/3\). Thus \(N/D\) has degree one and zero divergence, and the quotient in the certificate is zero.

Both denominators are nonzero and independent of \(X_2\), in which \(F\) is monic. Hence each is coprime to \(F\). The quartic field is checked in [`Solution.lean`](Solution.lean).

Four is optimal. Suppose a certificate had denominator of degree at most three. Multiplying numerator and denominator by a suitable power of \(x\), we can assume \(\deg D=3\). Reducing the certificate equation modulo \(F\) gives \(A\cdot D-N(F)=H\cdot F\). Add \((H/6)\cdot E_{\rm all}\) to \(N\), where \(E_{\rm all}\) is the Euler field in all six variables. This leaves the defect unchanged since \(H/D\) has degree zero. Now \(N(F)=A\cdot D\), so \(F\) must divide \(D\cdot\operatorname{div}N-N(D)\).

Every monomial in \(N(F)\) contains a fifth power. In \(x^3\cdot y\cdot B\cdot D\) that power can only be \(x^5\). Thus \(D=x^2\cdot L\) for a nonzero linear form \(L\), and \(N=(y\cdot B\cdot L/6)\cdot\partial_x\) is forced since no degree-nine monomial contains two distinct fifth powers. But
\[
D\cdot\operatorname{div}N-N(D)=-x\cdot y\cdot B\cdot L^2/3
\]
is a nonzero sextic divisible by \(x\), so it cannot be a multiple of \(F\).

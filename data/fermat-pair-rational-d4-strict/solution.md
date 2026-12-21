# A quartic denominator for a Fermat monomial

Put \(x=X_0,\ y=X_1,\ B=X_2\cdot Y_0\). Keep just the quartic factor in \(x^6+y^6=(x^2+y^2)\cdot D\) and take
\[
D=x^4-x^2\cdot y^2+y^4,\qquad
N=\frac{B}{6}\cdot\bigl(y\cdot(x^2-y^2)\cdot\partial_x+x^3\cdot\partial_y\bigr).
\]
The point of the two terms is that
\[
N(F)=B\cdot\bigl(x^5\cdot y\cdot(x^2-y^2)+x^3\cdot y^5\bigr)=A\cdot D.
\]
Also \(N(D)=D\cdot\operatorname{div}N\), since both sides equal \(x\cdot y\cdot B\cdot D/3\). Thus \(N/D\) has degree one and zero divergence, and the quotient in the certificate is zero.

The denominator is nonzero and independent of \(X_2\), in which \(F\) is monic. Thus \(D\) and \(F\) are coprime. [Diamond’s Lemma 3.6](https://arxiv.org/pdf/2603.29157#page=20) gives a degree-six alternative. The quartic field is checked in [`Solution.lean`](Solution.lean).

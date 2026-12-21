# An infinitesimal rotation

Write \(x=X_0,\ y=Y_0,\ S=x^2+y^2\). The terms in \(F\) involving these variables combine to
\[
S^3+2S\cdot x^2\cdot y^2+5S\cdot
(X_1^2\cdot Y_1^2+X_1\cdot X_2\cdot Y_1\cdot Y_2+X_2^2\cdot Y_2^2).
\]
Take \(D=4S\) and the cubic numerator
\[
N=X_1^2\cdot(x\cdot\partial_y-y\cdot\partial_x).
\]
Since \(N(S)=0\), only the middle term contributes. Thus
\[
N(F)=4S\cdot X_1^2\cdot x\cdot y\cdot(x^2-y^2)=D\cdot A.
\]
Also \(\operatorname{div}N=0\) and \(N(D)=0\), so \(N/D\) is divergence-free and the quotient in [`Solution.lean`](Solution.lean) is zero. The nonzero quadric \(D\) is independent of \(X_1\), in which \(F\) is monic, proving coprimality.

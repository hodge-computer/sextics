# A radial field after completing the square

Put \(x=X_1,\ y=Y_1,\ B=X_2\cdot Y_2\) and
\[
U=x^3,\qquad T=y^3+Y_2^3+\frac12\cdot X_2^2\cdot Y_2,\qquad D=U^2+T^2.
\]
Then \(F-D\) is independent of \(x,y\). To lift radial motion in \(U,T\), use just two components
\[
N_x=\frac{B}{6}\cdot y^2\cdot U,\qquad
N_y=\frac{B}{6}\cdot x^2\cdot T.
\]
Since \(A=B\cdot x^2\cdot y^2\), we get \(N(U)=A\cdot U/2\) and \(N(T)=A\cdot T/2\). Each component contributes \(A/2\) to the divergence. Hence
\[
N(F)=N(D)=A\cdot D=D\cdot\operatorname{div}N.
\]
This gives the degree-seven numerator and zero quotient in [`Solution.lean`](Solution.lean). The nonzero sextic \(D\) is coprime to \(F\) since it omits \(X_0\), in which \(F\) is monic.

The trace description follows by factoring \(D\) over \(\mathbb Q(i)\). For \(P=U+i\cdot T\) and \(H_P=P_y\cdot\partial_x-P_x\cdot\partial_y\), the field \(N/D\) is the average of \(\frac{B}{18i\cdot P}\cdot H_P\) and its conjugate.

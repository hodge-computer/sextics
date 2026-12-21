# A cube with two prescribed contacts

Write \(u=X_0^2,\ w=Y_0^2,\ p=u^3+u^2\cdot w+2u\cdot w^2+3w^3\). For the cube \(C=(2u+9w)^3/243\), the pencil gives
\[
\begin{aligned}
243\cdot(p-C)&=5u^2\cdot(47u+27w),\\
1681p-1701C&=5\cdot(5u+2w)^2\cdot(13u-3w).
\end{aligned}
\]
Use the corresponding coefficients of \(Y_1^6,Y_2^6\) in
\[
D=C+Y_1^6+\lambda\cdot Y_2^6,\qquad \lambda=1681/1701.
\]
Then \(F-D\) loses \(Y_1^6\), and \(\lambda\cdot F-D\) loses \(Y_2^6\).

Seek \(N\) with \(N(F)=A\cdot D,\ N(D)=\lambda\cdot A\cdot D,\ \operatorname{div}N=\lambda\cdot A\), where \(A=X_0^3\cdot Y_0^3\). Although \(D\) is independent of \(X_1,X_2\), the field differentiates the binary block through
\[
X_2\cdot\partial_{X_2}(X_1^6+X_1^3\cdot X_2^3+2X_2^6)=3B,\qquad
B=X_1^3\cdot X_2^3+4X_2^6.
\]

Writing \(L=5u+2w\), a solution of the coefficient equations is \(N=M/51030\) with
\[
\begin{aligned}
M_{X_0}&=Y_0\cdot(2214B-370u^2\cdot w-1485u\cdot w^2+810w^3+270Y_1^6),\\
M_{X_1}&=0,\\
M_{X_2}&=-820X_0^3\cdot X_2\cdot Y_0\cdot L,\\
M_{Y_0}&=X_0\cdot(-492B+1950u^2\cdot w+8735u\cdot w^2-180w^3-1410Y_1^6),\\
M_{Y_1}&=5X_0\cdot Y_0\cdot Y_1\cdot L\cdot(8u+405w),\\
M_{Y_2}&=8405A\cdot Y_2.
\end{aligned}
\]
In \(M(F)\), the terms in \(B\) from \(M(p)\) cancel those from \(M_{X_2}\). Expanding the remaining terms gives \(M(F)=51030A\cdot D\) and \(M(D)/D=\operatorname{div}M=50430A\), as required.

The sextic \(D\) contains \(Y_1^6\) and omits \(X_1\), in which \(F\) is monic. This proves nonvanishing and coprimality. The degree-seven numerator gives quotient zero in the cleared identity verified by `witness` in [`Solution.lean`](Solution.lean).

# Two singular members of a binary cubic pencil

Put \(x=X_0,\ y=Y_0,\ t=X_1,\ u=x^2,\ w=y^2,\ L=u+w\). For \(p=u^3+u^2\cdot w+u\cdot w^2+3w^3\),
\[
\operatorname{disc}(L^3-s\cdot p)=-4s^2\cdot(3s-1)\cdot(17s-27).
\]
Use the two nonzero roots to form
\[
D=L^3+\tfrac13\cdot t^6+\tfrac{27}{17}\cdot B,\qquad B=X_2^6+Y_1^6.
\]
In \(D-s\cdot F\) the first root cancels \(t^6\) and the second cancels \(B\).

With \(D\) fixed, the two strict equations are linear in the coefficients of a degree-seven numerator. A solution, scaled to \(M=306N\), is
\[
\begin{aligned}
M_x&=-4x\cdot t\cdot y\cdot L\cdot(u+4w),\\
M_y&=t\cdot\bigl(L\cdot(12u^2+32u\cdot w+17w^2)+3t^6+27B\bigr),\\
M_t&=-t^2\cdot y\cdot(u-2w)\cdot(u+4w),\\
M_z&=-9z\cdot t\cdot y\cdot u\cdot(u+2w)\qquad(z=X_2,Y_1),\\
M_{Y_2}&=0.
\end{aligned}
\]
The common multiplier of \(X_2,Y_1\) allows us to differentiate \(B\) as a single term. Substitution gives
\[
M(F)=306t\cdot y^5\cdot D,\qquad
M(D)=6t\cdot y\cdot(8u^2+16u\cdot w+17w^2)\cdot D=D\cdot\operatorname{div}M.
\]
Thus \(N/D\) has zero divergence and the quotient is zero. The nonzero sextic \(D\) omits \(Y_2\), in which \(F\) is monic. [`Solution.lean`](Solution.lean) checks this certificate.

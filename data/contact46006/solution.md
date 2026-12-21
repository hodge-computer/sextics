# Contact along three lines

Write \(f=h^2+C\cdot k\) with
\[
\begin{aligned}
h&=z_0^3+2z_2^3,\\
C&=(z_1-4z_2)\cdot(z_1+2z_2)\cdot(z_1+7z_2),\\
k&=z_1^3-10z_1^2\cdot z_2+z_1\cdot z_2^2+120z_2^3.
\end{aligned}
\]
The [contact field](../../docs/02-explicit-constructions.md#23-perfect-power-contact-and-its-source-surface) \(W=\nabla C\times\nabla h\) has zero divergence and annihilates both \(C\) and \(h\). Hence \(W/C\) also has zero divergence and sends \(f\) to \(g=W(k)\).

Put \(U=X+Y,\ V=X-Y\). The field
\[
\left(\frac{W(U)}{C(U)},-\frac{W(V)}{C(V)}\right)
\]
in these coordinates sends \(F=f(U)+f(V)\) to \(A=g(U)-g(V)\). Its divergence is zero in either coordinate system since the change of variables is linear. Clearing \(D=C(U)\cdot C(V)\) gives the numerator in the original coordinates,
\[
\begin{aligned}
N_X&=(W(U)\cdot C(V)-W(V)\cdot C(U))/2,\\
N_Y&=(W(U)\cdot C(V)+W(V)\cdot C(U))/2.
\end{aligned}
\]

The two cubics give a nonzero sextic \(D\), and the quartic field \(W\) gives a degree-seven numerator. The denominator omits \(U_0\), in which \(F\) is monic, so \(\gcd(F,D)=1\). The cleared identity has quotient zero, as checked by `witness` in [`Solution.lean`](Solution.lean).

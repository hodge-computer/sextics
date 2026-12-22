# Two cubic resultants at pole order two

Write the coordinates as \((x,a,c,y,b,d)\). We will keep \(x,y\) fixed throughout. This lets us multiply a divergence-free field by \(x^3\cdot y^3\) without a correction term. Two choices of reflection on the last pair \((c,d)\) then give a strict certificate with denominator degree \(84\).

## Splitting the target

Take \(\omega^2+\omega+1=0\). For \(k=1,\omega\) put
\[
P=x^3\cdot y^3\cdot a^2\cdot b^2,\qquad
\Delta_k=c^2-k^2\cdot d^2,\qquad
\lambda_1=\frac{2+\omega}{3},\qquad \lambda_\omega=\frac{1-\omega}{3}.
\]
The target is
\[
A=P\cdot c^2
=\lambda_1\cdot P\cdot\Delta_1+
\lambda_\omega\cdot P\cdot\Delta_\omega.
\]
The idea of combining endpoint reflections is due to Jason Long (`HeadOfNaps`), with ChatGPT assistance. We treat both summands at once using only \(k^3=1\).

## One cubic in three moving variables

Set
\[
\begin{aligned}
M&=c^2+k^2\cdot d^2,& N&=k\cdot c\cdot d,\\
J&=x^3\cdot y\cdot a\cdot b,& L&=a^6+b^6,&
K&=k^2\cdot a^3\cdot b.
\end{aligned}
\]
If we scale \((a,b)\) by \(t\), the last three quantities scale by \(t^2,t^6,t^4\), respectively. Write \(X=t^2\). The sextic is \(x^6+y^6+g(1,M,N)\), where
\[
g(X,Y,Z)=L\cdot X^3+J\cdot X+K\cdot X^2\cdot Z+Y^3-3Y\cdot Z^2.
\]
Apply the [directional resultant](../../docs/02-explicit-constructions.md#a-directional-resultant) to this cubic with source \(X^2\), moving all three affine coordinates. Equivalently homogenize \(g\) and [keep the homogenizing coordinate fixed](../../docs/02-explicit-constructions.md#keeping-one-coordinate-fixed). At \((1,M,N)\) write \(H\) for the resultant of the linear, quadratic and cubic terms of the Taylor expansion, and \((B,C,T)\) for the three components of the field multiplied by \(H\).

Here are the two polynomial identities we need. Write \(e=J\cdot\partial_J+3L\cdot\partial_L+2K\cdot\partial_K\). Then
\[
\begin{aligned}
&B\cdot(J+3L+2K\cdot N)+C\cdot(3M^2-3N^2)+T\cdot(K-6M\cdot N)=H,\\
&H\cdot(3B+e(B)+\partial_M C+\partial_N T)
=B\cdot e(H)+C\cdot\partial_M H+T\cdot\partial_N H.
\end{aligned}
\]
The first is contraction with the gradient. For the second, changing the base point from \(X=1\) to \(X=r\) is equivalent to replacing \((J,L,K)\) by \((r\cdot J,r^3\cdot L,r^2\cdot K)\) and rescaling the first direction. By the coordinate weights in the book, the resultant acquires a factor \(r^{-6}\) and its first numerator a factor \(r^{-3}\). Thus differentiation of the first component of the field contributes \((3+e)(B/H)\) to the divergence.

[`Resultant.lean`](Resultant.lean) generates the four polynomials by adding \(\epsilon\cdot v_i\cdot(1+v_X)^2\) to the Taylor expansion in the increment \(v\) and taking the constant and linear coefficients in \(\epsilon\) of the resultant. The linear coefficients are divided by \(3!\). It checks the two identities by exact integer arithmetic on \(M=1\), multiplying the second by \(N\) there to use Euler derivatives. For weights \((1,1,3,3,2)\) on \((M,N,J,L,K)\), the four polynomials have degrees \((21,18,19,19)\). [`Endpoint.lean`](Endpoint.lean) uses these weights to recover both identities on the original coordinates. The checks suffice independently of how the polynomials were found.

## The field on the sextic

Use the three fields
\[
E=a\cdot\partial_a+b\cdot\partial_b,\quad
U=c\cdot\partial_c-d\cdot\partial_d,\quad
V=-2k\cdot d\cdot\partial_c+2k^2\cdot c\cdot\partial_d.
\]
On functions of the five coordinates they act as \(2e,2\Delta_k\cdot\partial_M,2\Delta_k\cdot\partial_N\), respectively. The denominator and numerator field for this summand are
\[
D_k=4H,\qquad
W_k=\lambda_k\cdot P\cdot
 (\Delta_k\cdot B\cdot E+C\cdot U+T\cdot V).
\]
The first polynomial identity gives \(2W_k(F)=\lambda_k\cdot P\cdot\Delta_k\cdot D_k\). Since \(E(P)=4P\) and the three divergences are \(2,0,0\), the second gives \(D_k\cdot\operatorname{div}W_k=W_k(D_k)\). These are the calculations in [`Transport.lean`](Transport.lean) and [`Assembly.lean`](Assembly.lean).

Each weight corresponds to two degrees in the sextic variables. Hence \(D_k\) has degree \(42\) and the entries of \(W_k\) have degree \(49\). On the line \((x,1,1,0,0,0)\), the sextic retains degree six while \(H(1,0,0,1,0)=-708588\) is constant. This proves nonvanishing and coprimality since every positive-degree factor of the sextic retains its degree on that line.

Finally [`Solution.lean`](Solution.lean) adds the two certificates. The common denominator is \(D_1\cdot D_\omega\), the numerator is \(D_\omega\cdot W_1+D_1\cdot W_\omega\), and the quotient is zero. OpenAI Codex assisted with the resultant calculation and formalization.

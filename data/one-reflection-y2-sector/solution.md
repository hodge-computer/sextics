# The bitangents of a moving quartic

Write the coordinates as \((x,y,w,a,b,t)\), put \(m=a\cdot b\), and set
\[
\begin{aligned}
g&=x^6+t^6,\\
F&=g+y^6+w^6+a^6+b^6+m\cdot(x^3\cdot y+y^3\cdot w),\\
A&=x^3\cdot m\cdot t.
\end{aligned}
\]
We seek a field \(v\) with \(v(F)-F\cdot\operatorname{div}v=A\). Scaling \(x,t\) together gives a field that almost works. Adjoining a square root of \(-g\) lets us write the error as a cubic on a double plane. The product of the 28 bitangents on each sheet then gives a denominator of degree \(408\) after descent.

## The double plane

Take \(R^2=-g\) and introduce
\[
\ell=\frac{x^3}{2R},\qquad k=\frac{a^4}{b^2\cdot w^2},\qquad
U=w^2,\qquad \xi=\frac{m}{w},\qquad
Z=\frac{R-y^3-\ell\cdot m\cdot y}{U}.
\]
Holding \(\ell,k\) fixed, use \(Z,\xi,y,U\) as the four moving coordinates. Completing the square gives
\[
\begin{aligned}
W&=U-\tfrac12\cdot(Z^2-k\cdot\xi^2),\\
Q&=(Z^2-k\cdot\xi^2)^2-4\xi^4/k
    +8y^3\cdot Z-4y^3\cdot\xi-4\ell^2\cdot y^2\cdot\xi^2,\\
F/U&=W^2-Q/4.
\end{aligned}
\]
Indeed \(k\cdot\xi^2\cdot U^2=a^6\) and \(\xi^4\cdot U/k=b^6\). The terms involving \(Z\) combine by squaring \(U\cdot Z+y^3=R-\ell\cdot m\cdot y\).

Apply [the double-plane construction](../../docs/02-explicit-constructions.md#24a-double-planes-and-the-28-bitangents) with \(S=y\cdot\xi^2\). The plane field \(b_*=-4v_Q(S)\) has divergence zero and sends \(Q\) to \(-4S\). Give it a fourth component
\[
b_U=Z\cdot b_Z-k\cdot\xi\cdot b_\xi.
\]
The resulting field \(B\) fixes \(W\), has zero divergence in the moving coordinates, and satisfies \(B(F/U)=S\).

## Accounting for divergence

In the six original coordinates put
\[
\begin{aligned}
E&=x\cdot\partial_x+t\cdot\partial_t,& Y&=\partial_y,\\
P&=(a\cdot\partial_a+2b\cdot\partial_b)/3,&
T&=w\cdot\partial_w/2+(2a\cdot\partial_a+b\cdot\partial_b)/6.
\end{aligned}
\]
These fields annihilate \(\ell,k\). Their divergences are \(2,0,1,1\). The coordinate derivatives used to lift \(B\) are
\[
\begin{aligned}
D_Z&=\frac{U}{3R}\cdot E,&
D_\xi&=\frac{P}{\xi}+\frac{\ell\cdot w\cdot y}{3R}\cdot E,\\
D_y&=Y+\frac{3y^2+\ell\cdot m}{3R}\cdot E,&
D_U&=\frac{T}{U}+\frac{Z+\ell\cdot m\cdot y/(2U)}{3R}\cdot E.
\end{aligned}
\]
For example, \(E(R)=3R\) and \(P(Z)=-\ell\cdot m\cdot y/U\), so \(D_\xi(Z)=0\). The product rule gives \(\operatorname{div}(t\cdot D_i)=t\cdot\delta_{iU}/U\). Thus the physical divergence of \(t\cdot B\) is \(t\cdot b_U/U\).

Now take
\[
v_R=-\frac{t\cdot m\cdot\ell}{3R}\cdot E+2t\cdot\ell^2\cdot B.
\]
The first term has divergence zero since its coefficient has \(E\)-weight \(-2\). Applied to \(F\) it gives \(A-2t\cdot\ell^2\cdot y\cdot m^2\). The second term contributes
\[
2t\cdot\ell^2\cdot U\cdot B(F/U)=2t\cdot\ell^2\cdot y\cdot m^2
\]
to the strict identity. This cancels the error exactly. In particular the divergence of \(v_R\) is its coefficient of \(T\).

## Clearing the two sheets

In the chart \(\xi=1\) write
\[
z=Z/\xi,\qquad r=y/\xi,\qquad p=r^3,\qquad u=-\ell^2/r.
\]
Let \(H\) be the normalized [bitangent product](../../docs/02-explicit-constructions.md#the-product-of-the-bitangents) at \((z,1,r)\), multiplied by \(k^9/2^{38}\) and with sign fixed by the resultant convention. Write
\[
(b_Z,b_\xi,b_y)=-\frac{1}{12H}\cdot(r\cdot N_A,r\cdot N_B,r^2\cdot N_C),
\qquad N_D=z\cdot N_A-k\cdot N_B.
\]
The [resultant calculation](PlaneData.lean) evaluates \(k\cdot Q\) on \((z+\alpha,1,r\cdot(1+\beta))\). The frame determinant contributes \(r^{12}=p^4\). The three [coefficient derivatives](../../docs/02-explicit-constructions.md#differentiating-the-product) are computed together with the \(4\times4\) Bézout determinant, and the contraction equation supplies the Euler correction. All five polynomials lie in \(\mathbb Z[z,p,u,k]\). The [integer checks](PlaneIdentities.lean) verify contraction, divergence and the formula for \(N_D\) directly. In particular the proof needs no smoothness assumption on a specialized quartic.

Put
\[
L_R=2^{40}\cdot R^{34}\cdot a^4\cdot b^{58}\cdot w^{40}\cdot H(z,p,u,k).
\]
Give \(R\) weight three. Substitution leaves only nonnegative exponents, and \(L_R\) has weight \(204\). The [same check](TableWeights.lean) on the numerators shows that the \(Y,P,T\) coefficients of \(L_R\cdot v_R\) are polynomial, of weights \(205,204,204\). For the \(E\) coefficient it first gives a polynomial of weight \(210\) after multiplication by \(g\).

Set \(D=L_R\cdot L_{-R}\) and \(v=(v_R+v_{-R})/2\). In \(D\) and the cleared numerators only even powers of \(R\) survive. Replace \(R^2\) by \(-g\). Write \(D\cdot v\) in the frame as
\[
(M/g)\cdot E+J\cdot Y+C\cdot P+V\cdot T.
\]
The divergence computation gives \(\operatorname{div}v=V/D\), so the strict identity implies \(g\mid M\cdot E(F)\). But
\[
E(F)=6g+3x^3\cdot m\cdot y,\qquad \gcd(g,x\cdot m\cdot y)=1.
\]
Thus \(g\mid M\). This [cancellation](Cancel.lean) leaves a polynomial numerator of degree \(409\) over the single denominator \(D\) of degree \(408\).

Finally \((0,0,0,0,1,i)\) lies on \(F=0\). In the cleared polynomial only the term \(-16z^{28}\cdot k^6\) survives there, giving \(L_1=L_{-1}=-2^{44}\) and \(D=2^{88}\). Irreducibility of \(F\) therefore proves legality. [The Lean proof](Solution.lean) takes the mean of the two fields and verifies the cleared identity with zero quotient.

The computation and formalization were prepared with OpenAI ChatGPT assistance.

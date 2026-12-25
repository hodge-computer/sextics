# A moving cubic for the cyclic triple pole

For the cyclic sextic
\[
 F=\sum_{i=0}^2(X_i^6+Y_i^6)+\tfrac12\sum_{i=0}^2X_i^3X_{i+1}Y_iY_{i+1},
 \qquad A=X_0^2X_1^2X_2^3Y_0^2Y_1^2Y_2
\]
with indices modulo three, the form \(A\,d^6Z/F^3\) on the affine cone has a rational primitive. We construct this primitive over function fields and deduce the required homogeneous certificate.

The numerator suggests the deformation. On taking the quotient by the paired signs one gets a cubic in two variables \(x,y\). Its central monomial is \(xy\), and the numerator supplies exactly \((xy)^2\). Thus a simple pole on the moving cubic suffices. The decisive point is that the Weierstrass equation of this cubic can be written over \(m=z^3\), and the volume with its numerator descends to the same variables. Polynomial curves on the resulting equation allow ordinary integration.

## The numerator as a coefficient

On the chart \(X_2=1\) write \(v=Y_2\). Adjoin an independent variable \(z\) and make the invertible rational substitution
\[
 (X_0,X_1,Y_0,Y_1)=(zi,qj,pi,zj),\qquad m=z^3,\quad x=i^2,\quad y=j^2.
\]
In the affine cone calculation \(z\) is the homogeneous scale, so the original coordinates in their given order are
\[
 (z^2i,zqj,z,zpi,z^2j,zv).
\]
Equivalently
\[
 (p,q,m,x,y,v)=\left(
 \frac{X_2Y_0}{X_0},\frac{X_2X_1}{Y_1},X_2^3,
 \frac{X_0^2}{X_2^4},\frac{Y_1^2}{X_2^4},\frac{Y_2}{X_2}\right).
\]
This coordinate map on the cone has Jacobian determinant \(-12/z^5\). In particular, the six new variables are algebraically independent. Set
\[
 a=p^6+m^2,\quad b=q^6+m^2,\quad c=1+v^6,\quad
 d=mpq/2,\quad e=q^3v/2,\quad f=pv/2.
\]
Let \(h\) be a constant parameter and put
\[
 U_h=ax^3+by^3+c+z(dx^2y+ey^2+fx)+hxy.
\]
On the cone \(F=z^6 U_0\) and \(A=z^{16}v p^2q^2x^2y^2\). Consequently
\[
 \frac{A\,d^6 Z}{F^3}
 =-\frac{v}{12}[h^2]\,
 \frac{p^2q^2m\,dp\wedge dq\wedge dm\wedge dx\wedge dy}{U_h}\wedge dv.
 \qquad (1)
\]
It suffices to prove rational exactness of the five-form over \(\mathbb C(v,h)\). Pull it back to the cubic coordinates **before** extracting the coefficient. This order accounts for the dependence of the fiber coordinates on \(h\).

[`PhysicalJac.lean`](PhysicalJac.lean) · [`Physical.lean`](Physical.lean) · [`Triple.lean`](Triple.lean)

## Two quadratic completions

Write \(d'=zd,\ e'=ze,\ f'=zf\). Over a finite extension of the base field \(\mathbb C(v,h,p,q,z)\), take a root \(\alpha\) of \(a\alpha^3+f'\alpha+c=0\). Put \(x=\alpha+j_0,\ y=t j_0\). Then
\[
 U_h=j_0(A_0j_0^2+B_0j_0+C_0),\qquad
 \begin{aligned}
 A_0&=a+d't+bt^3,\\
 B_0&=3a\alpha+(2d'\alpha+h)t+e't^2,\\
 C_0&=3a\alpha^2+f'+(d'\alpha^2+h\alpha)t .
 \end{aligned}
\]
Write \(B_0^2-4A_0 C_0=D(t)=\sum_{i=0}^4 D_it^i\). Set \(w=2A_0j_0+B_0\) and choose \(\beta^2=D_0\). This is nonzero since \(a(27ac^2+4(f')^3)\ne0\), as seen already at \(z=0\). In fact
\(a(27ac^2+4(f')^3)=-D_0(3a\alpha^2+f')^2\). Put
\[
 \ell=D_1/(2\beta),\quad w=\beta+\ell t+Zt^2,\quad
 E=Z^2-D_4,\quad G=2\ell Z-D_3,\quad H=2\beta Z+\ell^2-D_2.
\]
Thus \(w^2-D=t^2(Et^2+Gt+H)\). Finally set
\[
 T=2Et+G,\qquad l=-8\beta,\qquad
 X=(lZ+4D_2/3)/16,\qquad Y=lT/64 .
\]
Every step is birational over the extended base. In the relative differentials in the two fiber coordinates,
\[
 \frac{dx\wedge dy}{U_h}
 =\frac{2\,dw\wedge dt}{w^2-D}
 =\frac{4\,dZ\wedge dT}{T^2-G^2+4EH}
 =\frac{dX\wedge dY}{W_h}.
 \qquad (2)
\]
The last denominator is \(W_h=l^2(T^2-G^2+4EH)/4096=Y^2-X^3-PX-Q\). Equality (2) still holds on wedging with \(dp\wedge dq\wedge dm\), since all base differentials disappear.

For clarity, the two intermediate invariants are
\[
 P=(3D_1D_3-12D_0D_4-D_2^2)/48,\quad
 Q=(72D_0D_2D_4+9D_1D_2D_3-27D_0D_3^2-27D_1^2D_4-2D_2^3)/(-1728).
\]
Eliminating \(c\) via \(\alpha\) and expanding gives, with \(S=ae^2 f+bd f^2+cd^2 e\) and \(M=abef^2+acde^2+bcd^2 f\),
\[
\begin{aligned}
 P&=m S+h(9abc-mdef)/2-h^4/48,\\
 Q_0&=-\big(27a^2b^2c^2+m(4a^2ce^3+4ab^2f^3+6abcdef+4bc^2d^3)-m^2d^2e^2f^2\big)/4,\\
 Q&=Q_0+hm M-h^2m S/12+h^3(5abc/8+mdef/24)+h^6/864.
\end{aligned}
\]
The cube root has disappeared from both invariants. In weights \((1,1,3,8,12)\) on \((p,q,m,X,Y)\), the polynomial \(W_h\) has weighted degree at most \(24\) with \(h\) constant. One may equivalently give \(h\) weight four to see homogeneity. Formula (1) has reduced the problem to exactness of the ambient five-form
\[
 \frac{p^2q^2m}{W_h}\,dp\wedge dq\wedge dm\wedge dX\wedge dY
 \qquad (3)
\]
over \(\mathbb C(v,h)\). All the base extensions used in (2) are finite separable after adjoining \(z\) over \(m\), so exactness of (3) pulls back and descends as required.

[`QuarticTransport.lean`](QuarticTransport.lean) · [`Pencil.lean`](Pencil.lean) · [`WeightedTransport.lean`](WeightedTransport.lean)

## Integration on a variable level

Write \(W=-W_h\) for the sign used in the arithmetic check. We will show that for every polynomial \(N\) and \(j\ge1\),
\[
 \frac{N}{W^j}\,dp\wedge dq\wedge dm\wedge dX\wedge dY
 \qquad (4)
\]
is rationally exact over \(K=\mathbb C(v,h)\). Only \(j=1\) and \(N=-p^2q^2m\) are needed in (3).

The [integration theorem](../../docs/02-explicit-constructions.md#210-integration-on-variable-levels) gives (4) directly since \(24<1+1+3+8+12\). We give the argument with a seed on this particular family, as in the formal proof. This avoids introducing a second deformation parameter.

Take coordinate polynomials \(C(s)=(p(s),q(s),m(s),X(s),Y(s))\) of respective degrees at most \((2,2,6,16,24)\). Write subscripts for coefficients of \(s\). Fix
\[
 (p_0,q_0,X_0)=(u_1,u_2,u_3),\qquad m_0=3,\quad Y_{23}=4,\quad Y_{24}=0.
\]
Require \(W(C(s))=\lambda\), where \(\lambda\) varies independently of the three \(u_i\). The weight bound gives exactly 49 coefficient equations in 49 unknowns. We clear denominators by \(20736\), a unit congruent to one modulo five.

At \(v=1\), \(h=\lambda=0\), the following ascending coefficient lists give a solution over \(\mathbf F_5\).

```text
p   4 0 0
q   2 4 3
m   3 3 0 4 4 1 4
X   3 4 4 3 1 2 1 3 2 4 4 0 4 3 3 3 2
Y   3 4 0 3 4 2 4 3 4 3 3 1 4 0 2 4 3 2 0 1 0 3 3 4 0
```

The Jacobian rows are the coefficients in degrees 0 through 48. The columns are \(p_{1,2},q_{1,2},m_{1,\dots,6},X_{1,\dots,16},Y_{0,\dots,22}\), in that order. The determinant is one modulo five and \(m_1=3\).

For the Jacobian, the column indexed by coefficient \(i\) in coordinate \(j\) is the list of coefficients of \(s^i(\partial_j W)(C(s))\). An inverse matrix verifies nonsingularity. The solution scheme is étale over the parameter space near this point. Restricting to the open on which \(m_1\ne0\) preserves the point. Its image contains a nonempty open in the integral base over \(\mathbb Z[1/6]\), hence contains the generic point. After extension of constants we obtain a solution over some finite separable extension
\[
 L/K(\lambda,u_1,u_2,u_3).
\]
In the differential coordinates \((\lambda,u_1,u_2,u_3,s)\) the Jacobian determinant \(J(s)\) of \(C\) is polynomial in \(s\). Differentiating the endpoint equation in \(\lambda\) gives
\[
 J(0)=-m_1/(\partial_Y W)(C(0))\ne0.
\]
Thus the map on the ambient five-dimensional spaces is dominant, and \(L(s)/K(C)\) is finite separable. The pullback of (4) is
\[
 \lambda^{-j}N(C(s))J(s)\,d\lambda\wedge du_1\wedge du_2\wedge du_3\wedge ds.
\]
The entire coefficient is polynomial in \(s\) over \(L\). Integrate term by term from \(0\) to \(s\) and multiply by \(d\lambda\wedge du_1\wedge du_2\wedge du_3\). Normalized trace gives a primitive downstairs because trace commutes with derivations.

Equivalently the vector along the family is
\[
 \frac{\partial_s C}{J(s)}\int_0^s N(C(t))J(t)\,dt .
\]
It is tangent to the levels of \(W\) and has divergence \(N\) in the ambient coordinates. Both identities descend by trace, so division by any \(W^j\) gives the claimed primitive. This is the calculation formalized by the Piola identity.

[`SeedMatrix.lean`](SeedMatrix.lean) · [`SeedIncidence.lean`](SeedIncidence.lean) · [`SeedLift.lean`](SeedLift.lean) · [`SeedApplication.lean`](SeedApplication.lean) · [`AmbientCurve.lean`](AmbientCurve.lean) · [`SeedExact.lean`](SeedExact.lean)

## Returning to the sextic

Apply (4) to (3) and use (2). Normalized trace down the extension adjoining \(\alpha,\beta\) gives the moving primitive over the field with \(z\) and \(h\). One can work with derivations dual to \(p,q,m,x,y\) throughout. They extend uniquely to finite separable extensions. In particular \(z^3=m\) is harmless.

Even if the primitive has a pole in \(h\) at zero, taking a Laurent coefficient commutes with the spatial differential. The coefficient of \(h^2\) in \(1/U_h\) is \(x^2y^2/U_0^3\). Formally, one can apply two parameter derivatives and then specialize the resulting identity, removing any pole of the primitive by the singular specialization lemma. Equation (1) now gives a rational vector field \(w\) on the original affine cone with
\[
 \operatorname{div} w=A/F^3.
\]
The exact signed Jacobian of the cone substitution is used here.

[`MovingPencil.lean`](MovingPencil.lean) · [`Cubic.lean`](Cubic.lean) · [`PoleCoefficient.lean`](PoleCoefficient.lean) · [`Protected.lean`](Protected.lean)

## The homogeneous certificate

The polynomial \(F\) is prime. It is monic in \(X_0\). Setting \(X_1=X_2=Y_1=0,\ Y_0=T+1,\ Y_2=\sqrt{-1}\) gives \(X_0^6+(T+1)^6-1\), which is Eisenstein at \(T\). Any nontrivial factorization of the original monic polynomial would retain the degrees of the factors under specialization. See [`TargetBasics.lean`](TargetBasics.lean).

At the generic point of \(F=0\), fix a regular field \(u\) with \(u(F)=1\). If \(w=v/F^r\) with regular \(v\) and \(r>2\), the divergence equation forces \(v(F)\) to be divisible by \(F\) in that local ring. Adding
\[
 \frac1{r-1}\sum_j\partial_j\left(\frac{v_i u_j-u_i v_j}{F^{r-1}}\right)
\]
to component \(i\) preserves divergence by skew symmetry and cancels the pole of order \(r\). Iterate to obtain \(F^2w\) regular there. Clearing the common denominator in \(-F^2w=N/D\) gives \(F\nmid D\) and
\[
 A D^2-2D\,N(F)+F\bigl(D\operatorname{div}N-N(D)\bigr)=0.
\]

To keep the denominator legal on homogenizing, first discard the initial homogeneous pieces of \(D\) divisible by \(F\), leaving \(q\equiv D\bmod F\) whose lowest homogeneous piece is coprime to \(F\). With \(g\) a partial derivative of \(F\) coprime to \(F\), take \(H=gq^3\). The identity
\[
 Dg\big(q^2+q(q-D)+(q-D)^2\big)=H-g(q-D)^3
\]
allows replacement of \(D\) by \(H\) modulo \(F^3\), multiplying the numerators by the same finite inverse. The differentiated error still vanishes modulo \(F^3\) because that term carries a factor \(F\).

Let \(h_0\) be the initial piece of \(H\) and \(d=\deg h_0>0\). For \(r=d+8\) use the same geometric identity with remainder \((h_0-H)^r\). Its order is at least \(r(d+1)\). In the defect, all resulting errors have order strictly greater than \(2rd+12\). Taking the component of that degree gives the required congruence with denominator \(h_0^r\) and homogeneous numerator components of degree \(rd+7\). Thus for some homogeneous \(D\ne0\) coprime to \(F\), six homogeneous \(N_i\) of degree \(\deg D+7\), and a polynomial \(Q\), we have
\[
 AD^2-2D\,N(F)+F\bigl(D\operatorname{div}N-N(D)\bigr)=F^3 Q.
\]
This is `Submission.certificate`.

[`Endgame.lean`](Endgame.lean) · [`Solution.lean`](Solution.lean)

## Attribution

The paired cubic and the normalization of its invariants build on the cyclic construction for [`cycle-three`](../cycle-three/solution.md). The central-coefficient deformation draws on the cubic-jet calculations by `DiamondJM` in [the instance discussion](https://github.com/hodge-computer/sextics/discussions/61). The proof uses the shared polynomial-curve, finite-trace, derivative and homogeneous-field constructions. It draws on contributions by `hodgepodgeconjecture`, `fqlx`, `HeadOfNaps`, `benediamond`, and other Hodge Computer contributors. Prepared with OpenAI Codex assistance.

The two triples each sum to zero. This makes the slice a torus and splits the cubic that selects the singular conics in the [solution](../../data/symmetric-sextic-residual/solution.md) into three linear factors. One family of bright curves marks equal absolute Vandermondes in the two triples. The full pattern comes from the degree-342 polynomial \(P\) below.

The display uses **another clearing of the same projective field**. We clear the field before imposing the two zero-sum conditions, since the coordinates of the pencil involve division by those sums. On the sextic cone the field in the proof and a field with denominator \(P\) differ by a multiple of the Euler vector. The argument below establishes that comparison separately from the Lean proof.

## Why a torus appears

On the [saved plane](../symmetric-sextic-residual.json) the \(X_i\) are real and the \(Y_i\) purely imaginary. Neither triple vanishes on the section, since the other would then have a vanishing sum of sixth powers. Write
\[
 X=\sqrt u\cdot\xi,\qquad Y=i\sqrt v\cdot\eta,
 \qquad \|\xi\|^2=\|\eta\|^2=2 .
\]
Each of \(\xi,\eta\) ranges over a circle in the real zero-sum plane. The second elementary symmetric functions are \(Q=-u\) and \(W=v\). At fixed directions the equation for \(r=u/v\) is
\[
 \left(\sum_i\xi_i^6\right)\cdot r^3+\tfrac57 r^2
 -\tfrac{10}7r-\sum_i\eta_i^6=0.
\]
There is exactly one positive root, simple by the rule of signs. On the unit sphere \(2(u+v)=1\), so the two circles parametrize the section smoothly. The permutations in either triple act on its circle by rotations and reflections.

## The pencil and the field to be cleared

Let \(a,b\) be the sums of the \(X_i,Y_i\) respectively, \(Q,W\) their second elementary symmetric functions and \(\Delta_X,\Delta_Y\) the two Vandermondes. Use the quotient coordinates of the solution,
\[
\begin{aligned}
 S&=a^2,\quad T=b^2,\quad X=S-2Q,\quad Y=T-2W,\\
 x&=X+X_0\cdot X_1\cdot X_2/a,\\
 y&=Y+Y_0\cdot Y_1\cdot Y_2/b,\\
 \chi&=5S-9Q,\qquad \psi=5T-9W,\\
 R&=5\chi/27,\qquad N=5\psi/27.
\end{aligned}
\]
Write \(F=3G\) with \(G=P_0+H\), \(P_0=S\cdot x^2+T\cdot y^2\) and
\[
\begin{aligned}
 3H&=h(S,Q)+h(T,W)\\
   &\quad{}+\tfrac57 Q\cdot W\cdot(Q+2W),\\
 h(s,q)&=-2s^3+6s^2\cdot q-3s\cdot q^2-2q^3.
\end{aligned}
\]
Complete the squares in the two discriminants,
\[
\begin{aligned}
 D_X&=-\Delta_X^2/27\\
    &=S\cdot(x-R)^2-4(S-3Q)^3/729,\\
 D_Y&=-\Delta_Y^2/27\\
    &=T\cdot(y-N)^2-4(T-3W)^3/729.
\end{aligned}
\]
Choose the slope \(k\) so that the second conic \(D_X+k\cdot D_Y=0\) passes through the marked point, then freeze it. Put
\[
\begin{aligned}
 (n,d)&=(-\Delta_X^2,\Delta_Y^2),\qquad k=n/d,\\
 U&=1+t,\qquad V=1+k\cdot t,\\
 A_c&=-4(S-3Q)^3,\quad B_c=-4(T-3W)^3,\\
 D&=-25S\cdot\chi^2,\quad E=-25T\cdot\psi^2,\\
 C&=729H-A_c-B_c-D-E,\\
 e&=(A_c\cdot U+B_c\cdot V+C)\cdot U\cdot V\\
  &\quad{}+D\cdot V+E\cdot U,\qquad g=e/729.
\end{aligned}
\]
Here \(D\) is a coefficient in the pencil. The denominator drawn in the viewer is \(P\). The pencil \(G+t\cdot(D_X+k\cdot D_Y)\) has determinant \(S\cdot T\cdot g\), so the three roots of \(g\) in \(t\) select the singular conics.

On \(W=1\), put \(Z=(S,Q,T)\) and take the [directional field](../../docs/02-explicit-constructions.md#a-directional-resultant) \(z_m\) of the base cubic \(g\) at fixed \(U,V\), with source
\[
 m=(U\cdot X-t\cdot R)\cdot(V\cdot Y-k\cdot t\cdot N).
\]
To recall the [three-conic lift](../../docs/03b-weighted-threefolds.md#the-three-singular-conics-of-a-pencil), set
\[
\begin{aligned}
 l&=x+t\cdot(x-R),\quad j=y+k\cdot t\cdot(y-N),\\
 \beta&=S\cdot T\cdot l\cdot j\cdot d\log\frac{T\cdot j^2}{S\cdot l^2},\\
 c&=G_x\cdot\beta_y-G_y\cdot\beta_x .
\end{aligned}
\]
A direction \(u\) lifts to \(L(u)\) with components
\[
\begin{aligned}
 L_Z&=c\cdot u,\\
 L_x&=G_y\cdot\beta_Z(u)-\beta_y\cdot d_ZG(u),\\
 L_y&=\beta_x\cdot d_ZG(u)-G_x\cdot\beta_Z(u).
\end{aligned}
\]
For \(\delta=S\cdot x\cdot\partial_y-T\cdot y\cdot\partial_x\) and \(\mathcal E=x\cdot\partial_x+y\cdot\partial_y\), the solution uses
\[
\begin{aligned}
 6p={}&T\cdot(y-Y)\cdot\partial_x-S\cdot X\cdot\partial_y\\
 &+\frac{S\cdot T\cdot X\cdot Y}{P_0}\cdot\mathcal E
 +\frac{\delta}{1-k}\\
 &+\frac12\sum_{g=0}\frac{L(z_m)}{t\cdot g_t}.
\end{aligned}
\]
We will clear its pullback to the six ordered coordinates.

## The polynomial and its degree

Take the resultant \(\rho\) of the linear, quadratic and cubic Taylor terms of \(e\) in directions \(dS,dQ,dT\), with \(W\) fixed. At a root of \(g\) and on \(W\ne0\), its vanishing means that the base cubic contains a line through the marked point. Put
\[
\begin{aligned}
 p_*&=\frac{\rho}{U^2\cdot V^5},\\
 J&=\operatorname{Res}_U(e,p_*),
\end{aligned}
\]
substituting \(V=1+k\cdot(U-1)\) before elimination and using degrees \(3,24\). Up to a nonzero constant the display uses
\[
\begin{aligned}
 B_0&=W^{18}\cdot S^3\cdot\chi^{12}\cdot\psi^6,\\
 B_1&=k^{12}\cdot(k-1)^5\cdot(A_c+k\cdot B_c)^3,\\
 \Pi(k)&=J/(B_0\cdot B_1),\\
 P&=d^{34}\cdot\Pi(n/d).
\end{aligned}
\]

**The first division.** The multidegree \((6,3,2)\) of the resultant gives base degree \(6\cdot2+3=15\) and degree at most \(3\cdot11=33\) in \(U,V\). Eliminate a direction using a unit linear coefficient. If both restricted higher terms vanish to first order the binary resultant gains at least five orders. If they specialize to powers of one linear form, the Sylvester matrix has nullity at least two, giving at least two orders. At \(U=0\) the cubic depends on just \(S,Q\), and the top part in \(U,V\) depends on just \(S-3Q,T-3W\). Both give the second bound. At \(V=0\) only \(T\) moves in the cubic, giving the first bound. Thus \(U^2\cdot V^5\) divides \(\rho\), and \(p_*\) has degree at most \(33-2-7=24\) in the parameters. The base degree of \(J\) is \(3\cdot15+24\cdot3=117\).

**The second division.** Work at the generic point of each divisor in the independent base and slope variables. The coefficients of \(A_c+k\cdot B_c\) are coprime. Taking roots with multiplicity gives
\[
 J=\big(k\cdot(A_c+k\cdot B_c)\big)^{24}
 \cdot\prod_{g=0}p_* .
\]
Changing direction charts from \(dW=0\) to \(dS=0\) projects along the marked point with determinant \(\pm W/S\). Adding multiples of the point to directions changes higher Taylor terms only by multiples of lower ones. The original resultant therefore gains \((W/S)^6\) per root, accounting for \(W^{18}\).

At each exceptional slope the indicated root of the homogeneous parameter cubic is simple, using the reciprocal coordinate at infinity. Its derivative is generically a unit, so it splits off over the completed local ring. The two remaining roots lie in a finite quadratic algebra.

- At \(k=0\) one root has \(U,V\) of orders \(-1,1\). The leading cubic of \(e/U\) depends only on \(S-3Q,T\) in the moving directions. Hence \(\rho\) has order at least \(-11+2\) and \(p_*\) at least \(-12\). The prefactor in \(J\) leaves at least twelve orders.
- At \(k=\infty\) change to \(dQ=0\) and exchange the blocks. The reversed resultant gains at least \(24-9-2+5=18\) orders. Changing variables from \(U\) to \(V\) gives \(k^{3\cdot24}\) by covariance of the binary resultant. Thus \(\deg_k J\le72-18=54\).
- At \(A_c+k\cdot B_c=0\) one root goes to infinity. The limit of \(e/U^3\) is a sum of two cubes vanishing at the marked point. Its tangent plane is a component. This gives five orders in place of the two already counted at infinity.
- At \(k=1\) one root has \(U,V\) both of order one. The leading cubic of \(e/U\) is a combination of \(S\cdot R^2,T\cdot N^2\). It contains the line on which the ratios \(S/T,R/N\) take their marked values. Thus \(\rho\) gains \(11+1\) orders, leaving five in \(p_*\).
- At \(S=0\) one root has \(U\) of order one. The tangent equation forces \(dS=O(S)\), giving \(5-2=3\) orders in \(p_*\). At \(T=0\) the count is \(5-5=0\).
- At \(\chi=0\) the small root has \(U=O(\chi^2)\). The linear term has order one and forces \(d\chi=O(\chi)\). Both higher terms then have order at least two, giving \(6+2\cdot5-4=12\). At \(\psi=0\) the gain is \(16-10=6\).

Removing the base degree \(3\cdot3+18+3+12+6=48\) leaves \(117-48=69\). The slope degree is at most \(54-12-5-3=34\). Homogenizing in \(n,d\) gives degrees \(69,34\) in variables of weights \(2,6\). Thus \(P\) has degree \(2\cdot69+6\cdot34=342\).

## Exact evaluation by a cubic norm

The following ratio of three-by-three determinants evaluates \(P\) up to a fixed scalar. Clearing \(7d^2\) in \(e\) gives leading coefficient \(\ell=7n\cdot(d\cdot A_c+n\cdot B_c)\). In the monic cubic algebra of \(u=\ell\cdot U\), put
\[
 v_*=d\cdot\ell\cdot V=n\cdot u+(d-n)\cdot\ell .
\]
Form the Taylor terms of \(7d^2\cdot\ell^3\cdot e\) at fixed \(U,V\). With \(f,g_1,h_1\) twice the three gradient entries, restrict the quadratic and cubic to the frame
\[
 (-h_1,0,f),\quad(-g_1,f,0).
\]
Scale the forms by four and two respectively. Call the coefficients in ascending powers of the second variable \(q_i,c_i\) and the binary resultant \(B_*\). Reducing the cubic modulo the quadratic gives
\[
\begin{aligned}
 r&=q_2\cdot c_2-q_1\cdot c_3,\\
 r_0&=q_2^2\cdot c_0-q_0\cdot r,\\
 r_1&=q_2^2\cdot c_1-q_2\cdot q_0\cdot c_3-q_1\cdot r,\\
 q_2^2\cdot B_*&=q_2\cdot r_0^2-q_1\cdot r_0\cdot r_1+q_0\cdot r_1^2.
\end{aligned}
\]
The proof uses the norm of this last expression for nonvanishing in [`FrameCircuit.lean`](../../data/symmetric-sextic-residual/FrameCircuit.lean). For the picture the factor \(q_2^2\) cancels and \(f^6\) removes the pivot. With \(\mathcal N\) the cubic norm, put
\[
\begin{aligned}
 B_2&=d^{45}\cdot\ell^{54}\cdot n^{12}\cdot(n-d)^5\\
    &\qquad{}\cdot(7d\cdot A_c+7n\cdot B_c)^3,\\
 P&\propto\frac{\mathcal N(q_2^2\cdot B_*)}
 {\mathcal N(q_2^2\cdot f^6\cdot u^2\cdot v_*^5)}
 \cdot\frac1{B_0\cdot B_2}.
\end{aligned}
\]
Indeed the two rescalings and doubled gradient contribute \(2^{14}\) per root. The cubic scaling contributes \((7d^2\cdot\ell^3)^{11}\), and \(u^2\cdot v_*^5=d^5\cdot\ell^7\cdot U^2\cdot V^5\). Substitution recovers the previous formula up to a constant. Polynomial continuation specifies the quotient at cancelled factors. Tracing the uncancelled numerator would add spurious components.

**Two checks.** At \((S,Q,T,W,x,y)=(1,0,1,1,-1,0)\) we have \((n,d)=(100,-16)\). The integer numerator and denominator in the last formula are \(16,4\) modulo \(19\). These coordinates lift to ordered triples by taking the roots of their monic cubics, so \(P\) is nonzero on the cone.

The normal derivative used to clear fractions in the solution can vanish even where \(P\ne0\). At \((0,1,2,0,z,-2/z)\), \(Q=-W=2\) gives \(F_{X_0}=0\). The sextic equation becomes
\[
 7z^{12}+495z^6+448=0.
\]
This polynomial is squarefree in characteristic zero. At \(z=3\) modulo \(19\) it vanishes, yet the inputs \((S,Q,T,W,n,d)=(9,2,16,-2,-4,1)\) give numerator and denominator \(17,11\). If the numerator vanished at every complex root, its Laurent polynomial after multiplication by a power of \(z\) would be divisible over the integers by the primitive polynomial above. Reduction modulo \(19\) excludes this.

## Restricting the polynomial to the torus

On the saved plane we have \(S=T=0\), so
\[
 e=U\cdot V\cdot(A_c\cdot U+B_c\cdot V+C).
\]
The first two roots are precisely where the expressions for the directional resultant have removable factors. One must take the polynomial quotient **before** restricting to this plane.

The [tracing polynomial](../divisors/symmetric-sextic-residual.json) is proportional to \(W^{24}\cdot P|_{S=T=0}\), of degree \(390\). Here \(W>0\) everywhere. Write bidegrees with respect to \((Q,W)\) and \((n,d)\). Factoring the restriction gives
\[
 W^{24}\cdot P|_{S=T=0}\ \propto\ (n-d)^4\cdot R_1\cdot R_2\cdot R_3.
\]
The first two \(R_i\) have bidegree \((3,6)\) and the third has bidegree \((87,18)\). The factor \(n-d\) cuts out the equal absolute Vandermondes, since \(n=-\Delta_X^2\) and \(d=\Delta_Y^2=-\Delta_{Y/i}^2\). For numerical stability the last factor is written in two pairs of variables
\[
\begin{aligned}
 &(10Q+11W,W),\\
 &(Q^3\cdot d+W^3\cdot n,\ (5Q\cdot W\cdot(Q+2W)-14(Q^3+W^3))\cdot d)
\end{aligned}
\]
with respective degrees \(33,18\). Where \(d\ne0\), the second pair vanishes precisely when the third factor of \(e\) vanishes identically in \(U\).

**Exact verification.** Denote by \(B\) the polynomial returned by the tracing program and by \(M\) the precise ratio of integer norms above, including the division by \(B_0\cdot B_2\). Both \(B\) and \(W^{24}\cdot M|_{S=T=0}\) have bidegree \((93,34)\). Thus the following calculation verifies the identity by interpolation. Set \(W=d=1\), with \(Q=1,\ldots,94\) and \(n=2,\ldots,36\). For each pair compute
\[
\begin{aligned}
 &\sum_{j=1}^{70}(-1)^{j-1}\binom{70}{j}\cdot M(-j,Q,-j,1,n,1)\\
 &\qquad=2^{24}\cdot3^{155}\cdot7^{25}\cdot B(Q,1,n,1),
\end{aligned}
\]
where the arguments of \(M\) are \((S,Q,T,W,n,d)\). All denominators here are nonzero. The left side is the value at zero because the degree in \(j\) is at most \(69\). This verifies the restriction even at coincident pencil roots and vanishing Vandermondes.

## Clearing the field on the generic conic

We now check that division by the factors above leaves enough to clear all field components. Away from the exceptional slopes and base primes, the only denominator of a directional field comes from one logarithmic variation of \(\rho\). The adjugate clears \(1/\rho\) by its norm. Summing over the roots adds no discriminant factor. Indeed \(\sum_{g=0}b(t)/g_t\) for polynomial \(b\) equals the quadratic coefficient of its remainder modulo \(g\), divided by the leading coefficient of \(g\).

**The marked point.** The apparent pole at \(t=0\) cancels against the radial term. Represent \(z_m=Z_*/\rho\) in the cubic algebra. Write
\[
 d_Zg(Z_*)-m\cdot\rho=g\cdot q,\qquad \nu=L(Z_*).
\]
At zero \(g(0)=-P_0\). Write \(Z_*(0)=(i_1,i_2,i_3)\) and \(K=S\cdot T\cdot X\cdot Y\). Substitution in the lift gives
\[
 \nu(0)+2K\cdot\mathcal E\cdot\rho(0)=P_0\cdot B
\]
where
\[
\begin{aligned}
 B_Z&=4S\cdot T\cdot Z_*(0),\\
 B_x&=-2T\cdot x\cdot i_1+2S\cdot T\cdot q(0)\cdot x,\\
 B_y&=-2S\cdot y\cdot i_3+2S\cdot T\cdot q(0)\cdot y .
\end{aligned}
\]
Thus
\[
 b=\frac{\nu+2K\cdot\mathcal E\cdot\rho+B\cdot g}{t}
\]
is polynomial. Since \(\sum_{g=0}1/(t\cdot g_t)=1/P_0\), half the sum of \(b/(\rho\cdot g_t)\) absorbs the radial term in \(6p\).

**Exceptional slopes.** The two discriminants have no common zero on the generic conic. For example, at \((S,Q,T,W)=(1,0,1,1)\) their simultaneous vanishing would require \(x=1\) or \(23/27\), \(y=(-20\pm4\sqrt{-2})/27\) and \(x^2+y^2=1\), which are incompatible. We may therefore use \(P/d^{34}\) or the reversed expression \(P/n^{34}\).

At each exceptional slope the cubic splits locally into the simple branch already identified and a quadratic algebra. The simple factor is invertible on the quadratic algebra, so the adjugate and remainder argument still applies there. On the simple branch keep the residual resultant factor of \(P\) throughout. Orders on the slope line pull back with the ramification index.

- At \(k=0\) let \(\epsilon=1/U\). Use the regular cubic \(g/U\) and source \(m/U\). Up to a unit the factor retained in \(P\) is its directional resultant divided by \(\epsilon^2\). The first variation of the resultant is \(O(\epsilon)\) by the Sylvester nullity calculation. This suffices since \(L=O(U)\) and \(t\cdot g_t\) has order \(-2\). At infinity interchange the blocks and use \(t\cdot g_t=(V-1)\cdot dg/dV\) along the parameter line.
- At \(A_c+k\cdot B_c=0\) use \(g/U^3\) and \(m/U^3\). Both higher tangent terms vanish to first order, and the normalized source is \(O(1/U)\). The variation therefore retains all five orders removed from the resultant. Here \(L/(t\cdot g_t)\) is bounded.

**The coincident slope \(k=1\).** Use \(g/U\) with limiting cubic
\[
\begin{aligned}
 c_0&=\lim V/U=-\frac{T\cdot N^2}{S\cdot R^2},\\
 g_0&=-c_0\cdot S\cdot R^2-T\cdot N^2,
\end{aligned}
\]
freezing \(c_0\) at the marked point. One order was removed from the resultant. To show that its first variation also vanishes, take a linear form \(\lambda\) vanishing at the marked point. In homogeneous coordinates \(\widehat Z=(S,T,R,N)\), each monomial of \(\lambda\cdot R\cdot N\) is a linear form times a partial derivative of \(g_0\). Thus
\[
 \lambda\cdot R\cdot N=dg_0(M\cdot\widehat Z)
\]
for a linear map \(M\). Choose a diagonal map \(\Lambda\) agreeing with \(M\) at the marked point. Tangency implies \(dg_0(\Lambda\cdot\widehat Z)\) is a scalar multiple of \(g_0\), since its two monomials have opposite nonzero values there. What remains is a linear change fixing the point. Both this change and rescaling vary the resultant by multiples of itself, which vanish by the ruling.

Apply this to the three forms \(Z_i-Z_{0i}\cdot W\) centered at the marked point \(Z_0\) in the affine chart. Since \(m\to R\cdot N\), multiplying the field for \(g/U\) with source \(m\) by \(P\) makes it bounded. Returning to \(g\) costs a division by \(U\). To compute the residue observe that the limiting covector is
\[
\begin{aligned}
 \beta_Z={}&R\cdot N\cdot(S\cdot dT-T\cdot dS)\\
 &+2S\cdot T\cdot(R\cdot dN-N\cdot dR)\\
 ={}&-\frac{S\cdot R}{N}\cdot dg_0.
\end{aligned}
\]
Hence the limiting lift is \(-2\delta\cdot\beta_Z\). Write \(J_0\) for the directional resultant of \(g/U\) divided by \(U\). Since \(t\cdot g_t\to S\cdot R^2+T\cdot N^2\) and \((1-k)/U\to c_0-1\), the normal equation gives
\[
 (1-k)\cdot J_0\cdot\frac{L(z_m)}{t\cdot g_t}
 \equiv -2J_0\cdot\delta \pmod U .
\]
The factor \(1/2\) in \(6p\) now cancels the explicit \(\delta/(1-k)\) term. This congruence holds even when \(J_0\) vanishes.

## Extension over the base

Set \(r=a\cdot x,\ s=b\cdot y\). The ring
\[
 \mathcal R=\mathbb C[a,b,Q,W,r,s]/(r^2+s^2+H)
\]
is normal. Indeed a linear change puts its equation in the form \(u\cdot v=-H\), so its singular locus has codimension at least two. Each fiber over the base has dimension one. It suffices to check the remaining divisors over the generic points of base primes.

On every generic fiber component over a base prime, the slope \(k\) is nonconstant. On a smooth conic, constancy would force both linear coefficients \(a\cdot\chi,b\cdot\psi\) in the squared Vandermondes to vanish. On either line over \(H=0\) it would require \(S\cdot\chi^2+T\cdot\psi^2=0\). This polynomial is coprime to \(H\), since restricting to \(Q=S,\ W=0\) gives \(16S^3+25T^3\) and \(3H=-S^3-2T^3\).

Homogenize the chart field to \(\widehat p=W^3\cdot p(Z/W,x/W,y/W)\), with \(\widehat p_W=0\). Write \(I=a\cdot b\cdot W\). Its symmetric velocity after Piola pullback is
\[
\begin{aligned}
 \mathcal V_a&=\frac{\widehat p_S}{2a\cdot I},\qquad
 \mathcal V_b=\frac{\widehat p_T}{2b\cdot I},\\
 \mathcal V_Q&=\widehat p_Q/I,\qquad\mathcal V_W=0,\\
 \mathcal V_r&=a\cdot\widehat p_x/I+x\cdot\mathcal V_a,\\
 \mathcal V_s&=b\cdot\widehat p_y/I+y\cdot\mathcal V_b .
\end{aligned}
\]
Since \(\widehat p(F)=I\cdot A\), we have \(\mathcal V(F)=A\). We check that \(W\cdot P\cdot\mathcal V\) is polynomial and has a common radial value modulo \(W\).

**Small roots.** The slope factors are units over a generic base prime. Apply the adjugate formula, with the marked-point cancellation at \(H=0\). At \(S,\chi,T,\psi\) treat one small root separately. It is simple. For example at \(D=0\), the coefficient of \(U\) after substitution is the unit
\[
 B_c\cdot(1-k)^2+C\cdot(1-k)+E.
\]
The other two roots still admit adjugate clearing.

On the small branch use \(\eta=g/(U\cdot V)\). At \(S=0\) the term proportional to \(S\cdot\chi^2/U\) gives a pivot of order \(-1\) in \(S\) and forces \(dS=O(S)\). At \(\chi=0\) the pivot in \(d\chi\) has order \(-1\) in \(\chi\) and \(d\chi=O(\chi)\). In both cases the two restricted higher terms are bounded. Exchanging the blocks handles \(T,\psi\). The eleventh power of \(U\cdot V\), the sixth power of the pivot and the division by \(U^2\cdot V^5\) give precisely the factors removed above. Keep the resultant of the restricted pair as part of the clearing.

To pair the directional field with a component \(\lambda\) of the lift, vary \(\eta\) by \(\lambda\cdot m\), centering the linear form \(\lambda\) at the point. For pivot \(\eta_i\), the tangent graph \(dZ_i=\tau\) varies by
\[
 -\lambda|_{\rm tan}\cdot m(Z)/\eta_i .
\]
Returning to \(g\) costs a factor \(1/(U\cdot V)\).

**At \(\chi=0\).** Both \(U\cdot X-t\cdot R\) and \(L\) restrict to \(O(\chi)\) on the tangent plane. Their product absorbs \(1/U\). The relative change of the pivot is \(O(\chi^2)\) and the change in the eliminated direction is \(O(\chi^3)\). Differentiating the restriction therefore preserves the bound, since differentiating \(S\cdot\chi^2/U\) once along the graph and once normally costs at most \(\chi^{-1}\). The same argument works at \(\psi=0\).

**At \(S=a^2=0\).** We have \(x=O(a^{-1})\). On the small root \(U=O(a^2)\), \(l=O(1)\) and \(dS=O(a^2)\). The base multiplier \(c\) in the lift is \(O(a^3)\). Thus the \(S\) component is \(O(a^5)\) and the \(Q,T,y\) components are \(O(a^3)\). In these four components the coefficients of \(dS\) before restriction have orders at least \((3,\infty,\infty,1)\). Multiplication by the inverse pivot gains two orders, so the relative pivot variation has the required orders. Varying the tangent graph gains the same two orders, absorbing the loss from \(S\cdot\chi^2/U\). Division by \(U\) leaves the orders needed in \(\mathcal V_a,\mathcal V_Q,\mathcal V_b,\mathcal V_s\).

On the other roots the orders are at least two for \(S\) and one for \(Q,T,y\). In the \(y\) component the potentially constant terms cancel since \(l-U\cdot x=-t\cdot R\) is bounded. The elementary terms satisfy the same bounds. Recover \(\mathcal V_r\) from \(\mathcal V(F)=A\) using the unit \(6r\). Exchange blocks at \(T=b^2=0\).

**At \(W=0\).** Use a regular direction chart. Homogenization supplies a factor \(W\) on the elementary terms. For the lifted term, projecting a homogeneous direction back to \(dW=0\) and multiplying by \(W\) gives
\[
 -c\cdot(S,Q,T,W,x,y)\cdot dW\pmod W.
\]
Indeed for a linear functional annihilating the marked point, variation by its product with \(m\) preserves incidence. Thus \((W/S)^6\) drops out of the logarithmic derivative and the two representatives of the directional field differ by projection along the point. Euler’s identity and homogeneity of the ratio preserved by the lift give \(L(E_Z)=c\cdot(E_Z,x,y)\) on the conic, with \(E_Z\) the homogeneous base Euler vector.

Hence \(W\cdot P\cdot\mathcal V\) is proportional to \((a,b,2Q,2W,3r,3s)\) there. The proportionality factor is regular since \(\mathcal R/(W)\) is normal by the same argument and the coordinates vanish together only at the vertex.

## Returning to the field in the proof

Let \(v\) be the lift of \(\mathcal V\) to the ordered coordinates \(Z_{\rm ord}\). For either triple \(Z_0,Z_1,Z_2\) the moments
\[
 \sum_{j=0}^2 Z_j^i\cdot W\cdot P\cdot v_j,\qquad i=0,1,2,
\]
are \(W\cdot P\) times the derivatives of the first three power sums divided by \(i+1\). Newton’s identities express them in the polynomial symmetric velocities. They have degrees \(345+i\) and reduce modulo \(W\) to the moments of a common radial vector.

**Removing the Vandermondes.** Inverting the moment matrices introduces both Vandermondes. Each difference of two roots in a block is prime on the cone. Symmetry kills the normal derivative along the corresponding mirror, so smoothness of the sextic gives a smooth and hence irreducible projective mirror section. The six primes are pairwise nonassociate.

Apply [ramification cancellation](../../docs/02-explicit-constructions.md#cancelling-a-ramification-factor) with denominator \(W\cdot P\cdot\Delta_X\cdot\Delta_Y\) and the polynomial numerators supplied by the adjugates. They represent the original field on the cone. Changing a lift by \(F\cdot u\) changes the pole-one defect by \(F^2\cdot\operatorname{div}u\), so the ordinary certificate identity still holds. For a colliding pair the possible leading pole has opposite entries in those two coordinates and zero elsewhere. The divergence identity forces tangency to the mirror, hence the entries are also equal. This removes one copy of each difference, even if \(P\) contains further copies.

**Removing the chart factor.** The tuple \(L_0=W\cdot P\cdot v\) is now polynomial on the cone. The common radial coefficient along \(W=0\) pulls back from the symmetric ring. The moment matrices send \(L_0\) and the corresponding Euler multiple to the same moments modulo \(W\). Their determinants are nonzerodivisors there since each difference is prime and does not divide \(W\). Taking homogeneous parts gives
\[
\begin{aligned}
 L_0&=B\cdot Z_{\rm ord}+W\cdot M,\\
 \deg B&=344,\qquad \deg M_i=343,\\
 \frac{M}{P}&=v-\frac{B}{W\cdot P}\cdot Z_{\rm ord}.
\end{aligned}
\]
The Euler correction leaves the defect unchanged because its coefficient has degree zero and both the ambient dimension and the degree of \(F\) are six. Thus for homogeneous polynomial lifts of the numerators,
\[
\begin{aligned}
 &A\cdot P^2-P\cdot dF(M)\\
 &\quad{}+F\cdot\big(P\cdot\operatorname{div}M-dP(M)\big)\in(F^2).
\end{aligned}
\]
Together with nonvanishing modulo the irreducible sextic, this makes \(P\) a legal denominator.

**Homogeneous extraction.** Finally, the [extraction in the proof](../../docs/02-explicit-constructions.md#clearing-a-residue-primitive) preserves \(v\) on the cone. Its preliminary correction changes the field by a multiple of \(F\). Let \(D'\) be the corrected denominator, \(h\) its initial component of degree \(e_0\), and \(p'=e_0+2\). The geometric sum in the extraction gives a tuple restricting to
\[
 \big(h^{p'}-(h-D')^{p'}\big)\cdot v.
\]
Since \(h-D'\) starts in degree at least \(e_0+1\) and each component of \(v\) has degree one, the part in degree \(p'\cdot e_0+1\) restricts to \(h^{p'}\cdot v\). Dividing by \(h^{p'}\) recovers \(v\). This proves the claimed projective comparison without any minimality assumption on \(P\).

The degree-342 calculation is due to `benediamond` with OpenAI Codex assistance.

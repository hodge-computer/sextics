The two rounded surfaces are exchanged by the antipodal map. On the [saved section](../triple-deck-k3.json) write \((x,y,p,a,q,r)=(X_0,X_1,X_2,Y_0,Y_1,Y_2)\) and set \(x=q=0\) and \(p=i\cdot s\), with \(s,y,a,r\) real. The equation becomes
\[
                    s^6=y^6+a^6+r^6.
\]
Taking \(s=1\) or \(s=-1\) and then projecting radially to the unit sphere gives the two components.

Three bright curves on each component come from the coordinate planes \(a=0\), \(y=0\), \(r=0\). The others come from the leading Taylor equations on the three sheets of the cubic. Away from those planes, a bright point is where a nonconstant polynomial path of degrees at most \((1,2,3)\) through the corresponding point stays on the same level of a sheet. The path may be complex. The two polynomials that detect these paths have degrees \(420\) and \(1040\) on the section.

The target numerator \(x^3\cdot a^3\) vanishes throughout this plane. We first choose a clearing on the fourfold and only then cut by the plane. The picture records the zeros of that clearing. The construction uses the pencil of `kejace`, the [weighted Taylor argument](../../data/cyclic-triple-fano/solution.md) of `benediamond` and the lifting and trace methods of `fqlx` and Jason Long (`HeadOfNaps`). OpenAI Codex assisted with the computation and visualization.

## One denominator for every branch

The [solution](../../data/triple-deck-k3/solution.md) moves both weight-one coordinates on each sheet. For the display we construct a separate certificate on the same sheets by fixing \(y\). This gives a square system of Taylor equations with an explicit resultant. The same homogeneous clearing works for **every** choice of a simple branch on each sheet, followed by normalized trace.

Write \(C=5/7\), \(U=q^3\), \(V=r^3\), \(z=a^2\), \(t=p^3\), and \(h=q\cdot r/p^2\). The three labels \(d\) are the roots of
\[
 P(d)=b\cdot(U+d\cdot V)+C\cdot a\cdot d\cdot(x^2-d\cdot y^2),\qquad b=1-d^2.
\]
On a labelled sheet use the form
\[
\begin{aligned}
 H_d&=x^6+y^6+z^3+\lambda\cdot t^2\\
    &\quad+C\cdot(x\cdot y^3\cdot z+x\cdot y\cdot z^2+x\cdot z\cdot t)\\
    &\quad+\big(B\cdot(x^4+y^4)+E\cdot x^2\cdot y^2\big)\cdot z,\\
 \lambda&=1-(d+d^{-1})\cdot h^3,\\
 B&=\frac{C^2\cdot d^2}{b^2},\qquad E=-\frac{C^2\cdot d\cdot(1+d^2)}{b^2}.
\end{aligned}
\]
The factorization in the [solution](../../data/triple-deck-k3/solution.md#a-cubic-of-slopes) gives \(H_d=F\). Each sheet has independent coordinates \((x,y,z,t,h,d)\). Indeed, with \(Z=q\cdot\partial_q-r\cdot\partial_r\) their Jacobian determinant is \(6a\cdot Z(d)\). If \(Z(d)=0\), differentiating \(P(d)=0\) gives \(b\cdot(U-d\cdot V)=0\), while none of \(1,-1,U/V\) is a root at the generic point.

Hold \(y,h,d\) fixed and move \(x,z,t\) along the path
\[
\begin{aligned}
 x(\tau)&=x+u\cdot\tau,\\
 z(\tau)&=z+v\cdot\tau+w\cdot\tau^2,\\
 t(\tau)&=t+\rho\cdot\tau+\sigma\cdot\tau^2+\ell\cdot\tau^3.
\end{aligned}
\]
Let \(f_i=[\tau^i]H_d\) and \(g_i=[\tau^i](x(\tau)^3\cdot z(\tau))\) along this path. The equations are \(f_i+g_{i-1}=0\) for \(1\le i\le6\). In the jets \((u,v,w,\rho,\sigma,\ell)\) of weights \((1,1,2,1,2,3)\), \(f_i\) and \(g_i\) each have weight \(i\).

A simple branch exists. At
\[
 (x,y,z,t,h,d)=(0,0,2,3,0,2),\qquad
 (u,v,w,\rho,\sigma,\ell)=(1,2,2,1,1,2)
\]
modulo five, all six equations vanish and their Jacobian determinant in the jets is \(4\). Over the integral polynomial ring in the independent coordinates with \(7d\cdot(1-d^2)\) inverted, the locus of solutions with invertible Jacobian is étale over the base. Its image is open and contains this point, hence contains the generic point. Take a solution there over a finite extension.

On each simple branch the first equation gives \(\alpha(H_d)=-x^3\cdot z\) for \(\alpha=(u,v,\rho)\). The [simple branch criterion](../../docs/04-explicit-constructions.md#weighted-taylor-directions) gives \(\operatorname{div}_{x,z,t}\alpha=0\) since the moving weights sum to six and \(x^3\cdot z\) has weight five. Indeed if \(J_0\) is the jet Jacobian and \(N\) shifts rows up by one, appending zero, the derivatives of \(u,v,\rho\) in \(x,z,t\), respectively, are the first, second and fourth diagonal entries of \(-J_0^{-1}\cdot N\cdot J_0\). Shifting each higher jet column gives the preceding one, so the other diagonal entries vanish. The divergence is therefore the full trace, which is zero.

### Constructing the denominator

To evaluate coefficients even at \(q=0\), substitute
\[
\begin{aligned}
 U/d&=-V-C\cdot a\cdot(x^2-d\cdot y^2)/b,\\
 \lambda&=1-\frac{V}{p^6}\cdot\left(U\cdot d-V-\frac{C\cdot a\cdot(x^2-d\cdot y^2)}b\right).
\end{aligned}
\]
Make this substitution in the coefficients **after** taking the jets. Put \(J=p^6\cdot b^2\). Each \(J\cdot f_i\) and \(J\cdot g_i\) now has polynomial coefficients of degree at most five in \(d\).

Let \(\mathcal R\) denote the weighted resultant of six forms of weights \(1,\ldots,6\) in the jets. The degree in form \(i\) is \(60/i\). Define
\[
\begin{aligned}
 R(d)&=\mathcal R(J\cdot f_1,\ldots,J\cdot f_6),\\
 D&=p^3\cdot V^{740}\cdot\prod_{P(d)=0}\big(b\cdot P'(d)\cdot R(d)\big).
\end{aligned}
\]
Here \(P'\) differentiates in \(d\). This choice keeps several chart factors. We make no minimality claim.

## Why this clears the traced field

For any of \(\xi=u,v,\rho\), consider the polynomial
\[
 \mathcal R\big((J\cdot f_i+s\cdot\xi\cdot J\cdot g_{i-1})_{i=1}^6\big).
\]
Its constant coefficient is \(R(d)\). At any solution where \(\xi\ne0\), substituting the reciprocal of that jet value for \(s\) gives zero, since the six forms then have this nonzero jet tuple as a common zero. Consequently the reciprocal polynomial annihilates the jet value and has leading coefficient \(R(d)\). Multiplying that value by \(R(d)\) makes it integral over the ring of coefficients. Indeed, for a polynomial of degree \(n\) with leading coefficient \(c\), multiply the equation by \(c^{n-1}\) to get a monic equation in \(c\cdot\xi\). The case \(\xi=0\) is immediate. This argument only requires \(R(d)\ne0\) generically, verified below.

Here is how the pullback affects the clearing. Let \(\phi_d=(x,y,z,t,h,d)\) in the given ambient coordinate order. Write \(\alpha_d=(u,0,v,\rho,0,0)^{\mathsf T}\). Before the final trace the numerator \(M=F\cdot W\) of the primitive \(W\) is the sum of the transported fields
\[
 \frac1{36d}\cdot\operatorname{adj}(D\phi_d)\cdot\alpha_d
\]
over the three labels, with normalized trace on the jet values understood. As in the [solution](../../data/triple-deck-k3/solution.md#integration-at-fixed-slope), the factor \(1/36\) accounts for the six in \(\det(D\phi_d)=6a\cdot Z(d)\) and the six in the logarithmic sum. The product of the labels is \(U/V\), giving \(\sum_d \det(D\phi_d)/d=36a\). The cofactor identity and the equations \(\operatorname{div}\alpha_d=0\), \(\alpha_d(H_d)=-x^3\cdot z\) give
\[
 \operatorname{div}M=0,\qquad M(F)=-x^3\cdot a^3=-A.
\]
Both identities commute with normalized trace.

Each contributing minor contains \(dh\wedge \mathrm d\log d\). Implicit differentiation gives \(\partial_j\log d=-(\partial_j P)/(d\cdot P')\), where \(\partial_j P\) holds the label fixed. For \(j\ne q\), \((\partial_j P)/d=b\cdot\partial_j V+C\cdot\partial_j(a\cdot(x^2-d\cdot y^2))\). The only potentially troublesome derivative, in \(q\), always gets a factor \(q\) from the other differential, since
\[
\begin{aligned}
 dh&=\frac{r}{p^2}\cdot dq+\frac{q}{p^2}\cdot dr-\frac{2q\cdot r}{p^3}\cdot dp,\\
 q\cdot\frac{\partial_q P}{d}&=3b\cdot\frac Ud\\
 &=-3\big(V\cdot b+C\cdot a\cdot(x^2-d\cdot y^2)\big).
\end{aligned}
\]
Hence each cofactor divided by \(d\) has denominator \(p^3\cdot P'(d)\) and numerator of degree at most two in \(d\). There is no \(q\) in the denominator.

To check the power of \(V\), extend the order of vanishing at any irreducible ambient polynomial to a common finite field of definition of all labels and jets. Call the valuation \(\nu\) and put \(\delta_d=\max(0,-\nu(d))\). The minimum valuation of the coefficients of a polynomial is additive under multiplication, by reduction modulo the maximal ideal after scaling. Factoring \(P\) therefore gives
\[
 0\le \nu(V)-\sum_d\delta_d.
\]
All coefficients of the resultant polynomial in \(s\) have degree at most \(5\sum_i60/i=735\) in \(d\). Multiplying the polynomial by a scalar of valuation \(735\delta_d\) makes its coefficients integral, so the same reciprocal argument gives \(\nu(R(d)\cdot\xi)\ge-735\delta_d\). The bound also holds for \(R(d)\) itself. The remaining factor \(b\cdot P'\) has degree at most four in \(d\). In the active summand the \(P'\) cancels against the cofactor denominator and its replacement has degree at most two. Thus \(D\) and every component of \(D\cdot M\) have valuation at least
\[
 740\nu(V)-739\sum_d\delta_d\ \ge\ \nu(V).
\]
All conjugates satisfy the same bound, hence so do normalized traces. The symmetric expression \(D\) and the traced components are rational over the ambient field. Regularity at every polynomial prime makes them polynomials, each divisible by \(V\).

### Homogeneity and the certificate

Scaling the six ambient variables leaves \(h,d\) fixed. Give \(\tau\) degree one and the six jets degrees \((0,1,0,2,1,0)\). Then \(J\cdot f_i\) has degree \(12-i\). Scaling a variable of weight \(j\) in the weighted resultant has exponent \(60/j\), so
\[
\begin{aligned}
 \deg R&=\sum_{i=1}^6 (12-i)\cdot\frac{60}{i}
             -60\left(1+2+\tfrac12\right)=1194,\\
 \deg D&=3+3\cdot740+3(3+1194)=5814.
\end{aligned}
\]
The degrees of the jets also hold on **each** simple branch. Apply the ambient Euler derivation to the six equations and subtract the formal weighted Euler identities. The jet Jacobian annihilates the difference between the derivatives of the jets and the indicated degrees times the jets. It is invertible, so this difference vanishes. Normalized trace commutes with the Euler derivation as well. A cofactor omitting a coordinate of degree \(j\) has degree \(2-j\), and its velocity has degree \(j-1\). Hence \(D\cdot M\) has degree \(5815\).

Below we check \(D\ne0\) at a point of \(F=0\). Since \(F\) is irreducible, \(D\) is coprime to \(F\). The field \(-M\) is regular at the generic point of \(F=0\), has zero divergence and sends \(F\) to \(A\). Thus \(N=-D\cdot M\) gives the certificate
\[
 N(F)=A\cdot D,\qquad D\cdot\operatorname{div}N-N(D)=0.
\]

### The resultant conventions

For clarity, the weighted resultant here is the irreducible equation for a common nonzero zero of general forms of the specified weights. Two systems enter the calculation. For weights \((1,1,2,1,2,3)\) and degrees \(1,\ldots,6\), substituting the corresponding powers of ordinary variables gives the twelfth power of the weighted resultant. For weights \((1,1,2)\) and degrees \(4,5,6\) it gives the square. Equalities of resultants are up to nonzero scalar throughout.

Here is a verification. Over the projective torus the incidence is irreducible, with one independent condition per form. Points on the boundary with a weight-one coordinate still impose all the conditions and have lower dimension. In the six-variable case, points with only weight two, only weight three, or both and no weight one impose respectively \(3,2,5\) conditions in dimension \(1,0,2\). In the three-variable case the remaining point imposes two conditions. Thus only the torus contributes a divisor. At a generic point of the incidence one can prescribe independent first derivatives of the forms except the last, using a weight-one coordinate set to one and the other coordinates in increasing order of weight. The zero is simple. Two points with different weight-one ratios impose two conditions per form. At fixed ratios in the six-variable case, a second point differing in weight two has at most three parameters and adds five conditions. If it differs only in weight three, it has one parameter and adds four conditions. In the three-variable case a distinct second point at fixed ratios has one parameter and adds three conditions. Thus the generic common zero is unique in weighted projective space. The ordinary lifts give twelve or two simple zeros, respectively. The ordinary resultant product formula, varying the last form, gives exactly these multiplicities. Dividing the ordinary degrees and variable scaling exponents by these multiplicities yields the conventions above.

## Restriction to the saved section

On \(x=q=0\), take \(y,a,r\) real and \(p\) purely imaginary. Put
\[
\begin{gathered}
 A_0=a^2,\qquad Y=y^2,\qquad T=r^6,\\
 H=A_0^3+Y^3,\qquad S=H+T=-p^6,\\
 \Delta_0=C^2\cdot A_0\cdot Y^2+4T.
\end{gathered}
\]
The factors \(p\cdot V\) and \(a\cdot y\) can first be assumed nonzero. The labels are \(0\) and the two roots of \(V\cdot(1-d^2)=C\cdot a\cdot Y\cdot d\). On the first sheet \(\lambda=H/S\), \(B=E=0\). On the other two sheets
\[
 \lambda=1,\qquad B=\frac{T}{A_0\cdot Y^2},\qquad E=\pm\sqrt{4B^2+C^2\cdot B}.
\]
Complete the square in \(t\). The remaining polynomial in \(x,z\) is
\[
\begin{aligned}
 G&=x^6+y^6+z^3+C\cdot x\cdot y^3\cdot z+C\cdot x\cdot y\cdot z^2\\
  &\quad-\frac{C^2\cdot x^2\cdot z^2}{4\lambda}
       +\big(B\cdot(x^4+y^4)+E\cdot x^2\cdot y^2\big)\cdot z.
\end{aligned}
\]
Write \(G_j=[\tau^j]G(u\cdot\tau,A_0+v\cdot\tau+w\cdot\tau^2)\). Thus \(G_0=-\lambda\cdot t^2\) equals \(H\) or \(S\). Define in succession
\[
 c_j=\frac12\cdot\left(\frac{G_j}{G_0}
  -\sum_{\substack{i+k=j\\1\le i,k\le3}}c_i\cdot c_k\right)
 \qquad(1\le j\le6).
\]
The first three equations prescribe the centered cubic \(t\cdot(1+c_1\cdot\tau+c_2\cdot\tau^2+c_3\cdot\tau^3)\). The last three become \(2G_0\cdot c_j\), for \(j=4,5,6\).

The resultant records the factors incurred in this elimination. Translating each time jet by a polynomial of the same weight in earlier variables and subtracting multiples of earlier equations preserve the resultant. Indeed these operations preserve the common-zero locus and hence multiply its irreducible equation by a unit, polynomial in the amount added and equal to one at zero. The first three translated equations are the time jets times \(2\lambda\cdot t\), giving the factor \((2\lambda\cdot t)^{60+30+20}\). Eliminating the three coordinate equations leaves the weighted resultant of the other three forms. In the ordinary resultant the eliminated coordinates have exponents \(1,2,3\), giving the sixth power of the ordinary three-form resultant, as required by the preceding multiplicities. The degrees in the last three forms are \(15,12,10\). Thus for the three-form weighted resultant \(\mathcal R_3\),
\[
\begin{aligned}
 R(d)&\propto J^{147}\cdot(2\lambda\cdot t)^{110}\cdot(2G_0)^{37}
          \cdot\mathcal R_3(c_4,c_5,c_6)\\
 &\propto J^{147}\cdot\lambda^{55}\cdot G_0^{92}\cdot\mathcal R_3(c_4,c_5,c_6).
\end{aligned}
\]

## Evaluating the three-form resultant

A \(19\times19\) determinant suffices. Let \(W_j\) denote the monomials of weight \(j\) in \((u,v,w)\), ordered by increasing exponent of \(w\), then of \(v\). For two triples \(X,Y'\) define the \(3\times3\) matrix \(L\) of divided differences of \(c_4,c_5,c_6\) by replacing the coordinates of \(X\) successively by those of \(Y'\), from first to last. In column \(j\) subtract the value after replacement from the value before replacement and divide by \(X_j-Y'_j\). Form a bordered matrix \(\mathcal B\) as follows.

* The upper left block is the coefficient matrix of the bidegree \((6,5)\) part of \(\det L\), with the \(16\) rows indexed by \(W_6(X)\) and \(12\) columns by \(W_5(Y')\).
* Append seven columns of coefficients in \(W_6\) of \(c_i\cdot W_{6-i}\), for \(i=4,5,6\), in that order.
* Append three rows of coefficients in \(W_5\) of \(c_i\cdot W_{5-i}\), for \(i=4,5\), and fill the lower right corner with zeros.

If \(\alpha\ne0\) is a common zero, evaluate the first sixteen rows at \(X=\alpha\). The seven new columns vanish. For the other columns, the adjugate identity gives \((\alpha_j-Y'_j)\cdot\det L(\alpha,Y')\in(c_4,c_5,c_6)\) for each \(j\). Choose \(\alpha_j\ne0\) and invert the linear factor by a geometric series through weight five. The weight-five part of the determinant thus lies in the span of the last three rows. This gives a dependence since some monomial of weight six is nonzero at \(\alpha\). The determinant is therefore divisible by \(\mathcal R_3\). Both have multidegree \((15,12,10)\), as each determinant term takes nine entries from the divided-difference block. The nonvanishing check below proves equality up to a nonzero constant.

For \(y=a=r=1\) take \(p^6=-3\). Reducing modulo \(11\) gives \(C=7\) and labels \(0,6,9\). The recurrence and matrix above give respectively
\[
 \det\mathcal B=3,\ 10,\ 9\pmod {11}.
\]
Every denominator here is invertible modulo \(11\), and \(p,V,b,P'\) are nonzero on all three sheets. This checks nonvanishing at this point in characteristic zero as well.

Finally \(\prod_d b=-C^2\cdot a^2\cdot y^4/V^2\) and \(\prod_d P'=V\cdot\Delta_0\) on the section. Substitution gives
\[
\begin{aligned}
 D&\propto p^{2319}\cdot r^{453}\cdot a^{590}\cdot y^{1180}\\
  &\quad{}\cdot\Delta_0\cdot H^{55}\cdot\prod_d \big(G_0^{92}\cdot\det\mathcal B\big).
\end{aligned}
\]
The right side is understood after cancellation as a polynomial on the entire section. The factors where \(a\cdot y\cdot r=0\) belong to the support already from the ambient factors \(b\) and \(V\).

## Polynomials for the non-coordinate curves

Here is how to reproduce the [display program](../divisors/triple-deck-k3.json). Expanding before numerical evaluation avoids computing nearly singular determinants close to the coordinate curves.

Write \(L\) for the coefficient of \(x^2\cdot z^2\) in \(G\), at first an independent parameter. Put
\[
 \Psi(Z;B,E,L)=
   \left.G_0^{92}\cdot\det\mathcal B\right|_{y=1,\ A_0=Z}.
\]
This is a polynomial. Indeed, repeat the time-jet elimination for the equation \(t^2+G=0\), with \(t^2=-G_0\). Its six-form resultant is polynomial and even in \(t\), and gives this expression up to a constant. In general,
\[
 G_0^{92}\cdot\det\mathcal B
       = y^{312}\cdot\Psi(A_0/Y;B,E,L).
\]
Scaling \(y,A_0\) by weights \(1,2\) and the jets \(u,v,w\) by \(1,2,2\) leaves the normalized jets unchanged. The power is therefore \(6\cdot92-60-2\cdot60-2\cdot30=312\).

Use three integer coefficient tables \(f,g,h\). In each, column \(i\) and row \(j\) give the coefficient of \(Z^i\cdot W^j\), counting from zero. Each row is a space-separated list of signed big-endian integers in Base64, with the token `0` for zero. The tables satisfy
\[
\begin{aligned}
 \Psi(Z;0,0,W)&\ \propto\ f(Z,W),\\
 \Psi(Z;W,E,-25/196)&\ \propto\ g(Z,W)+392E\cdot h(Z,W),\\
 E^2&=4W^2+25W/49.
\end{aligned}
\]
The second proportionality uses a single constant for both signs of \(E\). Multiplying the two signs gives
\[
 k(Z,W)=g(Z,W)^2-56^2\cdot W\cdot(25+196W)\cdot h(Z,W)^2.
\]
The site expands this product with integer arithmetic before rounding any coefficients. The two homogeneous factors are
\[
\begin{aligned}
 P_0 &= \sum_{i,j} f_{ij}\cdot A_0^i\cdot Y^{120-i}\cdot(-25S)^j\cdot(196H)^{30-j},\\
 P_1 &= \sum_{i,j} k_{ij}\cdot A_0^{148+i-j}\cdot Y^{372-i-2j}\cdot T^j .
\end{aligned}
\]
All exponents at nonzero coefficients are nonnegative. There are \(3383\) and \(28844\) terms respectively. Substituting \(W=-25S/(196H)\) on the first sheet and \(W=T/(A_0\cdot Y^2)\) on the other two gives
\[
 \prod_d(G_0^{92}\cdot\det\mathcal B)
    \ \propto\ a^{-296}\cdot y^{-48}\cdot H^{-30}\cdot P_0\cdot P_1.
\]
Consequently on the entire section
\[
\begin{aligned}
 D&\propto p^{2319}\cdot r^{453}\cdot a^{294}\cdot y^{1132}\\
  &\quad{}\cdot\Delta_0\cdot H^{25}\cdot P_0\cdot P_1.
\end{aligned}
\]
On the real sphere \(p\) is nonzero. Vanishing of \(H\) forces \(a=y=0\), and vanishing of \(\Delta_0\) forces \(r=0\). Thus the full real support is
\[
 a\cdot y\cdot r\cdot P_0\cdot P_1=0.
\]

Both non-coordinate factors contribute real curves. For example, at \((a,y)=(1,1)\) the signs of \(P_0\) at \(r=1,2,3\) are \(-,+,-\). At \((a,y)=(1,3)\) the signs of \(P_1\) at the same values are \(+,-,+\). These strict signs persist for nearby ratios \(a/y\). The display uses finite sampling, so very close strands may merge and very small loops or isolated points can be missed.

### Checking the tables

The [independent check](../../scripts/verify-deck-grids.py) with the option `--full` uses integer determinants and polynomial interpolation. It checks identities, including the relative factor \(392\), up to the two irrelevant scalar constants.

The degree in \(Z\) is at most \(156\) by the scaling above. The degree in \(L\) is at most \(30\) since every occurrence costs two powers of \(u\), and the resultant has total \(u\)-scaling exponent \(60\). The total degree in \(B,E\) is at most \(92\). Indeed \(G_0^j\cdot c_j\) has degree at most \(j\) in them. Applying the determinant to these cleared forms gives degree at most \(4\cdot15+5\cdot12+6\cdot10=180\), and introduces an extra factor \(G_0^{88}\) of degree \(88\). Reduction by the quadratic for \(E\) preserves the bound.

For each \(Z=1,\ldots,157\), one can therefore verify the first identity at the \(31\) integers \(W=3,\ldots,33\). For the second, use \(W=C^2/(n^2-4)\) and \(E=\pm n\cdot W\) for \(n=3,\ldots,95\). These give \(93\) distinct values of \(W\) with both signs available and all denominators nonzero. The even and odd parts are determined separately.

The two rounded surfaces are exchanged by the antipodal map. On the [saved section](slice.json) write \((x,y,p,a,q,r)=(X_0,X_1,X_2,Y_0,Y_1,Y_2)\) and set \(x=q=0\) and \(p=i\cdot s\), with \(s,y,a,r\) real. The equation becomes
\[
                    s^6=y^6+a^6+r^6.
\]
Taking \(s=1\) or \(s=-1\) and then projecting radially to the unit sphere gives the two components.

Three bright curves on each component come from the coordinate planes \(a=0\), \(y=0\), \(r=0\). The others come from the highest-weight parts of the path equations on the three sheets of the cubic. Away from those planes, a bright point is where a nonconstant polynomial path of degrees at most \((1,2,3)\) through the corresponding point stays on the same level of a sheet with \(y\) fixed. The path may be complex. The two polynomials that detect these paths have degrees \(420\) and \(1040\) on the section.

The target numerator \(x^3\cdot a^3\) vanishes throughout this plane. We choose a denominator on the fourfold before restricting to the plane. A degree-\(75{,}592\) clearing for the [solution](../../data/triple-deck-k3/solution.md) is
\[
 D=D_*^{13}\cdot F_p^2,\qquad F_p=\partial_pF.
\]
Here \(D_*\) is a degree-\(5814\) polynomial controlling the paths. On the section \(F_p=6p^5\), so this extra factor contributes no new points. The calculation uses the pencil of `kejace`, the weighted integration argument of `benediamond` and the transport and trace methods of `fqlx` and Jason Long (`HeadOfNaps`). OpenAI Codex assisted with the computation and visualization.

## Choosing the endpoint in the weighted integration proof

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
The [cubic factorization](../../data/triple-deck-k3/solution.md#a-cubic-of-slopes) gives \(H_d=F\). As in the [solution](../../data/triple-deck-k3/solution.md#integration-at-fixed-slope), write \(Z=q\cdot\partial_q-r\cdot\partial_r\). At the generic point \(Z(d)\ne0\) on every sheet. Otherwise differentiating \(P(d)=0\) gives \(b\cdot(U-d\cdot V)=0\), yet none of \(1,-1,U/V\) is a root. Thus the chart has nonzero Jacobian \(6a\cdot Z(d)\).

Keep \(h,d\) fixed and use the path
\[
\begin{aligned}
 X_\tau&=x+u\cdot\tau,& Y_\tau&=y\cdot(1-\tau),\\
 Z_\tau&=z+v\cdot\tau+w\cdot\tau^2,&
 T_\tau&=t+\rho\cdot\tau+\sigma\cdot\tau^2+\ell\cdot\tau^3 .
\end{aligned}
\]
The six unknowns \((u,v,w,\rho,\sigma,\ell)\) have weights \((1,1,2,1,2,3)\) given by their powers of \(\tau\). For \(1\le i\le6\) put
\[
\begin{aligned}
 \widehat f_i&=[\tau^i]H_d(X_\tau,Y_\tau,Z_\tau,T_\tau),\\
 f_i&=[\tau^i]H_d(X_\tau,y,Z_\tau,T_\tau).
\end{aligned}
\]
We solve \(\widehat f_i=0\), so the level is constant along the path. The part of weight \(i\) in \(\widehat f_i\) is exactly \(f_i\). Every use of the moving term \(-y\cdot\tau\) consumes a power of \(\tau\) without contributing any weight in the unknowns. This is why the displayed resultant tests paths with **fixed** \(y\), although the proof moves \(y\).

The resultant below is nonzero at the generic point on every sheet. Consequently every nonconstant path of the allowed degrees on this level has nonzero \(y\)-slope. Otherwise the other six coefficients would give a common nonzero zero of the \(f_i\). Thus in [the path construction](../../formal/lean/HodgeComputer/Constructions/PolynomialCurves/CurveFamily.lean) we can choose \(y\) as the coordinate to vanish at the endpoint. Rescaling time to put its root at one gives precisely the path above. There are only finitely many solutions for the six unknowns, since a positive-dimensional component would meet infinity in the weighted projective closure, where the equations are \(f_i=0\). The estimates work on each branch, so the normalized trace may use any one orbit.

### The polynomial controlling the paths

To evaluate coefficients even at \(q=0\), substitute
\[
\begin{aligned}
 U/d&=-V-C\cdot a\cdot(x^2-d\cdot y^2)/b,\\
 \lambda&=1-\frac{V}{p^6}\cdot\left(U\cdot d-V-\frac{C\cdot a\cdot(x^2-d\cdot y^2)}b\right).
\end{aligned}
\]
Make this substitution **after** forming the path equations. Put \(J=p^6\cdot b^2\). Both \(J\cdot \widehat f_i\) and \(J\cdot f_i\) now have polynomial coefficients of degree at most five in \(d\).

Let \(\mathcal R\) denote the weighted resultant of six forms of degrees \(1,\ldots,6\) in these unknowns. Its degree in form \(i\) is \(60/i\), as justified below. Set
\[
\begin{aligned}
 R(d)&=\mathcal R(J\cdot f_1,\ldots,J\cdot f_6),\\
 D_*&=p^3\cdot V^{740}\cdot\prod_{P(d)=0}\big(b\cdot P'(d)\cdot R(d)\big).
\end{aligned}
\]
Here \(P'\) differentiates in \(d\). We retain the factors for the chart and the collisions of the labels. No minimality is claimed.

## Why the resultant bounds every moving path

Extend the order \(\nu\) along an irreducible ambient polynomial to a common field of definition of the labels and paths, keeping the normalization downstairs. Write \(\delta_d=\max(0,-\nu(d))\). The minimum valuation of the coefficients is additive under polynomial multiplication, by scaling and reducing modulo the maximal ideal. Applying this to \(P\) factored over the labels gives \(\sum_d\delta_d\le\nu(V)\).

Multiply the six equations \(J\cdot \widehat f_i=0\) on a sheet by a scalar of valuation \(5\delta_d\). Their coefficients are now integral, and the resultant of their highest parts has valuation
\[
 L_d=\nu(R(d))+735\delta_d\ge0,\qquad 735=5\sum_{i=1}^6\frac{60}{i}.
\]
Since \(b\cdot P'(d)\) has degree at most four in \(d\),
\[
 \nu(D_*)\ge 3\nu(p)+740\nu(V)-739\sum_d\delta_d+\sum_d L_d
 \ge 3\nu(p)+\nu(V)+\sum_d L_d.
\]
The symmetric expression \(D_*\) is therefore a polynomial. Its nonvanishing at a point of \(F=0\) is checked below.

**Path coefficient bound.** Each unknown \(\xi\) of weight \(j\) satisfies \(\nu(\xi)\ge-j\cdot L_d\). Indeed, let \(m\) be the largest of the numbers \(-\nu(\xi)/j\). If \(m>0\), rescale the unknowns by their weights using an element of valuation \(m\), extending the field if necessary. The tuple is now integral with a unit entry. On multiplying equation \(i\) by the \(i\)-th power of the scaling element, all terms of lower weight acquire valuation at least \(m\). Hence each highest form at the rescaled tuple has valuation at least \(m\).

To infer \(L_d\ge m\), the reduced resultant must belong to the ideal of the six universal forms wherever one unknown is invertible. The incidence there is a reduced complete intersection. Indeed, where any weight-one variable is nonzero the six equations solve for six independent coefficients. The strata with only weight two, only weight three, or both but no weight one have codimensions \(4,5,3\) in the punctured cone and save only \(3,4,1\) equations respectively. Thus all components meet the weight-one charts, and the complete intersection is generically reduced with no embedded components. The resultant vanishes on this incidence, giving the required ideal membership. Evaluate on the chart of the unit entry.

## The field from the proof

Write \(\Omega=dx\wedge dy\wedge dp\wedge da\wedge dq\wedge dr\). On each branch form the six-form
\[
 \frac{X_\tau^3\cdot Z_\tau}{36}\cdot
 \mathrm d X_\tau\wedge\mathrm d Y_\tau\wedge\mathrm d Z_\tau\wedge\mathrm d T_\tau
 \wedge\mathrm dh\wedge\mathrm d\log d .
\]
Differentiate the path coefficients too. Take the coefficient of \(\mathrm d\tau\) placed first and integrate it from one back to zero. Sum over the three labels, with normalized traces on the path and splitting fields as in the [solution](../../data/triple-deck-k3/solution.md#adding-the-three-contributions). Call the result \(\iota_M\Omega\).

Expansion along the time column gives exactly the [integrated cofactors](../../formal/lean/HodgeComputer/Constructions/PolynomialCurves/WeightedIntegration.lean). Wedging with \(\mathrm d h\wedge\mathrm d d\) removes derivatives in the two fixed directions and effects the [change of coordinates](../../formal/lean/HodgeComputer/Constructions/PolynomialCurves/AmbientPullback.lean). The factor \(1/d\) in the density supplies \(\mathrm d\log d\). Since the path stays on its level, and the endpoint at \(\tau=1\) has \(Y_\tau=0\), the proof gives
\[
 M(F)=0,\qquad \operatorname{div} M=A,\qquad W=M/F^2.
\]
Here \(W\) is the primitive used in [pole reduction](../../formal/lean/HodgeComputer/Constructions/DoubleOctic/PoleReduction.lean).

### Poles of the traced field

Use logarithmic differentials at the chosen divisor. In a basis containing \(\mathrm d\pi/\pi\) for a local parameter \(\pi\) and differentials lifting a separating residue transcendence basis, differentiation preserves lower bounds on valuation. This remains true upstairs. Indeed \(\pi\) is a unit times the \(e\)-th power of a uniformizer, with \(e\) the ramification index, and the residue extension is separable. In passing back to ordinary differentials the whole wedge loses at most one order, since the logarithmic direction occurs at most once.

In units of \(L_d\), the density costs \(3+2\) and the four path differentials cost \(1+0+2+3\). Also \(\mathrm d\log d\) has integral logarithmic coefficients, and \(\mathrm dh=h\cdot(\mathrm d\log q+\mathrm d\log r-2\mathrm d\log p)\). Hence the coefficients of a sheet contribution have orders at least
\[
 -11L_d+\nu(q)+\nu(r)-2\nu(p)-1.
\]
Integration in \(\tau\) preserves the bound. If \(\nu(D_*)>0\), the bound is at least \(-12\nu(D_*)\).

If \(\nu(D_*)=0\), then \(p,r\) are units and all the path coefficients are integral. When \(q\) vanishes its order offsets the possible loss of one. Otherwise the labels are units as well, by their product \(U/V\). All differentials are then ordinary regular differentials upstairs, and the loss downstairs is at most \((e-1)/e<1\) from the single uniformizer differential. The bound holds for every conjugate and traced coefficients have integral orders. This proves that \(D_*^{12}\cdot M\) is polynomial, including at ramification.

### Degree and pole reduction

Under physical scaling the labels \(h,d\) have degree zero. Keep \(\tau\) fixed and give the six unknowns degrees \((1,2,2,3,3,3)\), the degrees of their coordinates. Then \(J\cdot f_i\) scales with degree twelve. Scaling an unknown of weight \(j\) acts on the resultant with exponent \(60/j\). Thus
\[
\begin{aligned}
 \deg R&=12\cdot147-60\cdot(1+2+1+3+3/2+1)=1194,\\
 \deg D_*&=3+3\cdot740+3\cdot(3+1194)=5814.
\end{aligned}
\]
The scaling degrees hold on each branch. Indeed, divide each path coordinate and its coefficients by the corresponding power of \(y\) at the generic point. The resulting finite system is defined over degree-zero functions. Its solutions are algebraic over those functions, hence killed by the Euler derivation. The six-form above has degree twelve, so \(M\) has degree seven.

Choose the transverse coordinate \(p\) in [pole reduction](../../formal/lean/HodgeComputer/Constructions/DoubleOctic/PoleReduction.lean). Put
\[
 F_p=6p^5+3C\cdot x\cdot a^2\cdot p^2,\qquad
 U_0=\frac{\partial_p}{F_p},\qquad
 L_i=\sum_j\partial_j\big((U_0)_i\cdot M_j-M_i\cdot(U_0)_j\big).
\]
The nonvanishing check below shows that \(D_*\) and \(F_p\) are prime to the irreducible \(F\). Thus \(M\) is regular at \((F)\) and \(W=M/F^2\) has pole order exactly two. Indeed if \(M=F\cdot M'\) with \(M'\) regular there, tangency would give \(A=F\cdot\operatorname{div}M'\), which is impossible.

The least sufficient bound in the proof therefore gives a single reduction. Adding the curl of \((M\wedge U_0)/F\) to \(W\) gives \(-L/F\), since \(U_0(F)=1\) and \(M(F)=0\). The divergence of \(L\) is zero by antisymmetry, so normalization returns \(L\) with \(L(F)=A\).

The field \(L\) has degree one. A derivative adds at most one order along each prime pole. Hence a [common denominator](../../formal/lean/HodgeComputer/Constructions/DoubleOctic/Legal.lean) for \(L\) and the zero divergence correction is
\[
 D=D_*^{13}\cdot F_p^2,\qquad \deg D=13\cdot5814+10=75{,}592.
\]
In particular \(N=D\cdot L\) is polynomial and satisfies \(N(F)=A\cdot D\) and \(D\cdot\operatorname{div}N-N(D)=0\). Since \(D\) is homogeneous and prime to \(F\), [homogeneous extraction](../../formal/lean/HodgeComputer/Constructions/ResidueCalculus/HomogeneousCertificate.lean) can take \(D\) itself as initial representative. The resulting denominator \((F_p\cdot D)^{75{,}599}\) has precisely the same support as \(D\).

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
Every denominator here is invertible modulo \(11\), and \(p,V,b,P'\) are nonzero on all three sheets. Here \(F_p=6p^5\ne0\) too. This proves \(D_*\cdot F_p\ne0\) at the indicated point of \(F=0\) in characteristic zero.

Finally \(\prod_d b=-C^2\cdot a^2\cdot y^4/V^2\) and \(\prod_d P'=V\cdot\Delta_0\) on the section. Substitution gives
\[
\begin{aligned}
 D_*&\propto p^{2319}\cdot r^{453}\cdot a^{590}\cdot y^{1180}\\
  &\quad{}\cdot\Delta_0\cdot H^{55}\cdot\prod_d \big(G_0^{92}\cdot\det\mathcal B\big).
\end{aligned}
\]
The right side is understood after cancellation as a polynomial on the entire section. The factors where \(a\cdot y\cdot r=0\) belong to the support already from the ambient factors \(b\) and \(V\).

## Polynomials for the non-coordinate curves

Here is how to reproduce the [display program](divisor.json). Expanding before numerical evaluation avoids computing nearly singular determinants close to the coordinate curves.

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
 D_*&\propto p^{2319}\cdot r^{453}\cdot a^{294}\cdot y^{1132}\\
  &\quad{}\cdot\Delta_0\cdot H^{25}\cdot P_0\cdot P_1.
\end{aligned}
\]
Since \(x=0\), the [display program](divisor.json) evaluates the restriction
\[
 D=36p^{10}\cdot D_*^{13}
\]
up to a nonzero scalar. The factor \(p\) already divides \(D_*\), so the reduced zero sets agree. On the real sphere \(p\) is nonzero. Vanishing of \(H\) forces \(a=y=0\), and vanishing of \(\Delta_0\) forces \(r=0\). Thus the full real support is
\[
 a\cdot y\cdot r\cdot P_0\cdot P_1=0.
\]

Both non-coordinate factors contribute real curves. For example, at \((a,y)=(1,1)\) the signs of \(P_0\) at \(r=1,2,3\) are \(-,+,-\). At \((a,y)=(1,3)\) the signs of \(P_1\) at the same values are \(+,-,+\). These strict signs persist for nearby ratios \(a/y\). The display uses finite sampling, so very close strands may merge and very small loops or isolated points can be missed.

### Checking the tables

The [independent check](../../scripts/verify-deck-grids.py) with the option `--full` uses integer determinants and polynomial interpolation. It checks identities, including the relative factor \(392\), up to the two irrelevant scalar constants.

The degree in \(Z\) is at most \(156\) by the scaling above. The degree in \(L\) is at most \(30\) since every occurrence costs two powers of \(u\), and the resultant has total \(u\)-scaling exponent \(60\). The total degree in \(B,E\) is at most \(92\). Indeed \(G_0^j\cdot c_j\) has degree at most \(j\) in them. Applying the determinant to these cleared forms gives degree at most \(4\cdot15+5\cdot12+6\cdot10=180\), and introduces an extra factor \(G_0^{88}\) of degree \(88\). Reduction by the quadratic for \(E\) preserves the bound.

For each \(Z=1,\ldots,157\), one can therefore verify the first identity at the \(31\) integers \(W=3,\ldots,33\). For the second, use \(W=C^2/(n^2-4)\) and \(E=\pm n\cdot W\) for \(n=3,\ldots,95\). These give \(93\) distinct values of \(W\) with both signs available and all denominators nonzero. The even and odd parts are determined separately.

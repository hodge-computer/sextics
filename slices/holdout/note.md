On the [saved section](slice.json) write the coordinates as
\[
 (ix,a,c,iz,a/2,c)
\]
with \(x,a,c,z\) real. The divisor includes the cuts \(c=\pm z\), \(x=0\) and \(4x^3=a^2z\). A further factor tests for polynomial curves on a quotient of the fourfold. The viewer cannot yet trace that factor, so the divisor switch is disabled.

A degree-\(44{,}302\) polynomial clears a field in the [solution](../../data/holdout/solution.md). The same calculation works for the [ternary deformation](../holdout-ternary-deformation/note.md). It uses the Fermat cover of `fqlx` and the deformation of `hodgepodgeconjecture`. The clearing calculation was prepared for `benediamond` with OpenAI Codex assistance.

## The three factors

Use ambient coordinates \((x_0,x_1,x_2,u,y,v)\). Write \(F=f(x)+y\cdot L(x)+y^6+B\), where
\[
\begin{aligned}
 f(x)&=\sum_i x_i^6+\delta\cdot(x_0^5x_1+2x_1^5x_2+x_2^5x_0),\\
 L(x)&=u\cdot x_0^3x_1+v\cdot x_1^3x_2,\qquad B=u^6+v^6.
\end{aligned}
\]
Take \(\delta=0\) here and \(1/14\) for the deformation. Put \(F_0=\partial_{x_0}F\). A common clearing is
\[
 D=B^2\cdot F_0^2\cdot N^{10},\qquad N=\prod_{\lambda^3=B}R_\lambda .
\]
On this section \(B=c^6-z^6\) and \(F_0=3ix^2\cdot(2x^3-a^2z/2)\). The zero set of \(D\) is that of \(B\cdot F_0\cdot N\), of degree \(4439\) before removing any further multiplicities.

Set \(\lambda=T^2\) on the cover \(T^6=B\). Writing \(S=s\) and \(P=T\cdot p\) in the quotient gives
\[
 H(X,s,p)=f(X)+p\cdot L(X)+s^3-3\lambda\cdot s p^2 .
\]
Keep \(u,v,\lambda\) fixed. Consider the paths
\[
 C_\rho(t)=\big(x_0+\rho t,x_1+at,x_2+bt,
       y^2+\lambda+et+gt^2,y+ct+dt^2\big),
\]
where the letters \(a,b,c,e,d,g\) now denote curve coefficients. Define \(R_\lambda\) to be the reduced weighted resultant of the six forms
\[
 H_j=[t^j]H(C_0(t)),\qquad 1\le j\le6,
\]
in these coefficients of weights \((1,1,1,1,2,2)\). Thus \(R_\lambda=0\) detects a nonconstant path with **fixed** first coordinate, possibly over the complex numbers. The norm \(N\) has real values on this section with a real normalization. Conjugation permutes the sheets and changes the signs of \(x_0,u\) together, preserving the six forms.

## Why this resultant controls the moving paths

For \(\rho=1\) the equations \([t^j]H(C_1(t))=0\) have highest weighted parts \(H_j\). Off \(R_\lambda=0\) there are no solutions at infinity. Weighted homogenization gives a finite complete intersection of length
\[
 \frac{1\cdot2\cdot3\cdot4\cdot5\cdot6}{1\cdot1\cdot1\cdot1\cdot2\cdot2}=180.
\]
Indeed the leading forms are a homogeneous system of parameters, hence a regular sequence. The homogenizing variable is regular on the homogenized intersection, and the length follows by evaluating the Hilbert series at one. Nonvanishing is checked below.

To compute the resultant degrees, replace \(d,g\) by squares and take the ordinary homogeneous resultant. It gives the fourth power of the reduced resultant up to a scalar. A general system on the resultant has a single simple weighted root with all coordinates nonzero, giving four simple lifts. To see uniqueness, two distinct points with independent projections to the four linear coordinates impose twelve conditions. Proportional nonzero projections cost three dimensions and save just one condition, in degree one. On the pure weight-two line the three even equations already impose three conditions. On a linear chart the first five degrees allow independent first derivatives at a point. Thus the generic root is simple.

The reduced multidegrees are \(180/j\), with sum \(441\). Scaling a coefficient variable of weight \(w\) by \(r\) contributes \(r^{180/w}\). Under physical scaling give \(\lambda\) degree two and the six coefficient variables degrees \((1,1,1,2,1,2)\) with \(t\) fixed. Each equation scales with degree six. Hence
\[
 \deg R_\lambda=6\cdot441-180\cdot5-90\cdot3=1476,\qquad
 \deg N=4428 .
\]

## From one path to the traced field

Choose any solution with \(\rho=1\) over the generic point. Substituting \(t=-x_0\cdot r\) makes its first coordinate vanish at \(r=1\). This is precisely a choice of path in [weighted integration](../../docs/04-explicit-constructions.md#412-integration-on-variable-levels). The integral runs from that endpoint back to the given point. The normalized field trace can average a single Galois orbit. The estimate below works on every branch, so it requires no transitivity assertion about the 180 solutions.

Write \(\Omega=dx_0\wedge dx_1\wedge dx_2\wedge du\wedge dy\wedge dv\), \(\theta=d\lambda/(2\lambda)\) and \(\omega=u\,dv-v\,du\). The quotient density times \(dX_0\wedge dX_1\wedge dX_2\wedge dS\wedge dP\wedge d\beta\) is
\[
 \frac{u^3 X_0^3 s}{2\lambda^2}\,
 dX_0\wedge dX_1\wedge dX_2\wedge ds\wedge(dp+p\theta)\wedge\omega .
\]
Indeed \(dP=T\cdot(dp+p\theta)\) and \(d\beta=u^5\omega/T^7\). Substitute the path, differentiating its coefficients too, and integrate the coefficient of \(dr\) placed first from one to zero. Expansion along the time column gives the Cramer current in the proof. After the solution's deck cancellation and normalized traces the five-form is \(\iota_V\Omega\), with
\[
 V(F)=0,\qquad \operatorname{div}V=A=x_0^3u^3.
\]
The primitive used in pole reduction is \(V/F^2\). Physical scaling preserves each irreducible component of the incidence family since the scaling group is connected. The six-form scales with degree twelve, so \(V\) has degree seven even for a single orbit.

## Bounding the poles

Let \(\nu\) be the order along a prime divisor in the ambient space, extended to a splitting field with the same normalization downstairs. On each branch, a curve coefficient of weight \(w\) has order at least \(-w\cdot\nu(R_\lambda)\). Indeed, if the worst order divided by weight is \(-m<0\), rescale each coefficient by an element of order \(m\) raised to its weight. The tuple is now integral with a unit entry. At this tuple all leading forms have order at least \(m\), since every lower-weight term in the moving equations gains at least that much.

Here one needs the resultant itself to belong locally to the ideal of the universal forms on the punctured cone of curve coefficients. Where a weight-one variable is nonzero the universal incidence is a vector bundle. The pure weight-two locus has codimension four and saves only the three odd equations, so it contributes no component. The incidence is a generically reduced complete intersection, hence reduced. As the resultant vanishes there, this proves the local membership, and therefore \(m\le\nu(R_\lambda)\le\nu(N)\).

Use logarithmic differentials at the divisor. Differentiation preserves the order bound in a basis containing \(d\pi/\pi\) for a local parameter \(\pi\), together with differentials of lifts of a separating residue transcendence basis. Indeed upstairs \(\pi\) is a unit times a uniformizer to the ramification index, and the residue extension is separable. In the six-form \(X_0=(1-r)x_0\) is integral. The two other linear differentials cost one weight each, and \(s,ds,dp+p\theta\) cost two each. The total is eight. Polynomial integration preserves this bound. Passing back to ordinary differentials costs at most one order in the entire wedge. Thus
\[
 \nu(V_i)\ \ge\ -8\nu(N)-\tfrac23\nu(B)-1 .
\]
Away from \(BN=0\) all the functions differentiated upstairs are integral and \(\lambda\) is a unit. For ordinary differentials the loss is then at most \((e-1)/e<1\) at ramification index \(e\), again because the uniformizer differential occurs at most once. The traced field has integral orders downstairs. This excludes poles there, even at branch collisions. Since \(B\) is squarefree, \(B\cdot N^9\) clears \(V\).

## Pole reduction and the homogeneous denominator

Take \(U=\partial_{x_0}/F_0\) and put
\[
 b_i=\sum_j\partial_j(U_iV_j-V_iU_j).
\]
The nonvanishing check below gives regularity of \(V\) along \(F=0\). The pole of \(V/F^2\) there is exactly double. Otherwise \(V=F\cdot Z\) with \(Z\) regular and tangent, forcing \(F\mid A\). The [pole reduction](../../formal/lean/HodgeComputer/Constructions/DoubleOctic/PoleReduction.lean) uses the least sufficient pole bound. Its single step adds the curl of \((V\wedge U)/F\) to \(V/F^2\), giving \(-b/F\). The normalization returns \(b\), since the divergence of a curl vanishes. Contraction with \(dF\) gives \(b(F)=\operatorname{div}V=A\).

A derivative adds at most one order along each prime pole. Thus \(D=B^2\cdot F_0^2\cdot N^{10}\) clears \(b\), which is homogeneous of degree one. This is an admissible [common denominator](../../formal/lean/HodgeComputer/Constructions/DoubleOctic/Legal.lean) for the field and the zero divergence correction. The [homogenization](../../formal/lean/HodgeComputer/Constructions/ResidueCalculus/HomogeneousCertificate.lean) keeps the whole initial form of \(D\), multiplies by the chosen derivative \(F_0\), then raises the result to the power \(44307+2\). The resulting \((F_0\cdot D)^{44309}\) has exactly the same zero set. The formal proof leaves the path and clearing unspecified. The choices and degree bound here specialize that construction.

## Checking coprimality

The following test is in \(\mathbb F_{103}\), in ambient coordinates. Both points have \(F=0\) and \(B=1\).

| \(\delta\) | \((x_0,x_1,x_2,u,y,v)\) | \(F_0\) |
|---|---|---|
| \(0\) | \((1,1,7,7,4,21)\) | \(90\) |
| \(1/14\) | \((1,2,7,7,7,21)\) | \(96\) |

For each \(\lambda=1,46^2,56^2\), solve \(H_1,H_2\) successively for \(e,g\). The common pivot \(3((y^2+\lambda)^2-\lambda y^2)\) is nonzero in all six cases. In weights \((1,1,1,2)\) on \(a,b,c,d\), form the matrix whose columns are all monomial multiples of the four remaining forms of total weight 14. There are 372 rows and 584 columns. Row reduction gives rank 372 in each case. In particular the ideal contains \(a^{14},b^{14},c^{14},d^7\), ruling out a nonzero common root. The points lift in \(x_0\) since \(F_0\ne0\), preserving nonvanishing of all three resultants. Primality of \(F\) now gives coprimality.

## Evaluating one sheet

There is a \(94\times94\) determinant on a pivot chart. Let \(h\) be the common pivot above and \(K_3,\ldots,K_6\) the remaining forms after substitution. Dividing \(H_1,H_2\) by \(h\) and eliminating their two variables by triangular changes gives
\[
 R_\lambda=h^{270}\cdot\operatorname{Res}_{1,1,1,2}(K_3,K_4,K_5,K_6)
\]
up to a fixed scalar. The exponent is \(180+90\) from their multidegrees. The reduced four-form resultant has multidegrees \((60,45,36,30)\), by the same squaring argument with two lifts.

Let \(M_j\) have as columns all weight-\(j\) monomial multiples of the \(K_i\), omitting \(a^3K_4\) in \(M_7\). Put \(k=[a^3]K_3\). Form the matrix of divided differences of the four forms in \(Z=(a,b,c,d)\) and \(Z'\), replacing one variable at a time from left to right. Let \(E\) be the coefficient matrix of bidegree \((7,6)\) in its determinant, with rows indexed by the weight-seven monomials in \(Z\). Then up to sign and normalization,
\[
 R_\lambda=\frac{h^{270}}{k}\cdot
 \det\begin{pmatrix}E&M_7\\M_6^{\mathsf T}&0\end{pmatrix}.
\]
The block row sizes are \(70,24\) and the column sizes are \(50,44\).

Indeed, at a common nonzero root \(Z\), each \(Z_i-Z'_i\) kills the divided-difference determinant modulo the primed forms by the adjugate identity. Choose \(Z_i\ne0\) and compare successive primed weights starting at zero. Each primed component lies in that ideal. Thus evaluation at \(Z\) kills \(M_7\) and sends \(E\) into the row span of \(M_6^{\mathsf T}\). The block determinant also vanishes when \(k=0\) by the relation \(K_4K_3-K_3K_4=0\) among the retained columns. Its multidegrees \((61,45,36,30)\) account for precisely these two factors, and at \(a^3,b^4,c^5,d^3\) the block matrix is a permutation matrix.

## What remains for the viewer

The [divisor program](../../scripts/divisors.py) allows 4096 nodes and has no determinant operation. We lack a stable evaluation of the three sheets within that budget. A failed pivot need not be a zero of the resultant. Tracing just \(B\) and \(F_0\) would omit the path condition.

One source of poor conditioning can be removed on the surface. Write \(R_{i,\lambda}\) for the resultant fixing \(x_i\), so \(R_{0,\lambda}=R_\lambda\). On \(F=0\), with compatible normalizations,
\[
 x_i^{180}\cdot R_{0,\lambda}=x_0^{180}\cdot R_{i,\lambda}.
\]
Indeed, for a path with linear slopes \(p_j\) and \(p_0=0\), put \(\mu=-p_i/x_i\). Replace each coordinate of weight \(w\) by \((1+\mu t)^w\cdot C_j(t/(1+\mu t))\). This kills the \(i\)-th slope. The two free linear slopes change by determinant \(\pm x_0/x_i\), and the other changes are triangular with unit diagonal. Weighted homogeneity and the zero constant term of the level equation give a triangular change of the equations with the same diagonal. The resultant character gives the identity. On a chart where \(x_i\ne0\), a tracer could test \(x_0=0\) separately and use \(R_{i,\lambda}\), avoiding a factor \(x_0^{540}\) in the norm.

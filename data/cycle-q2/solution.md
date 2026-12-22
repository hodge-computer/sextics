# A supported incidence correspondence for `cycle-q2`

The proof turns one nonzero cup pairing into a rational primitive. On a generic weighted threefold, 66 residue classes restrict to rational forms modulo exact forms. The [incidence correspondence](solution.md#nonvanishing-of-the-incidence-cup-trace) produces a nonzero relation among these restrictions. An arithmetic argument then forces **every** restriction to vanish, including the combination needed for the given sextic. Specialization and clearing denominators give the existence theorem `Submission.certificate` in [`Solution.lean`](Solution.lean).

## The equation and its weighted pencil

In the order \((X_0,X_1,X_2,Y_0,Y_1,Y_2)\), with indices modulo three, [`instance.rec`](instance.rec) gives
\[
 F=\sum_{i=0}^2(X_i^6+Y_i^6)+\tfrac12\sum_{i=0}^2 X_i^3X_{i+1}Y_iY_{i+1},
 \qquad A=X_0^2X_1^2X_2^3Y_0^2Y_1^2Y_2 .
\]
We prove \(\mathrm{HasCertificate}(F,2,A)\) over \(\mathbb C\). Here \(F\ne0\) is homogeneous of degree six, and \(A\) has degree \(12=6(2+1)-6\). With \(N(P)=\sum_i N_i\partial_i P\), the [certificate](../../formal/README.md#a-finite-algebraic-witness) consists of a nonzero homogeneous \(D\) coprime to \(F\), six homogeneous \(N_i\) of degree \(\deg D+7\), and a polynomial \(Q\) satisfying
\[
 A D^2-2D\,N(F)+F\bigl(D\,\operatorname{div}N-N(D)\bigr)=F^3Q .
\]
The proof is nonconstructive.

The fourfold \(V(F)\) is smooth. At a nonzero point choose a coordinate of largest modulus \(M\). In the corresponding derivative the pure sixth power contributes a term of modulus \(6M^5\). The mixed terms contribute at most \(2M^5\) for an \(X_i\) and \(M^5\) for a \(Y_i\), so cancellation is impossible.

Two symmetries explain the choice of family. The sign change in \(X_2,Y_2\) fixes \(F\) and \(A\). For a primitive cube root \(\zeta\), the diagonal action of weights \((2,2,0,1,0,0)\) modulo three fixes \(F\) and acts by \(\zeta\) on \(A\). Its determinant \(\zeta^2\) cancels that character in the projective form \(A\Omega/F^3\), where \(\Omega\) is contraction of the coordinate volume by the Euler vector field. Both symmetries therefore fix the residue. See the [instance motivation](why.md) and [Chapter 3D.5](../../docs/03d-hodge-loci.md#3d5-sextic-fourfolds-with-a-paired-sign-and-an-order-three-symmetry).

Restrict to \(Y_2=\lambda X_2\) and quotient by the sign change. Put \((x_0,x_1,x_2,x_3)=(X_0,X_1,Y_0,Y_1)\) and \(w=X_2^2\). The resulting threefold in \(\mathbb P(1,1,1,1,2)\) has equation
\[
 f_\lambda=\sum_{i=0}^3 x_i^6+(1+\lambda^6)w^3+
 \tfrac12\bigl(x_0^3 x_1 x_2 x_3+\lambda x_1^3 x_3 w+\lambda x_0 x_2 w^2\bigr)=0 .
\]
The numerator becomes \(\lambda B\), where \(B=x_0^2x_1^2x_2^2x_3^2w^2\). We work first with the generic invariant weighted sextic \(T\) over the coefficient field \(K\), normalizing its equation to be monic in \(w\). Write \(\tau\) for the induced order-three action. [`GeometricGenericPencilLift.lean`](GeometricGenericPencilLift.lean) · [`GeometricGenericWeightedSource.lean`](GeometricGenericWeightedSource.lean)

## From the weighted frame to the certificate

### The 66 columns

For a pole of order \(k+1\), the weighted numerator degree is \(6k\), and invariance requires numerator character one. At Fermat, the Jacobian quotient has monomial basis
\[
 x_0^a x_1^b x_2^c x_3^d w^e,\qquad
 0\le a,b,c,d<5,\quad 0\le e<2 .
\]
The weighted degree is \(a+b+c+d+2e\) and the character is \(2a+2b+c\bmod 3\). Counting gives

| Weighted degree | Character 0 | Character 1 | Character 2 |
| --- | ---: | ---: | ---: |
| 0 | 1 | 0 | 0 |
| 6 | 35 | 33 | 35 |
| 12 | 35 | 33 | 35 |
| 18 | 0 | 0 | 1 |

The Jacobian frame determinants specialize to one at Fermat, so they are units over \(K\). Reducing gradient multiples lowers the pole order. Iteration leaves just the 33 degree-six **upper** symbols at double poles and 33 degree-twelve **lower** symbols at triple poles. This gives unique coordinates in the polynomial pole quotient. The central issue is what survives upon passing to rational forms. [`GeometricUniversalJacobianFrames.lean`](GeometricUniversalJacobianFrames.lean) · [`GeometricAllPoleFrame.lean`](GeometricAllPoleFrame.lean)

On \(x_0=1\) let \(f\) denote the affine equation, \(n=\partial_{x_1} f\), and \(\delta=n^{-1}\partial_{x_1}\), so \(\delta f=1\). For a numerator \(P\) put \(\phi=P/n\). The recursion
\[
 R_0(\phi)=0,\qquad R_{k+1}(\phi)=R_k(\delta\phi)-k!\phi/f^{k+1}
\]
gives
\[
 k!\phi/f^{k+1}=\delta R_k(\phi)+\delta^k(\phi)/f .
\]
Wedging with \(df\) and the three free coordinate differentials makes the correction exact. Thus the normalized triple-pole symbol of \(B\) realizes twice the source class, by the factor \(2!\). Write
\[
 \rho\colon K^{33}\oplus K^{33}\longrightarrow
 \Omega^3_{K(T)/K}/d\Omega^2_{K(T)/K}
\]
for rational residue realization and \(\mathcal R=\ker\rho\) for `genericFrameKernel`. The lemma `protected_source_in_genericFrame` puts twice the source class in the image of \(\rho\). [`GeometricNormalPolePrimitive.lean`](GeometricNormalPolePrimitive.lean) · [`GeometricWeightedPoleThree.lean`](GeometricWeightedPoleThree.lean)

### Why one relation suffices

The two-prime argument of `fqlx` proves \(\mathcal R=0\) or \(\mathcal R=K^{66}\). Differentiating with respect to the coefficients preserves rational exactness. On a coefficient open containing Fermat, the regular vectors in \(\mathcal R\) have a finite generator matrix \(P\) satisfying
\[
 \partial_i P=P C_i-B_iP
\]
for the frame connection matrices \(B_i\) and generator matrices \(C_i\). Each ideal of minors of a given size is therefore stable under every coefficient derivative. A nonzero such ideal is the unit ideal, since clearing denominators and differentiating a nonzero polynomial eventually gives a nonzero constant. Thus \(P\) has the same rank at Fermat as at the generic point.

Descend the matrices, the connection identities and the pole relations to a finitely generated ring of constants. Outside finitely many primes the Fermat matrix and both its coordinate projections retain their ranks. By rank-nullity the resulting subspaces \(S\subset U\oplus V\) in the upper and lower blocks also have the same intersection dimensions. Write
\[
 u=\dim\operatorname{pr}_U S,\quad v=\dim\operatorname{pr}_V S,\quad
 u_0=\dim(S\cap U),\quad v_0=\dim(S\cap V).
\]

Choose good primes greater than six in the classes \(1\) and \(5\) modulo six. In characteristic \(p\) the \(p\)-fold connection iterates in the 35 Fermat tangent directions act linearly on the fiber and preserve \(S\). For \(p\equiv1\), they send the upper projection into the lower intersection. For \(p\equiv5\), they send the lower projection into the upper intersection. In either direction the span of the images has at least the dimension of the input, with strict growth for a nonzero proper input. Indeed, in monomial order each matrix acts by a partial order-preserving matching, so it carries input pivots to output pivots wherever defined. Two perfect matchings in the union differ by a single 33-cycle. Their images of any nonempty proper pivot set are distinct and have the same size, so the union is strictly larger. [`GeometricFermatPoleReduction.lean`](GeometricFermatPoleReduction.lean) · [`GeometricFermatStrictGrowth.lean`](GeometricFermatStrictGrowth.lean)

The two reductions now give
\[
 u\le v_0\le v\le u_0\le u.
\]
Equality throughout forces all four numbers to be zero or all four to be 33. The total rank at Fermat is therefore zero or 66, proving the dichotomy `genericFrameKernel_eq_bot_or_top` in [`GeometricWeightedPoleThree.lean`](GeometricWeightedPoleThree.lean).

### Specialization and clearing denominators

Suppose \(\mathcal R\ne0\). Then \(\rho=0\), and dividing by two gives a rational two-form primitive for the generic three-form. To specialize it, clear its denominators and deform the pencil to \(f_\lambda+s h\), with \(h\) an invariant weighted sextic. At \((s,\lambda)=(1,0)\) we can reach any prescribed monic equation by choosing \(h\). This lets us meet the open where the cleared identity specializes. A nonzero polynomial in the three independent base coordinates is a multiple of the spatial denominator in the monic cubic algebra. Choosing the open so that polynomial stays nonzero ensures the denominator survives in the deformed function field. [`GeometricUniversalWeightedClosure.lean`](GeometricUniversalWeightedClosure.lean)

On \(X_0=1\) use \(X_1\) as normal coordinate. The identity \(A=\lambda B\) on the double cover also holds for the first two normal derivatives, since \(\lambda=Y_2/X_2\) is independent of \(X_1\). The three relative divergence terms therefore transfer to a primitive of the deformed fourfold residue. Expand in Laurent series in \(s\) at the original hypersurface. The source is regular there, and its constant term is the required residue density. The tangent derivatives commute with this coefficient extraction, so even a primitive with poles in \(s\) yields a primitive at \(s=0\). This proves `protected_exact_of_genericFrameKernel_ne_bot`. [`GeometricUniversalWeightedClosure.lean`](GeometricUniversalWeightedClosure.lean) · [`ProtectedResidueSpecialization.lean`](ProtectedResidueSpecialization.lean)

Lift the primitive coefficients to rational functions regular at the generic point of the affine hypersurface. The normal derivative is invertible there. The residue equation cancels the remaining normal term in the vector-field construction, giving an affine field \(v\) such that
\[
 \frac{A_{\rm aff}-2v(F_{\rm aff})+F_{\rm aff}\operatorname{div}v}{F_{\rm aff}^3}
\]
is regular there too. Write the five components as \(P_j/H\) with \(H\) coprime to \(F_{\rm aff}\), and homogenize all six polynomials to a common degree \(d\) using \(X_0\). Take \(D=H^{\rm hom}\), set the \(X_0\) numerator to zero, and take \(X_0^7P_j^{\rm hom}\) for the other five numerators. Dehomogenization gives \(D\ne0\), and \(F\) is irreducible and coprime to \(X_0\), so \(\gcd(D,F)=1\). The chain rule transfers regularity to the homogeneous quotient. Clearing \(D^2\) and using coprimality gives divisibility by \(F^3\) in the polynomial ring, hence the stated \(Q\). This is `protected_certificate_of_exact_residueSourceForm` in [`AffineChartResiduePrimitive.lean`](AffineChartResiduePrimitive.lean).

**A forced denominator factor.** Every clearing of this particular field has \(g=F_{X_1}\) as a factor modulo \(F\). Indeed `actualClosureVector_zero` in [`HomogeneousResiduePrimitive.lean`](HomogeneousResiduePrimitive.lean) gives the affine normal component \(A_{\rm aff}/(2g_{\rm aff})\) modulo the equation in the local ring. The degree-seven lift therefore gives
\[
2g\cdot N_{X_1}=A\cdot D\pmod F.
\]
In the domain \(\mathbb C[X,Y]/(F)\) each coordinate is prime. The largest-coordinate estimate above still proves smoothness on every coordinate hyperplane section, hence irreducibility. No coordinate divides
\[
g=6X_1^5+\tfrac12\cdot X_0^3\cdot Y_0\cdot Y_1
 +\tfrac32\cdot X_1^2\cdot X_2\cdot Y_1\cdot Y_2,
\]
since setting any one coordinate to zero leaves a nonzero quintic. Thus the prime factors of the monomial \(A\) must all divide \(N_{X_1}\) with their full multiplicities. Cancelling \(A\) gives \(g\mid D\) in the quotient.

## How the incidence class gives a relation

Let \(\Phi\colon K^{66}\to H^3_{\rm dR}(T/K)\) send the standard basis to the global upper and lower residue classes. This is `globalFrame` in [`Solution.lean`](Solution.lean). The diagonal action fixes all 66 columns. For the lower columns this follows by checking the vertex three-forms, edge two-forms and one-forms on triple overlaps of their [Čech representatives](GeometricTriplePoleCech.lean). On a principal open where the normal derivative is a unit, the cotangent basis consists of three exact differentials. Every three-form is closed, and the coordinate differential agrees with the de Rham differential on generators \(a\,db\wedge dc\). Thus restriction of \(\Phi\) to the function field is precisely \(\rho\), as proved using `cechPatchEquiv_frame` in [`Solution.lean`](Solution.lean). [`GeometricMarkedUpperInvariance.lean`](GeometricMarkedUpperInvariance.lean) · [`GeometricNativeFrameInvariance.lean`](GeometricNativeFrameInvariance.lean)

If \(\Phi\) has a nonzero kernel, its restriction already gives \(\mathcal R\ne0\). Suppose then that \(\Phi\) is injective. The [fixed-space bound](solution.md#the-required-generic-fixed-space-bound) implies that its image is the entire fixed space. We only need a nonzero fixed class that vanishes on some open containing the generic point.

Let \(D\) now denote the test open in the parameter curve, and \(z=[\Gamma]\in H^4_{\rm dR}(D\times_K T)\) the incidence class. Its cup trace against the first upper column \(\eta\) is a [nonzero class](solution.md#nonvanishing-of-the-incidence-cup-trace) \(\theta_D\in H^1_{\rm dR}(D/K)\). Choose a linear functional \(\ell\) with \(\ell(\theta_D)\ne0\). Extract the spatial coefficient of the \((1,3)\) Künneth component and average it,
\[
 y=(\ell\otimes 1)z_{1,3},\qquad
 x=\tfrac13\bigl(y+\tau^*y+(\tau^*)^2y\bigr).
\]
Naturality of the cup product and invariance of \(\eta\) and the top trace give
\[
 \operatorname{tr}(x\smile\eta)=\ell(\theta_D)\ne0 .
\]
In particular \(x\) is fixed and nonzero.

The graph closure misses the function point of \(T\), so there is a principal open \(U\) containing that point with \(z|_{D\times U}=0\). Thus \(y|_U=0\). The three inverse translates of \(U\) contain a common principal open \(W\) around the function point. All three summands of \(x\) vanish there. Writing \(x=\Phi(a)\) gives \(a\ne0\) and \(\rho(a)=0\), as required. This is the argument of `genericFrameKernel_ne_bot_of_product_class`, applied to the same incidence class in `genericFrameKernel_ne_bot`. [`GeometricMovingCurveFrameDetection.lean`](GeometricMovingCurveFrameDetection.lean) · [`GeometricGenericOrbitPoint.lean`](GeometricGenericOrbitPoint.lean) · [`GeometricIncidenceAtlasClass.lean`](GeometricIncidenceAtlasClass.lean)

## The required generic fixed-space bound

On the weighted model \(M\) of \(T\), the four weight-one coordinate opens give the following finite-dimensional bounds on the invariant part of the degree-three diagonal of the Čech–de Rham complex.

| Column cohomology | Fixed dimension at most | Reason |
|---|---:|---|
| \(H^3(M,\mathcal O_M)\) | \(0\) | Injective trace with character \(\zeta\) |
| \(H^2(M,\Omega^1_M)\) | \(33\) | Conormal injection and trace pairing |
| \(H^1(M,\Omega^2_M)\) | \(33\) | Surjective polynomial class map |
| \(H^0(M,\Omega^3_M)\) | \(0\) | Residue volume with character \(\zeta^2\) |

The two outer characters are nontrivial. [`NativeFixedWeightedH3.lean`](NativeFixedWeightedH3.lean)

Both middle columns are controlled by the same 33 degree-six monomials. For \(H^1(M,\Omega^2_M)\), the polynomial class map \(c\) satisfies
\[
 \tau^* c(P)=\zeta^2 c(\tau^*P).
\]
Projecting a preimage of a fixed class to character one still gives a preimage. The map kills gradient products, so the degree-six frame spans the fixed image. [`NativeCanonicalPolynomialAction.lean`](NativeCanonicalPolynomialAction.lean) · [`NativeGenericWeightedFixedH3.lean`](NativeGenericWeightedFixedH3.lean) · [`NativeFixedWeightedH3.lean`](NativeFixedWeightedH3.lean)

For \(H^2(M,\Omega^1_M)\), the conormal boundary injects into \(H^3(M,\mathcal O_M(-6))\). Pairing with degree-six polynomials by multiplication and trace separates classes. A fixed class gives a functional satisfying \(\lambda(\tau^*P)=\zeta\lambda(P)\), so restriction to character one retains all its information. The functional vanishes on gradient products, hence evaluation on the same 33 monomials is injective. [`NativeNegativeFixedBound.lean`](NativeNegativeFixedBound.lean)

Averaging gives invariant representatives of fixed cohomology classes and invariant primitives of invariant boundaries. We may therefore filter the invariant total complex by form degree. Removing exact leading terms successively bounds the dimension by the sum of the four column bounds, without assuming degeneration of the Hodge-to-de Rham spectral sequence. The equivariant isomorphism `genericHodgeIso` transports the bound to \(T\), giving
\[
 \dim_K H^3_{\rm dR}(T/K)^\tau\le 0+33+33+0=66 .
\]
This is `required_fixed_space` in [`NativeGenericFixedH3Dimension.lean`](NativeGenericFixedH3Dimension.lean). [`OrderThreeFixedCohomology.lean`](OrderThreeFixedCohomology.lean) · [`CechFixedH3Dimension.lean`](CechFixedH3Dimension.lean) · [`NativeFixedWeightedH3.lean`](NativeFixedWeightedH3.lean) · [`NativeGenericFixedH3Geometry.lean`](NativeGenericFixedH3Geometry.lean)

## Nonvanishing of the incidence cup trace

The key geometric theorem is `Submission.exists_incidence_cup_trace`. Write \(K\) for the generic field, \(T\) for the generic threefold, \(C\) for the normalized parameter curve and \(D\subset C\) for the test open. Let \(\Gamma\subset D\times_K T\) be the incidence surface, \(\eta\in H^3_{\rm dR}(T/K)\) the first upper column, and \(\operatorname{tr}\colon H^6_{\rm dR}(T/K)\to K\) the canonical trace. The statement is that, for suitable seed-compatible data,
\[
 \theta_D=(\operatorname{pr}_D)_*\bigl([\Gamma]\smile\operatorname{pr}_T^*\eta\bigr)\ \in\ H^1_{\rm dR}(D/K)
\]
is nonzero, where \((\operatorname{pr}_D)_*\) applies \(\operatorname{tr}\) to the \((1,6)\) Künneth component. Every object in this formula is constructed in Lean. The class \([\Gamma]\) is `incidenceClass`, the ordinary image of a supported class glued from the normalized local classes of an atlas of differential charts. It vanishes over a neighborhood of the function point of \(T\). The trace is `originalTrace`. On the common intersection of the four weight-one charts it is the coefficient of \(w^2/(x_0x_1x_2x_3)\) of a three-form in the oriented residue volume, and it is invariant under the order-three action. The class \(\eta\) is `upperClass 0`. The pushforward and the cup product are `kunnethPushforward` and `H_dR_cup` of the shared Čech–de Rham library. [`Solution.lean`](Solution.lean) · [`GeometricIncidenceAtlasClass.lean`](GeometricIncidenceAtlasClass.lean) · [`SharedNativeTraceLinear.lean`](SharedNativeTraceLinear.lean) · [`NativeSharedTraceAction.lean`](NativeSharedTraceAction.lean) · [`GeometricNativeUpperFrame.lean`](GeometricNativeUpperFrame.lean) · [`KunnethPushforward.lean`](../../formal/lean/HodgeComputer/Constructions/CechDeRham/KunnethPushforward.lean)

The normalized incidence class has an explicit filtered representative. Its cup gives a compatible family of one-forms on the test open. A second calculation integrates the first upper column along a finite pencil. Each component differential is nonzero and extends across every omitted point. To compare the two calculations it suffices to evaluate the ambient cup with the hyperplane class times one time differential. The [hyperplane calculation](solution.md#the-hyperplane-calculation) evaluates this cup in the normalization of the canonical trace. The [vertical derivative](solution.md#the-vertical-derivative-on-every-component) and the [atlas comparison](solution.md#pullback-of-the-incidence-atlas) justify computing it on the split fiber.

### The family through the marked member

The surface on the marked member is the complete intersection \(G=H=0\), where
\[
 \begin{aligned}
 G&=x_0^6-57^3 x_1^3 x_3^3+x_2^6+w^3,\\
 H&=x_3^3+x_2^3+(x_1+x_0)x_2x_3+x_0x_1^2+x_0^3-\mathrm i(x_1^3+x_3^3).
 \end{aligned}
\]
The marked sextic is \(G+H\overline H\), with conjugation on coefficients. On the surface the incidence matrix has rank one. Choose a vector \(t\in\mathbb C^3\) with coordinates algebraically independent over \(\mathbb Q\). The equations \(M t=0\) cut out the moving divisor. On the open where an entry of \(M\) is a unit it suffices to use its row. [Seed equations](GeometricSurfaceCoordinates.lean) · [Incidence matrix](SegreIncidencePresentation.lean) · [Row sections](GeometricSeedConeSection.lean)

The incidence equations allow the sextic coefficients and a time coordinate to vary independently. Inverting the Jacobian of the remaining equations gives an [étale parameter space](GeometricIncidenceEtaleParameter.lean) through the marked point. The [monic slice](GeometricLiteralIncidenceNormalizedSlice.lean) fixes the coefficient of \(w^3\) at one. After passage to the generic coefficients, take a normalized proper parameter curve \(C\) and an open \(D\) over which the curves form a smooth family. The [relative correspondence](GeometricMonicIncidenceCorrespondence.lean) identifies the family over \(D\) with the closed incidence surface \(\Gamma\). The choice in [the marked context](IncidencePencilLine.lean) keeps track of both the marked tangent and the generic curve through the same local time ring.

### The normalized supported representative

We can now work with the original class on its own atlas. On chart \(i\) write \(f_i,g_i\) for the chosen equations. On an overlap each pair is an ideal-linear combination of the other. A [change of equations](IncidenceAtlasTransition.lean) gives a mixed logarithmic two-form for each choice of an invertible equation on either side. The determinant of the change matrix need not be a unit everywhere. The derivative of the mixed edge and its alternating sum on a triple intersection are independent of the invertible equations chosen. A [two-parameter extension argument](IncidenceAtlasExtension.lean) extends these forms uniquely across the support. They give a closed total cochain in bidegrees \((3,1)\) and \((2,2)\).

On the complement, the mixed edge is a primitive. Restricting the resulting supported pair to the two principal opens on each chart recovers the ordered symbol \(d\log f_i\wedge d\log g_i\). The [restriction formula for pairs of covers](../../formal/lean/HodgeComputer/Constructions/CechDeRham/SupportPairGlobal.lean) identifies this calculation with canonical restriction. [Detection by the charts](IncidenceAtlasCocycle.lean) and purity then identify the ordinary image with the given incidence class.

On a common refinement, only the cup of the two-form row with the first upper two-form edge contributes in total degree seven. All higher form degrees vanish on the smooth fourfold. The [descent formula](IncidenceAtlasCup.lean) gives a three-cocycle \(w\) on the four spatial charts. Its ordered coefficient trace represents \(\theta_D|_X\) modulo exact forms.

There are two distinct kinds of ambiguity here. A total boundary can change the one-form by an exact differential. A Čech boundary of four-forms has zero trace as a differential. Indeed, the four omitted faces contribute no ordered Laurent coefficient. Consequently the traces agree on overlaps before taking any quotient. For every affine time chart \(X\) the [global descent](IncidenceCupGlobal.lean) gives
\[
 \theta_D|_X=[\operatorname{tr}_{0123}(w|_{X\times T})]
 \quad\text{in }\Omega^1(X/K)/d\mathcal O(X).
\]
The [corner trace](GenericTraceCorner.lean) takes the ordered spatial intersection, splits off the time differential and applies the spatial coefficient trace. Its agreement with the Künneth pushforward is what allows us to compute the original class on the monic charts.

There is a useful [restriction comparison](IncidenceCupRestriction.lean). Suppose two ambient two-form cocycles have the same coherent class on the closed incidence surface. Lift a Čech primitive for their difference on the surface to the ambient charts. After subtracting its boundary, each resulting edge \(\alpha_{ij}\) restricts to zero. The conormal exact sequence gives
\[
 df_i\wedge dg_i\wedge\alpha_{ij}=f_iP_{ij}+g_iQ_{ij}.
\]
Thus the difference of the two corrections \(-Q_{ij}/f_i\) and \(P_{ij}/g_i\) on the principal opens is the logarithmic symbol wedged with \(\alpha_{ij}\). These corrections make the mixed-edge primitive independent of the choice of invertible equations. Extending it gives a Čech boundary for the difference of the two cups. [Refinement](IncidenceAtlasRefinement.lean) preserves this conclusion. This calculation shows that the top cup factors through restriction. The hyperplane calculation fixes the normalization of the resulting trace on a curve class.

### Regularity at the omitted points

For the finite projection calculation, take the closure of the test surface over the normalized curve supplied by [the marked geometry](ActualNormalizedGraphGeometry.lean). Its [generic fiber](IncidenceLocalCurve.lean) is nonempty of dimension at least one. Choose [one pencil](IncidenceFinitePencil.lean) that gives a finite morphism to the line on the generic fiber and over every \(\operatorname{Spec}\mathcal O_{C,x}\) with \(x\notin D\). Both coordinates of these morphisms agree after passage to \(K(C)\).

Pull the first upper two-form edge back to the incidence curve. For each component field finite over \(K(C)(z)\), write the differential trace as \(dz\wedge\sum_j z^j\omega_j\) with the time differentials on the right, and take \(\omega_{-1}\). With this [orientation](IncidenceLaurentSpecialization.lean), the residue of \(d\log z\wedge e\) is \(e\). At an omitted point \(x\), split the Čech cocycle on the two affine charts of the pencil over \(\mathcal O_{C,x}\). The [overlap representative](IncidenceCurveIntegration.lean) comes from an algebra integral over \(\mathcal O_{C,x}[z,z^{-1}]\). [Integrality of differential trace](../../formal/lean/HodgeComputer/Constructions/CechDeRham/IntegralTrace.lean) and [independence of the time basis](../../formal/lean/HodgeComputer/Constructions/CechDeRham/LaurentResidueBasis.lean) show that its generic residue belongs to the image of the differentials of the stalk.

This proves regularity at every omitted point for each component differential. A sum of contributions from different components could vanish. Instead we compare the ambient trace with the trace from one component and compute the factor of proportionality. The integral and Laurent trace constructions in [`IntegralTrace.lean`](../../formal/lean/HodgeComputer/Constructions/CechDeRham/IntegralTrace.lean) and [`LaurentTrace.lean`](../../formal/lean/HodgeComputer/Constructions/CechDeRham/LaurentTrace.lean) adapt `benediamond`’s DVR differential-trace method.

### Nonvanishing at the marked point

For the first upper label the numerator is \(x_2x_3^3w\). Its [common chart formulas](IncidenceNativeIntegration.lean) specialize to the native double-pole column on the generic threefold and to the projective test on the marked member. The sign at the marked member comes from adjunction.

Let \(g=0\) be the moving curve in the first-order surface over \(\mathbb C[\epsilon]/(\epsilon^2)\), and \(z\) a local curve coordinate. Modulo \(g\) and \(\epsilon\), write the test edge as
\[
 \alpha=a\,d\epsilon\wedge dz+b\,dg\wedge dz+c\,d\epsilon\wedge dg.
\]
Restricting to the moving curve and contracting in the time direction gives \(a\,dz\). Wedging first with \(dg\) and then contracting gives \(-a\,dg\wedge dz\). Dividing by the local equation gives opposite classes in the simple-pole quotient. Changing the equation by a unit leaves the residue unchanged. On a common refinement the changes of local lifts contribute a Čech boundary, giving the [signed class identity](GeometricLiteralThreefoldCurvePairing.lean).

The residue boundary of the signed graph class is thus the negative of the moving Chern class paired with the cubic from the time derivative. Its hyperplane twist lifts through the deformation and contributes zero. The three translated divisors give [three times the original nonzero cubic pairing](GeometricLiteralMovingChernTrace.lean). The [marked trace](MarkedCoefficient.lean) is the negative of this nonzero trace.

The [marked coherent column](IncidenceMarkedFiber.lean) survives reduction along the dual point. For the moving residue quotient, the degree-seven orbit sequence gives vanishing of the first cohomology of the pole sheaf. The residue connecting map is therefore injective. The nonzero contracted class and complex linearity identify the [first cohomology of the quotient](IncidenceMarkedInjectivity.lean) with \(\mathbb C\).

The [conormal sequence and residue isomorphism](IncidenceMarkedCohomologyLine.lean) identify the pushed-forward one-forms of the marked curve with the sheaf computed by the moving pole quotient. The induced complex-linear map on first Čech cohomology is injective. Thus the marked curve group needs at most one generator.

Let \(B\) be the local time ring at the marked point and \(M\) the first coherent cohomology of the coefficient-relative two-forms. A [finite pencil over the local base](IncidenceTimePencil.lean) gives two affine opens. On their overlap, sufficiently large positive and negative powers of the pencil coordinate extend to opposite opens. This proves [finiteness of \(M\) over \(B\)](IncidenceTimeFinite.lean). Wedging with a generator of the time differentials gives a [surjection from the marked curve group onto \(M/\mathfrak m_B M\)](IncidenceTimeReduction.lean). The marked tangent detects the first upper column in this reduction. Nakayama's lemma then makes it a generator of \(M\).

The generic point and the marked tangent use the same local time ring, with fraction field \(L=K(C)\). Clearing denominators and applying the [native column comparison](IncidenceNativeIntegration.lean) shows that the spatial edge \(x\) spans the first coherent group on the generic incidence curve. Choose a [regular time coordinate](IncidenceGenericTest.lean) \(s\) on \(D\) such that \(e=ds\) is a basis of \(\Omega^1_{L/K}\). On one field component of degree \(n\) over \(L(z)\), write \(\xi\) for the trace of \(x\). Write the logarithmic class \(d\log z\wedge e\) as \(r x\) with \(r\in L\). The [Laurent calculation](IncidenceLaurentSpecialization.lean) gives
\[
 r\,\xi=n e.
\]
The right side is nonzero in characteristic zero, so both \(r\) and \(\xi\) are nonzero. This is the [component calculation](IncidencePencilLine.lean) on the same pencil used for regularity.

### Comparing the two traces

The [global cup representative](IncidenceCupGlobal.lean) gives a compatible row of one-forms on \(D\) whose class on every chart is the given Künneth pushforward modulo exact forms. Let \(\lambda\) be the generic value of this row. On the image of restriction to the incidence surface, the [cup followed by the coefficient trace](IncidenceCupFunctional.lean) is linear in regular functions of time. Localizing the coherent row preserves proportionality.

The [linear ratios](IncidenceCupHyperplaneLinearPencil.lean) identify the logarithmic pencil class with the restriction of the hyperplane edge wedged with the time differential. Putting time first writes this as \(-e\wedge d\log z\). The [comparison on the actual product](IncidenceCupFunctionalPencil.lean) then identifies \(r\,\lambda\) with the generic ambient trace of that hyperplane cup. Write this value as \(a e\), with \(a\in L\). The equalities \(r\,\lambda=a e\) and \(r\,\xi=n e\) hold in the module of differentials. Cancelling \(r\) there gives the [comparison on all charts](IncidenceCupDegree.lean)
\[
  \theta_D|_{L}=\big[(a/n)\,\xi\big]\qquad\text{in }\Omega^1_{L/K}/dL .
\]
The factor is applied before passing to the quotient, since multiplication by a rational function need not preserve exact forms. It remains to show that \(a\) is a nonzero constant. The theorem [`exists_degree_test`](IncidenceCupDegree.lean) reduces this to a single hyperplane evaluation.

### The hyperplane calculation

The [supported hyperplane class](IncidenceCupHyperplaneSymbol.lean) has an explicit primitive on the complement of the hyperplane cut. Locally its ordered residue is the time form wedged with the three logarithmic differentials of the two incidence equations and the hyperplane equation. A [change of generators](IncidenceCupHyperplaneComparison.lean) with the same ideal changes the symbol by a Čech boundary. This applies on [smaller neighborhoods](IncidenceCupHyperplanePoint.lean) and allows weights congruent modulo the ideal.

On a monic cubic chart, translate the three spatial coordinates to a simple point. Let \(P\) be the monic cubic on the resulting fiber and \(b\) the selected simple root. The [selector for this sheet](IncidencePointTrace.lean) is the divided difference \(P(w)/(w-b)\) scaled by \(1/P'(b)\). The spatial volume contributes \(P'(w)\). Since \(P'(w)-P'(b)\) is divisible by \(w-b\), the product reduces modulo \(P(w)\) to the monic quadratic \(P(w)/(w-b)\), whose trace coefficient is one. Moving the three denominators back to the coordinate opens [preserves this trace](IncidencePointTraceNormalized.lean). The [local residue comparison](IncidencePointSupportTransport.lean) allows distinct ambient covers for the point classes. On a common refinement the [trace of a sum of selected points](IncidenceCupHyperplaneSelected.lean) is the number of terms.

To choose a cut over a field extension, let \(A=L[z,z^{-1}]\) and let \(B\) be a reduced finite algebra over \(A\) with injective structure map. Choose an open of \(\operatorname{Spec} B\) containing the whole generic fiber. The [splitting argument](IncidencePencilCut.lean) selects \(u\in K^\times\) such that the fiber at \(u\) is nonempty, lies in this open and splits into simple points over an algebraic closure \(E\) of \(L\). The [ideal of the cut](IncidencePencilCut.lean) in \(E\otimes_L B\) is generated by \(1\otimes z-u\otimes 1\). At every selected point, the preimage of this ideal under a chart map generates the maximal ideal modulo its square.

For the comparison over \(E\), the ordered trace [detects equality in coherent cohomology](IncidenceTimePoint.lean). There is a [logarithmic generator](IncidenceTimePoint.lean) over \(K\) with ordered value
\[
 \bigwedge_{j=1}^3 d\log (x_j/x_0).
\]
Its ordered trace is three, the leading coefficient of the derivative of the monic cubic. The trace remains three after changing coefficients. Thus if the split spatial class has the local residues of \(m\) simple points, three times its class equals \(m\) times the logarithmic generator. Suppose \(ds\) spans \(\Omega^1_{E/K}\). Wedging with \(ds\) [kills the kernel of passage to relative three-forms](IncidenceCupTimeWedgeKernel.lean). A primitive for the spatial comparison then [lifts to a primitive for the absolute four-forms](IncidenceTimePoint.lean) on the extended threefold.

The [time lift of a point class](IncidenceTimePoint.lean) has residue equal to the negative of the local weighted symbol prefixed by \(ds\). The [absolute comparison](IncidenceSplitTimeWedge.lean) uses these residues directly. If the negative residues of an absolute cocycle \(z\) agree with the sum of the lifted point residues, then
\[
  3(-[z])=m[ds\wedge w],
\]
where \(w\) is the pullback of the ground-field logarithmic generator. This only needs the local equalities on a common refinement.

The [local hyperplane comparison](IncidenceCutLocal.lean) works on the intersections of the two punctured covers. Changing the labels gives an explicit Čech boundary. The [separating refinement](IncidenceCutCover.lean) then adds the local comparisons over a finite set of points. On the monic chart, [every function in the point ideal annihilates the selector](IncidenceReducedCut.lean) modulo the three horizontal parameters. Thus a sheet contributes zero near every other point, even one with the same horizontal coordinates. At the selected point, equality of the cut ideal and the maximal ideal modulo its square suffices. The [exceptional fibers of the projection](IncidenceReducedCut.lean) are finite closed sets because \(1,y,y^2\) span the algebra of each fiber.

The [transverse cut theorem](IncidenceReducedCut.lean) applies these calculations on the extended threefold. Suppose the cut is supported at the listed points, their vertical derivatives are nonzero and the three equations span the cotangent space at each point. Then the absolute class identity above holds on the original cover. The choice of separating neighborhoods disappears by injectivity of refinement.

The [ideal calculation](IncidenceReducedCut.lean) recovers the support and the cotangent space condition from the kernel of simultaneous evaluation. In particular, the [closed fiber theorem](IncidenceFiberComparison.lean) applies when a hyperplane cuts out the fiber on the incidence scheme, its image lies in the unramified part of the monic chart and its algebra of sections is a product of \(m>0\) copies of \(E\). It constructs the points from the factors and proves the class identity with this \(m\). In the same file, `sections_of_split` proves the splitting and locates every prime over the chosen open of the pencil, given a presentation of the section algebra as the quotient of \(E\otimes_L B\) by the cut equation.

The [extended monic model](IncidenceFiberTrace.lean) is the product of the generic ambient threefold with the spectrum of the splitting field. The four weight-one charts prove the Cartesian square. Transport along its isomorphism to the pullback gives the tensor product description of sections on affine rectangles.

The [comparison of time wedges](IncidenceFiberTrace.lean) uses a single cochain on the generic ambient threefold. Transport back to the monic model recovers the chosen logarithmic generator, so its corner trace is three. After extension the time point has a single affine chart. Pairing it with each spatial coordinate chart gives a refinement on which the product time wedge agrees with the prefixed spatial cochain. Thus the class in the degree calculation is the same class that occurs on the right side of the trace calculation.

For the [pullback of the cup](IncidenceFiberTrace.lean), each linear transition pulls back to the corresponding transition on a subordinate cover. If the two incidence rows differ by \(\delta b\) and the pulled edge is \(y\), their cups differ by \(\delta(b\smile y)\) since \(\delta y=0\). This lets the comparison use agreement of the incidence classes in coherent cohomology.

The [trace calculation](IncidenceSplitTrace.lean) allows independent refinements on the two products. [Separable descent](IncidenceSplitTrace.lean) and the [generic pullback of the marked family](IncidenceSplitTrace.lean) reduce the desired coefficient to the displayed identity for the pullback of the hyperplane cup. For the test hyperplane the time form is the negative pullback of the original form \(u\). The two signs cancel, giving the predicted value \(m u\).

The [combined fiber calculation](IncidenceFiberTrace.lean) gives the degree identity directly for the pullback of the original cup. It requires agreement of the incidence rows modulo a boundary, a split closed fiber in the good chart and the cochain comparison on the coordinate cover. For the map from the monic product, the spatial projection is coefficient extension. The time projection sends the signed test form to the negative of its extended generic value on every nonempty time chart. When the time basis is \(ds\), the coordinate \(-s\) realizes this sign and its differential still spans after the separable extension.

The [marked pencil cut](IncidenceMarkedCut.lean) uses the actual ring \(B=\Gamma(X_L,U_0\cap U_\infty)\) of the generic incidence curve. Its time-field scalars agree with the constants in the Laurent algebra. Smoothness gives reducedness and positive dimension makes the finite Laurent algebra faithful. A prime over zero is minimal, so its image is a generic point of the curve. Thus any open containing the generic points can be used in the splitting argument.

For a pencil of two forms \(a_0,a_1\), choose the resulting \(v\in K^\times\). The hyperplane \(a_1-v a_0=0\) misses both ends of the pencil. On the overlap its equation in the \(a_0\) frame is \(z-v\). The theorem `marked_hyperplane_cut` proves that the quotient of \(E\otimes_L B\) by the extended equation is a nonempty finite product of copies of \(E\), and all its primes map into the prescribed open.

The [base change of the marked curve](IncidenceMarkedBaseChange.lean) identifies the extended generic curve with the pullback of the test embedding by a Cartesian square. Its sections over the Laurent overlap are \(E\otimes_L B\), compatibly with the \(E\)-action and restriction from \(B\). The split quotient gives a closed immersion into the extended curve. On the overlap, changing the linear denominator preserves the principal ideal. Off the cut, its equation is a unit. Comparing stalks gives the same kernel on every compatible affine cover. The theorem `marked_closed_fiber` realizes the quotient as the sections of this closed hyperplane fiber. The lemma `goodFiber_iff` identifies the good-fiber condition with membership in the last gradient open of chart zero before scalar extension.

The [marked degree calculation](IncidenceMarkedDegree.lean) uses the same pencil, basis \(ds\), linear frames and incidence row as the original test. The hyperplane chosen by `marked_closed_fiber` gives a split fiber with \(m>0\) factors. Theorem `genericVertical` puts every generic point of the incidence curve in the inverse image of the vertical gradient open, so the fiber can be chosen in the good chart. Theorem `atlasPullback` identifies the pulled two-form row with the incidence row of an atlas on the extended threefold modulo a Čech boundary. Consequently `marked_fiber_value` gives the original hyperplane evaluation \(m\,ds\). Thus \(a=m\) is a nonzero constant in \(K\). The theorem `marked_cup_of_pullback` then gives \(\theta_D\ne0\) and identifies the class on every test chart with a nonzero constant multiple of the finite-pencil differential modulo exact forms.

### The vertical derivative on every component

Work first on the marked seed curve. On \(x_3=0\) its surface equations give
\[
 x_0^6+x_2^6+w^3=0,\qquad
 x_2^3+x_0x_1^2+x_0^3-\mathrm{i}x_1^3=0.
\]
Here \(w\) is the weight-two coordinate before the shift by \(x_2^2\). Suppose \(x_0w=0\). Then \(x_2\ne0\), since otherwise the equations force all four weight-one coordinates to vanish. Put \(u=x_0/x_2\) and \(v=x_1/x_2\). Either \(u=0\) or \(u^6=-1\), and \(v\) satisfies \(1+uv^2+u^3-\mathrm{i}v^3=0\). Thus \(u,v\) and \(w/x_2^2\) are algebraic over \(\mathbb Q\). Normalizing any nonzero weight-one coordinate to one shows that all shifted chart coordinates are algebraic as well.

In the residue field of the point, choose a matrix row with a nonzero entry. The seed matrix has rational coefficients in the shifted coordinates, so that row would give a nontrivial linear relation among \(t_0,t_1,t_2\) over the relative algebraic closure of \(\mathbb Q\). Algebraic independence of the section parameters rules this out. Consequently \(x_0\ne0\) and \(F_w=3w^2\ne0\) wherever \(x_3=0\) on the seed. This argument works at arbitrary primes. See [`IncidenceVerticalGeneric.lean`](IncidenceVerticalGeneric.lean).

Let \(U\) be the inverse image of the vertical gradient open in chart zero and \(V\) the inverse image of \(x_3\ne0\). The chart transition uses the ratio \(x_j/x_i\) in the degree-zero localization, so these are the same opens before and after specialization. The complement of \(U\cup V\) is closed in the proper family over the local time ring. Its image is closed and misses the closed point, hence is empty. Pull this cover to the generic curve using the map from the marked stalk to the time function field. See [`IncidenceVerticalGeneric.lean`](IncidenceVerticalGeneric.lean).

The spatial map is affine, so \(V\) is affine. If a generic point missed \(U\), its reduced component would be closed in \(V\), hence affine, and proper over the time field. It would therefore be finite and discrete. Noetherianity supplies a nonempty open contained in this component. Such an open would have dimension zero, whereas smoothness of relative dimension one forces dimension at least one. This contradiction proves `GenericVertical` without a connectedness hypothesis. See [`IncidenceVerticalGeneric.lean`](IncidenceVerticalGeneric.lean).

### Pullback of the incidence atlas

Fix an affine neighborhood of the generic time point. Passing to its function field and then to a separable algebraic splitting field is formally étale. On the pulled-back affine cover this preserves the bases of differentials adapted to the two equations of the incidence surface. The affine pushout identifies the kernel of the new immersion with the extension of the old ideal. We thus obtain differential charts for the actual closed pullback, subordinate to the given refinement. See [`IncidenceAtlasGeneric.lean`](IncidenceAtlasGeneric.lean) and [`IncidenceAtlasGeneric.lean`](IncidenceAtlasGeneric.lean).

On a punctured chart choose one invertible equation from the new pair and one from the pulled-back pair. Their ideals agree. Write \(C_i\) for the mixed edge comparing these two presentations on chart \(i\), \(E_{ij}\) for the old edge and \(E'_{ij}\) for the new one. For the pullback map \(f\) form
\[
 D_{ij}=f^*E_{ij}-E'_{ij}+C_i-C_j .
\]
Changing either invertible equation changes the ordinary and mixed edges by cancelling logarithmic terms. The resulting two-forms therefore glue on the punctured overlap and extend uniquely over the incidence locus. On triple overlaps the \(C_i\) cancel in the Čech differential. Uniqueness of extension gives \(\delta D=f^*\omega-\omega'\) on the entire cover, where \(\omega,\omega'\) are the two incidence rows. This identity also holds after the intervening refinement. It supplies the cochain required by `AtlasPullback`. See [`IncidenceAtlasGeneric.lean`](IncidenceAtlasGeneric.lean).

### From a regular one-form to the statement

We now have \(\lambda=(m/n)\,\xi\) as differentials, with \(m,n>0\). This is nonzero, regular on \(D\) by [Čech descent](IncidenceCupGlobal.lean) and regular at the omitted points by the pencil calculation. If a rational function had this derivative, it could have no poles. In characteristic zero a pole of order \(k>0\) gives a pole of order \(k+1\) in the derivative. Every global function on the integral proper curve is algebraic over \(K\), hence has zero differential. This proves that the class stays nonzero on every nonempty test chart. [Restriction of regular forms](CurveRegularFormRestriction.lean) · [Generic nonexactness](IncidenceCupGlobal.lean)

Applying the vertical and atlas comparisons to the same marked data over the algebraic closure of the time field proves `exists_incidence_cup_trace`. The supported product class then gives a nonzero kernel vector in the native frame. The arithmetic dichotomy, specialization and clearing of denominators finish `Submission.certificate`. See [`Solution.lean`](Solution.lean).

## Verification

The entry point is [`Solution.lean`](Solution.lean). Its theorem `Submission.certificate` has the type generated from the unchanged [`instance.rec`](instance.rec). The two axiom reports at the end of the file check the geometric nonvanishing theorem and the certificate separately. Both report only `propext`, `Classical.choice` and `Quot.sound`. The local Lean 4.36 checks use pinned dependencies. Older progress notes in individual modules record intermediate stages of the development. Independent replay of the full import graph remains outstanding.

## Attribution

The geometric argument comes from `benediamond` and collaborators. It draws on Claire Voisin’s moving-cycle strategy, Griffiths’ residue and Abel–Jacobi formulas, Dolgachev’s weighted residues, Aoki–Shioda-type cycles studied by Braun, Fortin, Lopez Garcia and Villaflor Loyola, and Grothendieck’s affine de Rham comparison. [Chapter 3D](../../docs/03d-hodge-loci.md) · [Instance discussion](https://github.com/hodge-computer/sextics/discussions/61)

The chart formalization draws on prior work by `hodgepodgeconjecture`, `DiamondJM`, `fqlx`, and the Hodge Computer collaborators. The finite-cover Čech–de Rham library was contributed by `benediamond` with the four-plus-two residual solve. The formalization was prepared for `fqlx` with OpenAI ChatGPT, OpenAI Codex and Anthropic Claude assistance. [Earlier chart construction](../two-ternary-dense-two-odd-hessian-d48/solution.md) · [Four-plus-two residual solve](../four-plus-two-residual/solution.md)

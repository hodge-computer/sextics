# A supported-correspondence approach to cycle-q2

Chapter 3D.5 proves certificate existence for this target on paper. The Lean proof still has one admission in `Submission.genericFrameKernel_ne_bot`. [Target and symmetry calculation](why.md) · [Chapter 3D.5](../../docs/03d-hodge-loci.md#3d5-sextic-fourfolds-with-a-paired-sign-and-an-order-three-symmetry) · [Entry point](Solution.lean)

## Certificate existence for the protected equation

**Theorem.** For the polynomials \(F,A\) in the instance record, \(\mathrm{HasCertificate}(F,2,A)\) holds over \(\mathbb C\). This is an existence proof using the paired-sign and order-three support theorem of Chapter 3D and the prescribed-support theorem of Chapter 1. [Exact instance](instance.rec) · [Formal contract](../../formal/README.md)

**Proof.** Use indices modulo three and the coordinate order \((X_0,X_1,X_2,Y_0,Y_1,Y_2)\). The input is
\[
 F=\sum_{i=0}^2(X_i^6+Y_i^6)+\tfrac12\sum_{i=0}^2 X_i^3X_{i+1}Y_iY_{i+1},
 \qquad A=X_0^2X_1^2X_2^3Y_0^2Y_1^2Y_2 .
\]
In particular \(\deg A=12=6(2+1)-6\), and \(A\) is odd under \(Y\mapsto-Y\).

First, \(X=V(F)\subset\mathbb P^5\) is smooth. If the gradient vanished at a nonzero point, let \(M\) be the largest absolute value of its coordinates. In the derivative with respect to a maximizing coordinate, the pure sixth power contributes a term of modulus \(6M^5\). For \(X_i\) the two mixed contributions have total modulus at most \((3+1)M^5/2\), and for \(Y_i\) at most \((1+1)M^5/2\). Cancellation is impossible in either case.

Let \(\beta\) change the signs of \(X_2,Y_2\). Let \(\gamma\) have weights \((2,2,0,1,0,0)\) modulo three for a primitive cube root \(\omega\). The three mixed terms of \(F\) have respective \(\gamma\)-weights \(9,6,3\) before reduction, and their degrees in the sign pair are \(0,2,4\). Thus both transformations fix \(F\). The numerator has sign-pair degree \(4\) and \(\gamma\)-weight \(10\). The projective volume form \(\Omega=\iota_{\mathrm{Euler}}(dX_0\wedge\cdots\wedge dY_2)\) transforms by the determinant, which is \(1\) for \(\beta\) and \(\omega^5=\omega^2\) for \(\gamma\). Hence both fix \(A\Omega/F^3\) and its residue class \(\alpha\).

In the coordinate order \((X_0,X_1,Y_0,Y_1;X_2,Y_2)\), these are precisely the two actions of the theorem of §3D.5. That theorem puts the rational invariant fourth cohomology of \(X\) in coniveau one. Group averaging commutes with scalar extension to \(\mathbb C\), so it applies to \(\alpha\). Consequently \(\alpha\) vanishes on \(X\setminus Z\) for a divisor \(Z\), taking a finite union of supports if necessary. In §3D.4 the marked trace calculation has rank 7, rising to 8 upon adjoining the derivative row. This gives a moving curve with nonzero Abel–Jacobi derivative. The Higgs calculation leaves only scalar self-adjoint projectors, so the resulting nonzero subvariation fills the invariant sector. The chapter constructs an algebraic projector supported on a divisor in both factors and specializes it throughout the smooth family. The geometric input of §3D.5 is this supported projector on the invariant third cohomology of the weighted threefolds obtained from \(Y_2=\lambda X_2,\ w=X_2^2\). The relative support lemma carries that projector through the pencil. [Weighted threefold theorem and its finite calculation](../../docs/03d-hodge-loci.md#3d4-order-three-weighted-sextics) · [Fourfold theorem and this cyclic example](../../docs/03d-hodge-loci.md#3d5-sextic-fourfolds-with-a-paired-sign-and-an-order-three-symmetry) · [Relative support lemma](../../docs/03-geometric-support.md#relative-support-for-an-invariant-sector)

Choose a homogeneous polynomial \(H_0\) vanishing on \(Z\) whose restriction to \(X\) is nonzero. Such a polynomial exists because \(Z\) is a proper closed subset of the irreducible projective hypersurface \(X\). Enlarge the support by a hyperplane if necessary so \(H_0\) is nonconstant. The polynomial \(H=H_0(X,Y)H_0(X,-Y)\) is even in \(Y\) and coprime to \(F\), since \(F\) is irreducible and \(Y\mapsto-Y\) preserves \(X\). The residue vanishes on \(X\setminus V(H)\). Apply the prescribed-support theorem with \(q=2\). It gives a homogeneous denominator \(D\) (one may take \(D=H^2\)) and six numerators \(N_i\) of degree \(\deg D+7\). For \(N(P)=\sum_i N_i\partial_iP\), the quotient rule gives a polynomial \(Q\) with
\[
 A D^2-2D\,N(F)+F\bigl(D\,\operatorname{div}N-N(D)\bigr)=F^3Q .
\]
Indeed the theorem gives divisibility in the localization at polynomials coprime to \(F\), which implies polynomial divisibility of this cleared numerator because every inverted element is coprime to \(F^3\). Together with \(D\ne0\) and \(\gcd(D,F)=1\), these are exactly the protected witness conditions. \(\square\) [Prescribed-support theorem](../../docs/01-certificates.md#prescribed-support-and-pole-multiplicity) · [Cleared identity](../../formal/README.md#a-finite-algebraic-witness)

## Testing the accepted cyclic and holdout certificates

Write \((x,a,c,y,b,d)=(X_0,X_1,X_2,Y_0,Y_1,Y_2)\). The accepted pole-one cyclic source is \((xy)^3\). Let \(B_1=(ab)^3\), \(B_2=(cd)^3\) be its rotations and \(P=xa^2yb^2\). The polynomial vector field with components \(N_c=Pc/3\), \(N_d=-4a^2c^3b^2\), and all other components zero satisfies
\[
 A-R=2dF(N)-F\operatorname{div}(N),\qquad
 R=B_1(4a^2c^4-xa^2cyd/3)+48B_2a^2b^2d^2+FP/3 .
\]
Lean 4.36 checks the exact witness for \(A-R\) with denominator one and quotient zero. Certificate addition then reduces the requested certificate to one for \(R\). The accepted theorem applies to the degree-six source at pole parameter one. The new terms in \(R\) require a certificate at pole parameter two. [Polynomial current and certificate addition](CyclicSourceTransfer.lean) · [Accepted cyclic proof](../cycle-three/solution.md)

An exact coefficient test explains why a lower-pole correction appears. Write \(B_0=(xy)^3\). No choice of sextic multipliers \(H_i\) and polynomial field \(V\) of degree seven gives \(A=\sum_i B_iH_i+2dF(V)-F\operatorname{div}(V)\). Define \(L\) on monomials by the following exponent strings in the displayed coordinate order and their integer values. Every unlisted value is zero.

```text
(010218, -72) (010272, -72) (014250, -24) (016212, -72) (041223, 864)
(045201, 288) (070212, -216) (111351, 90) (120126, 24) (120180, 108)
(120720, 60) (142302, -1080) (180120, 108) (203061, 5) (209001, -5)
(221205, 3) (223221, 144) (234012, -60) (252210, -36) (263001, 15)
(410070, -5) (416010, 5) (441021, 60) (470010, -15) (513111, -30)
(542100, -15) (720120, 60)
```

The entry for \(223221\) gives \(L(A)=144\). None of the listed monomials is divisible by any \(B_i\). For each component \(i\) of the field and each monomial exponent \(n\), the coefficient of \(V_{i,n}\) after applying \(L\) is \(\sum_f F_f(2f_i-n_i)L_{n+f-e_i}\), where \(e_i\) is the coordinate unit vector. Substitution of the nine terms of \(F\) gives zero. This finite check only requires indices \(n=m-f+e_i\) with \(m\) listed above and all entries of \(n\) nonnegative. The integer functional works over \(\mathbb C\).

For a cube root \(k\) of unity, the holdout construction uses \(S=c^2+k^2d^2\) and \(T=kcd\). The substitution \((c,d)\mapsto(kd,k^2c)\) fixes both coordinates. With the other four coordinates equal to one, the pairs \((1,2)\) and \((2k,k^2)\) give values of the cyclic sextic differing by \(1-4k^2\ne0\). Clearing an invariant denominator in a proposed formula for \(F\) would force the polynomial to be fixed by this substitution. Lean checks this obstruction for every nonzero invariant denominator. [Endpoint fraction theorem](CyclicSourceTransfer.lean) · [Accepted holdout proof](../holdout-q2/solution.md)

## Divisor support on the protected weighted pencil

On the chart \(X_0=1\), write \((x,u,y,b,v)=(X_1,X_2,Y_0,Y_1,Y_2)\), \(w=u^2\) and \(\lambda=v/u\). The quadratic presentation gives a unique expansion \(a_0+a_1u\) over the weighted equation ring. The paired sign sends \(u\) to \(-u\), so its fixed ring is the weighted ring, including along \(w=0\). On \(w\ne0\) the cover is étale. Its normalized trace on differential forms commutes with the exterior derivative and descends a closed class even when the sign fixes it only up to a boundary. [Pencil quotient](GeometricProtectedPencilQuotient.lean) · [Quadratic presentation](GeometricPencilDoubleCover.lean) · [Étale descent](GeometricPencilEtaleDescent.lean)

The ambient form \(A\Omega/F^3\) is the pullback of the weighted form with coefficient \(\lambda x^2 y^2 b^2 w^2/(2F_{\mathrm{wt}}^3)\) in the coordinate order \((x,w,y,b,\lambda)\). The factor of two comes from differentiating \(w=u^2\). Keeping \(x\) as the normal coordinate identifies the first three derivatives of the weighted equation and the first two derivatives of its numerator with those of the protected equation and numerator. The resulting weighted residue pulls back to the four-form used by the certificate theorem. [Ambient pullback](GeometricPencilMeromorphicForm.lean) · [Normal derivatives and residue](GeometricProtectedWeightedResidue.lean)

Let \(B\) be the weighted coordinate algebra with \(w\) and \(\partial F_{\mathrm{wt}}/\partial x\) inverted. Lean identifies its fraction field with the subfield generated by the five weighted coordinates. The four-form `chartResidue` is defined over \(B\). A primitive in the function field exists exactly when the form becomes a boundary on one nonempty principal open. In the forward direction, write the primitive as a three-form divided by a ring element. A second ring element kills the difference in the cleared four-form identity. Inverting their product gives the primitive on the open. In the reverse direction restriction to the generic point gives the rational primitive, whose pullback gives the protected certificate. Lean also checks that exactness on this principal open can be tested after adjoining the square root of \(w\). The outstanding step in this argument is to prove the existence of such an open for this particular class. Chapter 3D.5 uses the supported order-three projector on the weighted threefolds and relative divisor support over the pencil. [Boundary on a principal open](GeometricProtectedWeightedSupport.lean) · [Certificate entry](Solution.lean) · [Chapter 3D.5](../../docs/03d-hodge-loci.md#3d5-sextic-fourfolds-with-a-paired-sign-and-an-order-three-symmetry)

## The projective generic fiber

Let \(T\) be the protected weighted sextic over \(F=\mathbb C(\lambda)\). At \(\lambda=0\) the five partial derivatives upstairs have no common nonzero zero. A valuation-ring specialization of a putative generic singular point gives quasismoothness over an algebraic closure of \(F\). The normalized gradient opens then give a sixteen-chart cover of \(T\). The equation has order-three character zero, and the numerator character cancels the determinant of the weighted volume form. [Generic quasismoothness](GeometricProtectedPencilSmooth.lean) · [Projective atlas and triple-pole class](GeometricProtectedPencilAtlas.lean)

At the protected function-field point, the projective de Rham class restricts to four times the relative three-form. The factor is \(2!\) from the second normal derivative times \(2\) from the double cover. The diagonal action fixes this three-form. The point lies in every dense open of \(T\). Indeed, any polynomial relation at the point specializes throughout the first chart where \(w\ne0\), and every dense open meets that chart locus. [Vertex normalization](GeometricProtectedPencilVertex.lean) · [Order-three action](GeometricProtectedPencilAction.lean) · [Projective restriction](GeometricProtectedProjectiveSupport.lean) · [Density](GeometricProtectedPencilDensity.lean)

If the projective class vanishes on a dense open, its restriction to the function field gives a relative primitive. Lifting the primitive and wedging with \(d\lambda\) gives the absolute primitive of the protected four-form. A finite Galois extension of the function field also suffices, since the trace on differential forms commutes with the differential. The remaining Lean input on this route is the divisor support supplied on paper by the order-three weighted threefold theorem. [Passage to the fourfold](GeometricPencilFiberBoundary.lean) · [Galois descent](GeometricPencilGaloisDescent.lean) · [Chapter 3D.4](../../docs/03d-hodge-loci.md#3d4-order-three-weighted-sextics)

For the generator \(g\) of the order-three action, put \(P\alpha=(\alpha+g^*\alpha+(g^*)^2\alpha)/3\), where \(\alpha\) is the protected projective residue. The chart \(X_0=1\) with \(X_1\) as normal is stable, and \(g\) fixes the normalized coordinate \(X_1/X_0\). The normal derivatives of the numerator retain its character. This character cancels the determinant of the chart volume, so the triple-pole vertex is fixed. Evaluation on this chart identifies the field-point restrictions of all three translates. Thus \(P\alpha\) is fixed and has the same field-point restriction as \(\alpha\). If the invariant-sector theorem supplies a dense open on which \(P\alpha\) vanishes, the protected certificate follows. Lean 4.36 checks this implication. The divisor support of \(P\alpha\) remains the geometric input. [Invariant projection and field restriction](GeometricProtectedPencilProjector.lean) · [Certificate entry](Solution.lean)

## A single transcendental complex fiber

Fix any complex number \(z\) transcendental over \(\mathbb Q\). Let \(F_0=\mathbb C(\lambda)\) be the pencil field and \(E\) the protected weighted function field. Both \(\overline{F_0}\) and \(\mathbb C\) are algebraically closed of cardinality continuum. Give them the structure of fields over \(\mathbb Q(T)\) by sending \(T\) to \(\lambda\) and \(z\), respectively. Their transcendence bases over this countable field have the same cardinality, so there is an isomorphism carrying \(\lambda\) to \(z\) and fixing \(\mathbb Q\). The sextic and its numerator have rational coefficients in \(\lambda\), hence they become exactly the equation and numerator at \(z\). Transport of the five partial derivatives also proves that this complex member is quasismooth. This isomorphism changes the embedding of the original complex scalars.

Embed \(\overline{F_0}\) into \(\overline E\) over \(F_0\) and use the isomorphism to give \(\overline E\) its new complex scalars. On \(X_0=1\), the four coordinates \(x,w,y,b\) generate a field over these scalars that contains \(E\). A rational primitive of the spatial three-form in this field gives the protected certificate. Indeed, separability identifies the differentials over the new constants with those over \(F_0\). In \(\overline E\), the primitive is a finite sum of forms from \(E\) with algebraic coefficients. They lie in a finite Galois extension of \(E\), where normalized trace commutes with the exterior differential and sends the pulled-back spatial form to itself. This descends a primitive to \(E\), where the pencil boundary theorem applies.

On paper, the order-three support theorem supplies the geometric input on this single fiber. Quasismoothness gives geometric integrality because two positive-degree factors over an algebraic closure would meet in weighted projective space and the cone would be singular along their intersection. Thus the generic chart after extending constants has function field the compositum of the two fields above. The supported projector kills the restriction of the averaged residue to the complement of its supporting divisor. On the stable chart with invertible first normal derivative the three translates have the same field restriction, namely four times the spatial form. Shrink to a nonempty affine open in the divisor complement and this chart. Affine algebraic de Rham cohomology then gives a primitive in the chart field. The formal proof still needs this divisor support in the complex de Rham model. [Order-three support theorem](../../docs/03d-hodge-loci.md#3d4-order-three-weighted-sextics) · [Complex chart descent](GeometricPencilAlgebraicDescent.lean) · [Certificate entry](Solution.lean)

One direct cubic-factor construction fails on every such fiber. Write \(y=x_2\) and \(b=x_3\) in the homogeneous pencil coordinates. Consider a binary sextic in \(x_0,x_1\), plus multiples of \(y^6,b^6\), the cube of an invariant weighted quadratic, and the product of cubics of characters \(\omega\) and \(\omega^2\). In the first cubic the coefficient of \(b\) at \(y=w=0\) is a binary quadratic \(U\). In the second, the coefficients of \(w\) at \(y=b=0\) and of \(y\) at \(w=b=0\) are a binary linear form \(L\) and a binary quadratic \(V\). The character weights force the coefficients of \(bw\) and \(by\) in the entire expression to be \(UL\) and \(UV\), respectively. Indeed, the invariant quadratics are spanned by \(w,b^2,x_0y,x_1y\), and neither cubic character permits a pure binary cubic. The protected equation therefore requires \(UL=(z/2)x_1^3\) and \(UV=x_0^3x_1/2\). The first identity forces \(U\) to be a nonzero multiple of \(x_1^2\), contradicting the second. This rules out that factorization even after a graded equivariant coordinate change, since such a change mixes only \(x_0,x_1\) among weight-one variables of the same character and sends \(w\) to an invariant quadratic.

### The moving surface on the chosen fiber

On the normal chart \(x_0=1\), write \((w,y,b)=(w,x_2,x_3)\). These three functions are algebraically independent at the protected complex point. Indeed, the equation is monic of degree six in \(x_1\), so the point with independent projection coordinates lifts over an algebraic closure. Specialization of polynomial relations gives independence over the pencil field, and the algebraic change of constants preserves it. On a surface swept out by a curve over a curve, the three functions \(w^3,y^3,b^3\) satisfy a polynomial relation. Their cubes are invariant under the order-three action, so the same equation vanishes on the whole orbit. Its value at the protected point is nonzero. Taking the product works for finitely many surface components and their image closures. [Moving-curve divisor](GeometricMovingCurveDivisor.lean)

This support calculation also applies to an integral one-parameter deformation of the surface whose total function field has transcendence degree at most three. The four functions \(t,w^3,y^3,b^3\) satisfy a relation. Remove its largest factor \(t^m\) before setting \(t=0\). Cancellation is valid in the domain of the total sweep, and the resulting polynomial at zero is nonzero on the protected chart. Its pullback vanishes on every specialization of the sweep over \(t=0\). [Specialization of the divisor equation](GeometricMovingCurveDivisor.lean)

A regular connection also lets a cohomology identity specialize when its parameter denominator vanishes. Write \(t\) for the parameter and suppose specialization kills \(tM\) in the relative module \(M\). Differentiating \(t^{n+1}v=0\) gives \(t^n((n+1)v+tDv)=0\). Induction in characteristic zero shows that every \(t\)-power torsion class specializes to zero. Factoring out the power of \(t\) proves the same for a class killed by any nonzero polynomial in \(t\). Thus a generic equality between two regular relative classes extends to the chosen fiber. Applying this criterion still requires a relative class whose specialization has curve support and whose generic value equals the protected class. [Specialization with connection](GeometricMovingCurveSpecialization.lean)

The normal chart carries the closed three-form itself. Its value equals \(1/12\) times the sum of the three translated triple-pole vertices. Each vertex has the chart factor four and the orbit average has denominator three. For a degree-four correspondence class supported over the sweep, restriction and the Künneth projection show that every averaged spatial coefficient in degree three vanishes on the common complement. Consequently, identifying the protected class in the span of these coefficients on this chart would supply the primitive on the complement and the certificate. This identification remains open in Lean. [Average on the normal chart](GeometricMovingCurveResidue.lean) · [Curve coefficients and the certificate](GeometricMovingCurveCylinder.lean)

The projector argument of §3D.4 also applies if the parameter curve degenerates in specialization. Keep the projective threefold on the left and restrict the right factor to the normal chart. A degree-six class supported away from the principal open on the right restricts to zero there. Künneth naturality gives zero for its degree-\((3,3)\) component after restriction. Contracting the left factor with any degree-three functional therefore gives a class supported on the divisor. The missing geometric input in this version is a supported class whose contraction equals the protected residue on the chart. [Supported projector coefficients](GeometricMovingCurveProjector.lean)

The literal seed curve gives an exact test of the need to move the correspondence. Its three defining equations vanish at \([0:0:y:1:-y^2]\) with \(y^3=i-1\), for every value of its parameters \(r,\theta\). The protected sextic takes the value \(1+2iz^6\) there. Its vanishing would imply \(4z^{12}+1=0\), which is impossible for a transcendental \(z\). Moreover, on the line \((x_0,x_1,x_2,x_3)=(1,0,1,0)\) the protected polynomial has quadratic coefficient \(z/2\) in \(w\) and linear coefficient zero. A translated cube \(c(aw+b)^3+d\) with vanishing linear coefficient also has vanishing quadratic coefficient. This excludes the cyclic triple-cover form \(c(aw+Q(x))^3+P(x)\) for every nonzero \(z\), including graded changes of coordinates of the literal seed form \(w^3+P(x)\). [Seed-curve and shifted-cube calculations](GeometricMovingCurveDivisor.lean)

## Trace along the cubic projection

On the chart \(X_0=1\), write \((a,y,b,w)=(X_1,X_2,X_3,X_4)\) and let \(z\) be the pencil parameter. The equation in \(w\) has leading coefficient \(m=1+z^6\), quadratic coefficient \(zy/2\), and linear coefficient \(za^3b/2\). Its numerator is \(nw^2\) with \(n=za^2y^2b^2\). At the protected root \(r\), put \(g=f'(r)\), \(B=f''(r)/2\), and \(\Delta=B^2-4mg\). Both \(g\) and \(\Delta\) are nonzero in the function field. The other two roots are \(r+(-B\pm\sqrt\Delta)/(2m)\). The discriminant of the full cubic is nonsquare in the rational function field of \((a,y,b)\). At \(a=0, y=1, b^6=-2\), it has a simple zero in the \(b\) direction. The triple-pole edge changes the protected representative into the residue with \(w\) as normal coordinate, up to the known factor of four and an exact form. [Cubic chart and edge](GeometricCubicSheetResidue.lean)

Let \(\omega_r,\omega_s,\omega_t\) be the three resulting forms over a splitting field. They satisfy \(\omega_r+\omega_s+\omega_t=0\) as forms. The scalar coefficient of \(\omega_r\) is nonzero. A primitive for \(\omega_r-\omega_s\) over the quadratic algebra that parametrizes the two companion roots would give a certificate. Indeed, evaluation at its two roots gives primitives for both differences. Adding them gives a primitive for \(3\omega_r\), which descends to the protected function field after division by three. The new Lean entry proves this implication. Existence of the primitive remains open in Lean. [Sheet difference and descent](GeometricCubicSheetResidue.lean) · [Certificate entry](Solution.lean)

One exact search over \(\mathbb Q(z)\) tested primitives for \(\omega_r\) with three coefficients of the form \(P/(g^3\Delta^2)\). Here \(P\) has weighted degree at most 15 and is reduced to degree at most two in \(w\) using the cubic. Projecting to the required sign and order-three characters gives 871 unknowns. Implicit differentiation on the cubic gives 1,487 coefficient equations. An exact row annihilates all 871 columns and pairs nontrivially with the target, ruling out that bounded family.

### A rational two-form for the cubic sheet difference

Write \(d=1+a^6+y^6+b^6+ayb/2\) for the constant coefficient of the cubic and \(k=z/2\). The protected orientation is \(-\Omega\), where \(\Omega=da\wedge dy\wedge db\). The vector field \(V=a\partial_a-3b\partial_b\) fixes the quadratic and linear coefficients. Set \(J=Vd=6a^6-18b^6-ayb\), \(J_1=VJ\), and \(J_2=VJ_1\). The chart specialization in Lean proves \(J\ne0\). For a root \(x\), put
\[
L_0(x)=\frac{x^2}{f'(x)},\qquad
L_1(x)=\frac{2x}{f'(x)^2}-\frac{x^2 f''(x)}{f'(x)^3}.
\]
Write \(\delta L_i=L_i(r)-L_i(s)\) for the two specified roots. The coefficients for two integrations by parts along \(V\) are
\[
 A=\frac nJ,\qquad B=n\left(-\frac6{J^2}-\frac{J_1}{J^3}\right),\qquad
 R=n\left(\frac{36}{J^2}+\frac{18J_1-J_2}{J^3}+\frac{3J_1^2}{J^4}\right).
\]
The first two-form is \((A\delta L_1+B\delta L_0)\,\iota_V\Omega\). After subtracting its derivative from \(\omega_r-\omega_s\), the remainder is \(-R\,\delta L_0\,\Omega\).

There is a second vector field \(W=J\partial_y-(\partial_y d)V\). It fixes the linear and constant coefficients of the cubic and sends the quadratic coefficient to \(kJ\). Implicit differentiation gives \(W(x)=-kJ L_0(x)\). With \(\beta=R\,\iota_W\Omega/(kJ)\), the two corrections combine to give
\[
 \eta_0=(A\delta L_1+B\delta L_0)\,\iota_V\Omega+(r-s)\beta,\qquad
 \omega_r-\omega_s-d\eta_0=-(r-s)\,d\beta .
\]
The only sheet-dependent coefficient on the right is \(r-s\). The form \(\beta\) is rational in \(a,y,b\). Lean proves this identity in the protected quadratic algebra and proves that exactness of its right-hand side is equivalent to exactness of the original difference. A primitive for \(-(r-s)d\beta\) remains to be constructed. [Rational integrations](GeometricCubicSheetIntegration.lean) · [Protected identity and exactness equivalence](GeometricCubicSheetResidue.lean) · [Certificate entry](Solution.lean)

The coefficient of the final three-form can be written without the pencil parameter. With \(Y=\partial_y d\) and \(N=2a^2y^2b^2(36J^2+(18J_1-J_2)J+3J_1^2)\), it is
\[
 \frac{\omega_r-\omega_s-d\eta_0}{(r-s)\Omega}
 = -\frac{J W(N)+(2YJ-5W(J))N}{J^6}.
\]
At \(a=y=b=1\) this rational function takes the value \(-357215216/371293\). In particular the second correction still leaves a nonzero coefficient.

A one-component primitive of the form \(H\,dr\wedge ds\) is ruled out by an exact rational calculation. Hold the roots \(r,s\) fixed, write \(t\) for the third root, and set \(v=a^3 b\), \(X=a^2\). Then \(ky=-m(r+s+t)\), \(kv=m(rs+(r+s)t)\), and the curve has equation
\[
 X^{12}+(1+y^6+mrst)X^9+\tfrac12 yvX^8+v^6=0.
\]
The possible poles of a rational antiderivative bound its numerator to a 132-dimensional space after clearing \(v^5(t-r)^3(t-s)^3\). Constants give a kernel vector. At \((z,r,s)=(2,1,2)\) the derivative matrix has rank 131, and adjoining the target gives rank 132. A maximal augmented minor is 538 modulo 1009, so it remains nonzero over the generic field. This calculation concerns the single component \(dr\wedge ds\).

### Integration along simultaneous translation of the three roots

Write \(\rho=r-s\), and let \(G\) denote the scalar in the preceding reduction, so that the remaining form is \(\rho G\Omega\). Put \(P=J^6G\) and \(d_a=\partial_a d,\ d_y=\partial_y d,\ d_b=\partial_b d\). With \(q=ky,\ c=ka^3b,\ m=1+z^6\), consider the vector field
\[
T_a=3ma^3d_y+2q d_b-ck a^3,\qquad T_y=-3ma^2 J,\qquad
T_b=-9ma^2b d_y-2q d_a+3ck a^2b .
\]
Its divergence vanishes. For \(H=ka^2J\) one has \(Tq=-3mH,\ Tc=-2qH,\ Td=-cH\). Differentiating the cubic at either simple root gives \(Tr=Ts=H\). Thus \(T\rho=0\). Let \(S=TJ\). On the chart \(a=0, y=w=1, b^6=-(2+m+k)\) the field has \(S=96k b^6\ne0\). This proves that \(S^{-1}\) exists at the protected generic point.

Starting with \(P_0=P\), define the five numerators by
\[
P_{i+1}=\frac{S\,T(P_i)-(2i+1)T(S)P_i}{5-i}\qquad (0\le i<5).
\]
The following rational two-form removes five powers of \(J\) by integration by parts:
\[
\xi_T=-\rho\sum_{i=0}^4
 \frac{P_i}{(5-i)S^{2i+1}J^{5-i}}\,\iota_T\Omega,\qquad
d\xi_T=\rho G\Omega-\rho\frac{P_5}{S^{10}J}\Omega .
\]
The differential identity holds in the quadratic companion algebra. A separate exact polynomial division over \(\mathbb Q[z,a,y,b]\) gives \(P_5=JB\). At \((a,y,b,z)=(1,1,1,2)\), \(120B=-139950469560999584564790747961547650290039021863996928000000\) and \(S=457810\). Thus this correction still leaves a nonzero coefficient. The final certificate would follow from a rational primitive for \(\rho B\Omega/S^{10}\). [Translation and integration by parts](GeometricCubicTranslation.lean) · [Application to the cubic sheets](GeometricCubicSheetResidue.lean)

### Moving components of the paired plane cubics

Write \(y=px\), \(b=qa\), \(S=x^2\), and \(T=a^2\). The resulting equation is the plane cubic
\[
  2\big((1+p^6)S^3+(1+q^6)T^3+mw^3\big)
   +pqS^2T+zqT^2w+zpSw^2=0.
\]
A reducible cubic over an algebraically closed field contains a line. The coefficient \(2m\ne0\) forces such a line to have the form \(w=kS+hT\). Equating the four coefficients after substitution imposes four equations on \(p,q,k,h\). For \(zm\ne0\), they force all four quantities to be algebraic over the constant field. An irreducible cubic in the function field of \(S/T\) remains irreducible after adjoining \(x/a=\sqrt{S/T}\), since a root of degree three cannot belong to an extension of degree two. Thus reducible components in this affine family cannot sweep out the required surface. [Paired cubic and elimination](GeometricPencilCubicLines.lean)

## From the weighted frame to the certificate

On the generic weighted threefold \(T\), the two-prime argument of `fqlx` shows that the kernel of the 66-dimensional residue frame is either zero or the whole frame. One nonzero kernel vector therefore suffices. Specialization gives exactness of the protected affine residue, and clearing denominators produces the certificate. [Arithmetic dichotomy and specialization](GeometricWeightedPoleThree.lean) · [Affine residue to certificate](AffineChartResiduePrimitive.lean)

The order-three action fixes all 66 global residue columns. For the 33 triple-pole columns, the diagonal substitution preserves the vertex two-forms, the edge one-forms and the functions on triple overlaps. If the columns are dependent, restriction already gives a kernel vector. If they are independent and the fixed subspace of \(H^3_{\mathrm{dR}}(T)\) has dimension at most 66, they span that subspace. A nonzero pushforward of the graph cup against upper column zero then gives a kernel vector without solving for its coordinates. [Triple-pole action](GeometricTriplePoleDiagonal.lean) · [Native lower columns](GeometricNativeFrameInvariance.lean) · [Frame and cup criterion](GeometricMovingCurveFrameDetection.lean)

Over the geometric generic field, the order-three action has exactly nine fixed orbits of nonzero weighted homogeneous coordinates. Six representatives have the form \([1:a:0:0:0]\) and three have the form \([0:0:0:1:b]\). At Fermat the two line equations are \(a^6+1=0\) and \(b^3+1=0\). Their degrees and their nonzero resultants with their derivatives persist over the generic field. The pure coordinate points miss the sextic, so these representatives exhaust the fixed orbits. On each normalized chart the invariant tangent direction lies along the corresponding line. The derivative of the line equation is nonzero at its root, so the sextic has no nonzero fixed tangent vector there. If the middle Betti number is 208 and the two de Rham Lefschetz identities on the generic threefold give \(4-\operatorname{tr}(g)=4-\operatorname{tr}(g^2)=9\), averaging gives fixed rank 66. The coordinate calculation is formalized. The cohomological identities remain open. [Generic fixed coordinates](GeometricFixedCoordinateLocus.lean) · [Spatial generator](GeometricNativeFrameInvariance.lean) · [Trace to fixed rank](GeometricMovingCurveFrameDetection.lean)

On the marked fiber, the time contraction of upper column zero followed by the curve residue and the surface connecting map equals \(-3\) times the original Chern-cubic class in canonical \(H^2\) of the surface. This class is nonzero. To finish this route one must prove the fixed-space bound for the generic threefold and show that vanishing of its averaged graph cup forces vanishing of this marked boundary. [Marked surface boundary](GeometricMarkedColumnBoundary.lean) · [Certificate entry point](Solution.lean)

## Reduction at every polynomial pole order

The homogeneous character-one part of the polynomial-pole quotient is spanned by the same 33 degree-six and 33 degree-twelve symbols at every finite pole order. Each Jacobian frame determinant specializes to one at Fermat, so it is nonzero over the generic coefficient field in every degree. Iterating the existing pole-lowering relation therefore reduces an arbitrary numerator to standard monomials. Their weighted degree is at most eighteen; the unique degree-eighteen monomial has character two, and degree zero has character zero. In degrees divisible by six, only the degree-six and degree-twelve character-one pieces remain. [All-order polynomial reduction](GeometricAllPoleFrame.lean)

In the Fermat Jacobian quotient, count the monomials with exponents in the box \(0\le a,b,c,d<5\), \(0\le w<2\). At weighted degree \(a+b+c+d+2w\), the numerator character is \(2a+2b+c\bmod 3\). The bounded monomials form a basis of each indicated piece. The entries below are their dimensions. [`GeometricAllPoleFrame.lean`](GeometricAllPoleFrame.lean#L344)

| Weighted degree | Character 0 | Character 1 | Character 2 |
| --- | ---: | ---: | ---: |
| 0 | 1 | 0 | 0 |
| 6 | 35 | 33 | 35 |
| 12 | 35 | 33 | 35 |
| 18 | 0 | 0 | 1 |
| Total | 71 | 66 | 71 |

For a primitive cube root \(z\), the volume factor changes the three eigenvalues to \(z^2,1,z\). On this 208-dimensional Fermat Jacobian model the trace is \(71z^2+66+71z=-5\), and squaring the action gives the same trace. Over the generic monic coefficient field the frame determinants are units in every character, so the same monomials span the corresponding Jacobian pieces. This proves the upper bound of 66 on the four character-one pieces. Applying it to the fixed part of the generic threefold's de Rham cohomology still requires the residue comparison. [`GeometricAllPoleFrame.lean`](GeometricAllPoleFrame.lean#L399)

The resulting coordinates are unique in the polynomial-symbol quotient. Transport through `genericFrameEquationEquiv` and `genericResidueRealization` shows that every such homogeneous rational residue belongs to the image of `genericFrameRealization`. This does not assert injectivity after rational residue realization, or construct the comparison with global de Rham cohomology. [Native symbol and residue realization](GeometricWeightedPoleThree.lean)

The local normalization now has a finite rational correction at every order. If \(Df=1\) and \(fs=1\), define
\[
Q_0(\phi)=0,\qquad Q_{k+1}(\phi)=Q_k(D\phi)-k!\phi s^{k+1}.
\]
Then
\[
k!\phi s^{k+1}=D Q_k(\phi)+D^k(\phi)s.
\]
This identity holds in a commutative ring with the specified inverse, before passage to a function field. For the weighted normal chart the scalar substitution is \(\phi=P/n\), \(D=n^{-1}\partial_0\), and \(n=\partial_0 f\). The unnormalized triple-pole case gives the existing source correction exactly and is used by `CycleQ2WeightedPoleThree.reduce`. [Normal primitive and triple-pole specialization](GeometricNormalPolePrimitive.lean)

## The geometric construction that remains

On the smooth proper parameter curve \(C\), `exists_full_product_class` gives a normalized degree-four class supported on the full graph closure in \(C\times T\). Its ordinary image vanishes over a neighborhood of the function point of \(T\). The same curve construction retains the seed data for the nonzero marked numerator trace. [Full product class](GeometricMarkedFundamentalClass.lean) · [Marked trace](GeometricMarkedGysinNumerator.lean)

Inside that neighborhood, `exists_frame_patch` finds a nonempty principal open \(U\) carrying all 66 residue forms. The equivalence `cechPatchEquiv` identifies its Čech de Rham cohomology in degree three with the native quotient of ordinary three-forms. The cotangent basis consists of three exact differentials, so every three-form is closed and the two definitions of the derivative agree on generators \(a\,db\wedge dc\). [Native patch](GeometricMonicGenericSupport.lean) · [Affine comparison](SupportedFrame.lean) · [Identification of derivatives](Solution.lean)

There is also a Čech representative retaining the graph support. Resolve the intrinsic de Rham complex by injectives and take the mapping fiber of the restriction from the ambient cover to a cover of the complement. The original support quotient maps to this fiber with zero cochain on the complement. When the two ordered families cover their respective opens, this comparison is a quasi-isomorphism and sends the nonzero supported class \(\Gamma\) to a nonzero relative Čech class. [Ordered Čech complex with support](GeometricMarkedSupportCechFiber.lean)

The proof uses the ordinary image of this particular supported graph class. It first forgets support, then applies the inverse of the affine section comparison computed on an injective resolution. This defines \(\xi\in H^4_{\mathrm{dR}}(C\times T)\). Naturality of that same comparison gives \(\xi|_{C\times U}=0\). Intersecting the chosen finite cover with an original affine equation chart gives an explicit refinement. On a chart in the normalization open, the restricted representative maps to the ordinary image of the ordered local graph class. This image is zero on the whole chart. The local class starts with the connecting morphism of the support sequence, and precomposing it with the preceding quotient map gives zero. Thus the overlap data are essential for detecting the global graph cup. [Resolution and comparison](GeometricOrdinaryCechComparison.lean) · [Ordinary image with support](GeometricIntrinsicOrdinaryComparison.lean) · [Equation-chart vanishing](GeometricMarkedChartForget.lean) · [Certificate entry point](Solution.lean)

A nonzero curve-valued cup pairing of \(\xi\) gives a spatial class \(x\in H^3_{\mathrm{dR}}(T)\) with nonzero pairing against the test and zero restriction to \(U\). It suffices to place the projection of this one class in the span of the global frame. If projection preserves the pairing and takes classes vanishing on \(U\) to classes vanishing at the function field, the projected class is nonzero and any choice of its frame coefficients is a nonzero vector in the native rational kernel. The diagonal order-three automorphism \(\tau\) of the generic threefold fixes its first-chart function point. Every nonempty native normal patch contains this point. Each of the three inverse translates of \(U\) therefore contains the function point, and their intersection contains a nonempty native principal patch \(W\). On this smaller patch, functoriality gives zero restriction for each translate of \(x\), hence for their average. If the test is fixed and the trace is invariant, cup-product naturality makes the average pair to the same scalar as \(x\). One can therefore compare frame values at the function field using the smaller patch \(W\). [Supported pairing](SupportedFrame.lean) · [Projection and rational frame](GeometricSupportedUpperRank.lean) · [Spatial automorphism](GeometricGenericOrbitAction.lean) · [Common native patch](GeometricGenericOrbitPoint.lean)

On the marked fiber, write \(f\) for the original moving cubic and \(g\) for the original row equation. Contraction of \(df\wedge dg\wedge dt\wedge\alpha\) with the time tangent, followed by spatial restriction, gives \(d f_0\wedge d g_0\wedge\alpha_{\mathrm{spatial}}\) on the original chart. Terms with the other three contractions have a remaining \(dt\) factor, which vanishes under that restriction. The calculation applies to the local numerator obtained by clearing both poles in the marked cup and retains its cubic velocity. Identifying its global curve trace with the trace in the certificate still requires a comparison on overlaps. [Marked fiber contraction](GeometricMarkedFiberAdjunction.lean)

The final passage from a nonzero regular time form to a nonzero class is also available in the shared Čech model. A compatible closed family of regular one-forms on a proper integral scheme in characteristic zero is a total boundary only if it is zero: the degree-zero local primitives glue to a global function, and the finite separable field of global functions has zero relative differential. The remaining task is to construct the actual regular time form and prove its equality with the cup trace; nonzero overlap coefficients alone do not establish that equality. [Regular one-form nonvanishing](GeometricCechRegularOneForms.lean)

## Restriction of one column and the marked pairing

The first double-pole label has numerator \(P=x_2x_3^3w\). On \(x_0=1\), write \(f=F(1,x_1,x_2,x_3,w)\), \(n=\partial_{x_1}f\), and \(\nu=dx_2\wedge dx_3\wedge dw\). Its three-form in the function field is
\[
\frac{1}{n}\partial_{x_1}\!\left(\frac{P}{n}\right)\nu
=-\frac{P\,\partial_{x_1}^2f}{n^3}\nu .
\]
One can compare a global class with this residue on a single normal chart. If that class vanishes away from a divisor, the function point factors through the complement. Functoriality sends the class to zero there. The affine comparison identifies this pullback with evaluation of the chart form modulo boundaries. The chart used to identify the residue can therefore be chosen independently of the open witnessing support. This gives a checked implication from these geometric hypotheses to an ordinary de Rham boundary for the displayed form. [Marked numerator and coefficient](GeometricMarkedDoublePole.lean) · [Affine comparison and support](SupportedFrame.lean) · [Marked chart implication](GeometricMarkedChartSupport.lean)

On the coordinate chart with anchor \(a\), the physical diagonal action pulls the normalized section \(X_j/X_a^{w_j}\) back to \(\lambda_j\lambda_a^{-w_j} X_j/X_a^{w_j}\), with \(\lambda=(\zeta^2,\zeta^2,\zeta,1,1)\). The same equality holds after restricting the sections to smaller opens. Every upper numerator has degree six and cyclic character one. Its character cancels the coordinate determinant in the vertex and edge forms on each gradient open and intersection. Transport across the generic Hodge isomorphism shows that the order-three pullback fixes all 33 upper residue classes. The first class has numerator \(x_2 x_3^3 w\). [Projective coordinates](GeometricProjectiveCoordinatePullback.lean) · [Gradient opens](GeometricOrbitGradientPatches.lean) · [Upper residues](GeometricMarkedUpperInvariance.lean)

The order-three action fixes the homogeneous meromorphic form \(P\Omega/F^2\) on the affine cone. A separate construction takes a weight-six numerator to a Čech class on the projective threefold using its sixteen coordinate-and-gradient opens. On any map factoring through one of these opens, the pullback is represented by the vertex three-form. At the function-field point, vanishing of the class is equivalent to exactness of the normalized coordinate three-form. The symmetry calculation passed Lean 4.36 kernel replay. The projective and function-field comparisons elaborated with the Lean 4.33.1 geometry cache and extracts from the PR sources. Their full Lean 4.36 import graph still needs verification. [Symmetry before residue](GeometricMarkedEulerForm.lean) · [Projective class](GeometricGenericDoublePoleResidue.lean) · [Native chart and function-field restrictions](GeometricNativeDoublePoleChartEvaluation.lean)

For each of the 33 lower labels, the weight-twelve component of its original monomial gives a degree-three Čech–de Rham class on the generic weighted sextic. On the sixteen gradient opens its cochain consists of vertex three-forms, edge two-forms and triangle one-forms. The differences of the vertex forms are the exterior derivatives of the edge forms. The corresponding identity on triples and the vanishing alternating sum on quadruples complete the cocycle. On the first spatial chart, expansion of the second step of the normal-numerator recurrence gives precisely the prescribed native three-form. Restriction therefore identifies the lower class with the original frame column modulo derivatives of two-forms. [Vertex identity](GeometricTriplePoleVertex.lean) · [Cocycle and affine restriction](GeometricTriplePoleCech.lean) · [Native lower columns](GeometricNativeLowerFrame.lean)

Together with the 33 double-pole lifts, this gives a linear map on all 66 labels whose restriction is the native frame. Take the (1,3) Künneth component of the ordinary graph class. Evaluating the curve factor against a linear functional and averaging the spatial factor over the order-three action gives a class on the threefold. Its restriction to the common orbit patch vanishes by support. It therefore suffices to exhibit one such spatial coefficient that is nonzero and belongs to the image of the 66-column map. A preimage gives a nonzero vector in the native kernel. [Spatial coefficient and kernel](GeometricSupportedMixedComponent.lean) · [Certificate entry](Solution.lean)

Cupping the graph with the fixed first upper column and taking the averaged top-degree trace computes the pairing with that same spatial coefficient. On the proper integral curve, a linear evaluation on closed regular one-forms extends to de Rham cohomology in degree one. Thus identifying the curve-valued graph cup with a regular form of nonzero marked value would detect a coefficient. The identification with the seed trace and membership of the same coefficient in the residue span remain open. [Extension of the curve evaluation](GeometricMarkedCurveEvaluation.lean) · [Marked cup calculation](Solution.lean)

For the marked test, the shift \(w+x_2^2\) is the first native coordinate and \(w\) is the last homogeneous coordinate. On the four normal charts with \(F_w\) invertible, the scalar densities agree and the oriented normal volumes have opposite signs. Subtracting the homogeneous vertex from the original test vertex gives \(-(-1)^a\,d c_a\) on the chart with anchor \(a\), where \(c_a\) is the two-form comparing the canonical and normal lifts. On a common refinement, the missing identity for an ordered edge from \(A\) to \(B\) is \((\tau-\sigma)_{AB}=G_B|_{A\cap B}-G_A|_{A\cap B}\), with \(dG_A=(\tau-\sigma)_A\) on every vertex. The four normal-chart calculations prescribe \(G_{(a,w)}=-(-1)^a c_a\). [Fixed marked vertex comparison](GeometricMarkedNormalOrientation.lean)

The marked correspondence gives another criterion. Given its nonzero curve-valued cup trace in ordinary Čech–de Rham cohomology, a linear functional on the curve factor extracts a threefold class with zero restriction and nonzero pairing against the same test. If a supported nonzero class belongs to the invariant filtered piece of dimension at most 33, the 33 double-pole columns are dependent as soon as each has a lift into that piece. This follows from rank–nullity and gives a relation supported entirely on the double-pole labels. The full 66-column version instead uses preservation of the test pairing and of rational vanishing under projection to the invariant part. [Extraction of a supported class](SupportedFrame.lean) · [Rank and the two frame criteria](GeometricSupportedUpperRank.lean)

The geometric input to these criteria remains open in Lean. The marked computation takes place on the seed fiber. Its nonzero trace must be identified with the value of the relative curve trace for the same correspondence, and a supported class or relation must be placed in the span of the prescribed residues. The single-column criterion specifically requires divisor support of the marked test class or a global lift with the same rational restriction. A differential on the smooth time chart that evaluates nontrivially at the mark survives extension to the generic coefficient field. [Marked time differentials](GeometricMarkedTimeDifferential.lean) · [Monic sextic time chart](GeometricMonicTimeDifferential.lean)

## Comparing pivots on the marked threefold

Write the shifted chart coordinate as \(y=w+x_2^2\). To lift a homogeneous pivot direction, differentiate the shift along that direction and add the corresponding \(y\)-velocity. The resulting first-order coordinates satisfy the original deformed sextic equation. For two distinct projective charts, let \(G_A,G_B\) be the two-forms comparing the canonical lifts with these homogeneous lifts. On the intersection of their chosen gradient patches the native edge satisfies
\[
e_{\mathrm{native}}+G_B=G_A+e_{\mathrm{residue}}.
\]
The weight-two pivot proves the formula where \(F_w=3w^2\) is invertible. The element \(w\) is a nonzerodivisor on each marked chart and stays regular on the localized overlap. Consequently the equality of two-forms descends to the whole overlap, and functoriality gives it over any complex algebra. [Lift](GeometricMarkedPivotAlgebra.lean) · [Regularity](GeometricMarkedNormalRegularity.lean) · [Edge comparison](GeometricMarkedPivotComparison.lean)

A top trace on an ordered intersection of four opens detects a degree-six de Rham class if its value on the top component of the cocycle is nonzero. It suffices that the trace kill exact three-forms and the four face restrictions. Each face condition follows from vanishing on the native Čech boundary by applying the boundary to a cochain supported on that face. For the graph argument one still has to compute the value of the ordinary graph cup and place the detected spatial coefficient in the native residue frame. [Top-degree detection](GeometricMarkedTopClass.lean)

## Specializing the upper residue columns

Let \(R\) be the coefficient ring of the universal sextic \(F\). For a pair of homogeneous derivatives \(F_i,F_j\), both the generic and marked calculations evaluate forms over the same ring
\[
\bigl(R[x_0,x_1,x_2,x_3,w]/(F)\bigr)[1/(F_i F_j)].
\]
The three-form on a vertex and the two-form on an edge commute with the chart homomorphism and the change to fiberwise differentials. For every matrix index \(n<33\), the specialized sections on the generic gradient cover give precisely \(\texttt{upperClass}\;n\) in ordinary de Rham cohomology of the native incidence model. [Universal sections](GeometricMarkedUpperFamily.lean) · [Fiber evaluation](GeometricMarkedResidueSpread.lean) · [Generic class](GeometricMarkedColumnSpread.lean)

For \(n=0\) the numerator is \(x_2x_3^3w\). On all sixteen marked opens, the difference of the homogeneous and native vertex forms is the exterior derivative of their two-form correction, with the native vertex sign fixed by the weight-two chart. The differences of their edge forms are the Čech coboundary of that same correction. The specialized edges therefore define the native test class in \(H^1(T_{57},\Omega^2)\). Its time evaluation on the moving curve agrees with the two-equation graph numerator and has the negative of the moving cubic's nonzero trace. [Vertices](GeometricMarkedVertexComparison.lean) · [Global Hodge comparison](GeometricMarkedProjectiveTest.lean) · [Numerator comparison](GeometricMarkedProjectiveTrace.lean) · [Evaluation of column zero](GeometricMarkedColumnSpread.lean)

On a smooth fourfold, a filtered degree-four representative cups with the pulled-back double-pole test through its \((2,2)\) term and the test's \((2,1)\) edge. One cover computes the ordinary degree-seven cup for every upper column and any filtered representative of the chosen class. Its only component has bidegree \((4,3)\). Applying its trace to the normalized generic graph still requires comparison with the marked relative trace. The averaged spatial coefficient must also be shown to belong to the full 66-column span. [Filtered cup](GeometricMarkedFilteredPullback.lean) · [Native column cup](GeometricMarkedColumnCup.lean) · [Certificate entry](Solution.lean)

## Detecting the first column on the swept surface

Let \(U\) be an orbit-stable open disjoint from the swept surface and let \(S\to T\) be a smooth projective model of that surface mapping to the generic threefold. If restriction \(H^3(T)^{\mu_3}\to H^3(U)\) were injective, its transpose would be surjective. By duality its transpose comes from compactly supported classes on \(U\), averaged over the group. Each such class pulls back to zero on \(S\). A nonzero pullback of the first column therefore forces a kernel. Rank-nullity then gives a relation among the 66 native columns when they lift through an invariant space of dimension at most 66. [Restriction and rank argument](GeometricSupportedUpperRank.lean)

On the marked fiber the first column has nonzero coherent pullback to both proper models. The following argument detects its generic pullback using the proper family of curves and the marked tangent. The restriction-to-kernel implication still requires compact-support duality, the invariant dimension bound and the lifts of the native columns. [Marked restrictions](GeometricMarkedColumnSpread.lean) · [Flat specialization and combined criterion](GeometricSupportedUpperRank.lean)

### From the marked tangent to the generic surface

Here is a proof in algebraic geometry of the nonvanishing needed in the restriction argument. Write \(A\) for the affine scheme of monic sextic coefficients, \(K\) for its function field and \(T_K\) for the native generic threefold. For the marked-compatible incidence component, the pullback of \(\texttt{upperClass}\,0\) to a smooth projective model of the generic graph is nonzero in degree-three de Rham cohomology.

1. Choose the affine integral time neighborhood \(B\to A\), its marked point \(b\) and the dense open \(D\subset B_K\) given by marked compatibility. The time map is smooth of relative dimension one. The incidence curve \(p:E\to B\) is smooth proper of relative dimension one, with its given projection \(q\) to the sextic family. The marked dual-number tangent \(v\) lies over the constant coefficient point. The first-order family and its projection along \(v\) are identified with the original marked ones by `tangentFamilyIso` and `tangentFamily_q`. We may shrink the coefficient base around the smooth marked sextic to its smooth locus. Monicity excludes the weight-two vertex. The Jacobian criterion supplies a nonvanishing chart partial at each remaining point, so the sixteen normalized gradient opens cover the hypersurface. [Time family, properness and tangent](GeometricMonicIncidenceCorrespondence.lean) · [Marked-compatible component](GeometricMarkedProjectionSurvives.lean)
2. Use column zero's ordered two-form edge, with numerator \(x_2x_3^3w\), on those opens. Take differentials relative to \(A\), retaining the time direction. The triple-overlap identity makes the edge a coherent Čech cocycle. Its changes of homogeneous frame agree on restrictions. Pulling it back through \(q\) thus defines a class in \(H^1(E,\Omega^2_{E/A})\). The projection factors over the raw coefficient scheme. Its surjection to the monic coefficient ring identifies the relative differential modules on every open. The theorem `monicSurfaceClass_eq_zero_iff` shows that this change preserves and reflects boundaries for the incidence class. For a map of coefficient rings, `change_base` identifies the pulled-back form on each overlap with the edge of the specialized equation. On the actual moving incidence surface, `monicSurfaceRow_value` evaluates the native numerator at its five pulled-back weighted coordinates. Passing to a common affine refinement respects coboundaries. [Relative chart and fiber formulas](GeometricRelativeColumnCharts.lean) · [Quotient of coefficients](GeometricRelativeCoefficientQuotient.lean) · [Incidence pullback](GeometricRelativeColumn.lean)
3. Taking determinants in the smooth cotangent sequence gives \(\Omega^2_{E/A}=p^*\Omega^1_{B/A}\otimes\omega_{E/B}\), with the time differential first. Leray over the affine \(B\) and the projection formula identify the pulled-back class with a section \(s\) of \(\Omega^1_{B/A}\otimes R^1p_*\omega_{E/B}\). This sheaf is locally free and commutes with passage to every fiber. Indeed, \(Rp_*\omega_{E/B}\) is perfect and satisfies derived base change. On every geometric fiber, Serre duality identifies the dimension of its top cohomology with the number of connected components. This number is locally constant for a smooth proper family, by the finite étale Stein factorization. Near \(b\), trivialize the two bundles of a complex computing \(Rp_*\omega_{E/B}\) in degrees zero and one. The differential has constant rank \(r\). Invert an \(r\)-minor that is nonzero at \(b\). Row and column operations split off the identity block of size \(r\). The entries in the remaining block vanish at every point and hence vanish on the reduced base. The cokernel is free on this neighborhood, and reducing the same presentation computes its fiber and the image of each section. [Smooth proper base change](https://stacks.math.columbia.edu/tag/0FM0) · [Finite étale Stein factorization](https://stacks.math.columbia.edu/tag/0BUN) · [Curve duality](https://stacks.math.columbia.edu/tag/0E6N)
4. At \(b\), contract the first factor of \(s(b)\) with \(v\). On an étale coordinate chart with time coordinate \(u\) and fiber coordinate \(z\), this sends \(a\,du\wedge dz\) to \(a|_{E_b}\,v(u)\,dz\). Equivalently its value on \(df\wedge dg\) is \(v(f)d_{E_b}g-v(g)d_{E_b}f\) for any local lift of \(v\). Changing the lift by a vertical vector gives zero since \(\Omega^2_{E_b}=0\). This is the marked time evaluation on two-forms. On ordered overlaps the specialized relative edge is the marked value used in \(\texttt{markedClass}\), with reversed overlaps obtained by antisymmetry. Thus the image in \(H^1(E_b,\omega_{E_b})\) is the class computed by \(\texttt{timeHodge}\) after \(\texttt{qHodge}\). The theorem `CycleQ2RelativeColumn.marked_trace` gives a nonzero differential trace for this ordered-edge class. Consequently \(s(b)\ne0\). The inclusion of a locally free module on integral \(B\) into its generic fiber now gives \(s(\eta_B)\ne0\). Here the target is \(\Omega^1_{\kappa(\eta_B)/K}\otimes H^1(E_{\eta_B},\omega_{E_{\eta_B}/\kappa(\eta_B)})\). It retains the time differential and the cohomology of the whole proper curve. [Marked evaluation on forms](GeometricLiteralAbelJacobiEvaluationGlobal.lean) · [Signed nonzero marked trace](GeometricMarkedColumnSpread.lean)
5. The joint map embeds \(E_D\) as a closed subscheme of \(D\times_K T_K\) by `joint_isClosedImmersion`. Take its reduced closure over the proper generic parameter curve and resolve it in characteristic zero, keeping the smooth open \(E_D\). Projectivity follows by taking its closure in the product of the projective parameter curve and the projective threefold. If the surface is disconnected, take a component on which the generic vector in step 4 is nonzero. Call the resulting smooth projective surface \(S\). The coherent two-form edge of the native lift pulls back to a class \(a\in H^1(S,\Omega^2_{S/K})\). Its restriction to \(E_D\), followed by the determinant and generic-time maps of step 3, is the corresponding component of \(s(\eta_B)\). This follows componentwise from the generic edge formula and base change of differentials. Hence \(a\ne0\). Since \(\Omega^3_{S/K}=0\), the vertex term of the native de Rham lift pulls back to zero. Its ordinary pullback is the image of \(a\) under the top-form edge map. Hodge-to-de Rham degeneration for smooth proper schemes in characteristic zero makes this map injective because \(E_1^{2,1}=E_\infty^{2,1}=F^2H^3_{\rm dR}(S)\), since \(F^3=0\). This proves the asserted nonvanishing. [Surface representative](GeometricMarkedFilteredPullback.lean) · [Native column identity](GeometricRelativeColumn.lean) · [Deligne–Illusie, Corollaire 2.7](https://math.uchicago.edu/~emerton/prismatic/Deligne-Illusie.pdf)

The same detection gives a smooth projective model of a component of the swept **image**. A component with nonzero pullback must have two-dimensional image. A map to a point or a curve factors rationally through a smooth model on which every two-form vanishes. Resolve the rational map from the graph component to a projective resolution of its image. Properness extends this map at codimension-one points of the smooth graph, so its indeterminacy consists of finitely many closed points. Their images on the parameter curve miss its generic point. The resolved graph therefore retains the same nonzero generic-time restriction. Functoriality then forces the pullback to the resolved image to be nonzero as well.

### From the swept surface to a native kernel vector

There is also a direct conclusion from the generic surface nonvanishing proved above. Let \(f:S\to T\) be its proper map from a smooth projective surface to the smooth generic threefold, and let \(a\) be the first upper residue. Thus \(f^*a\ne0\) in \(H^3_{\mathrm{dR}}(S)\). The class \(a\) is fixed by the order-three automorphism \(g\). All de Rham groups in this argument are relative to the coefficient field. [First upper residue and its invariance](GeometricMarkedUpperInvariance.lean)

By Poincaré duality on the surface, choose \(b\in H^1_{\mathrm{dR}}(S)\) with \(\int_S b\smile f^*a\ne0\). Proper pushforward gives \(y=f_*b\in H^3_{\mathrm{dR}}(T)\) since the dimension difference is one. The projection formula gives \(\int_T y\smile a=\int_S b\smile f^*a\). Put \(x=(y+g^*y+(g^2)^*y)/3\). Invariance of \(a\) and of the trace makes \(\int_T x\smile a\) the same nonzero scalar. Every summand restricts to zero off the corresponding translate of \(f(S)\), by compatibility of proper pushforward with open restriction. Their union is a proper closed subset of the threefold because \(\dim S=2\). Thus \(x\) is a nonzero invariant class whose restriction to the function field vanishes. [Gysin pairing and divisor support](../../docs/03-geometric-support.md#31-divisor-support-and-its-source)

Write \(V=H^3_{\mathrm{dR}}(T)^g\). It has dimension 66. Indeed the weighted Jacobian residue description in §3D.4 gives the four invariant Hodge dimensions \(0,33,33,0\). Equivalently, in the Fermat Jacobian ring the bounded exponents satisfy \(0\le e_0,\ldots,e_3\le4,\ 0\le e_w\le1\). In weighted degrees \(0,6,12,18\), imposing \(2e_0+2e_1+e_2\equiv1\bmod 3\) gives those same four counts. The invariant rank is constant in the connected smooth family, since it is the rank of the averaging projector on a local system. Equivariant de Rham comparison gives this rank over the generic field as well. [Invariant Hodge table](../../docs/03d-hodge-loci.md#3d4-order-three-weighted-sextics)

Let \(L:K^{66}\to V\) send the unit vectors to the 33 upper and 33 lower projective residues. These lie in \(V\) since each numerator has character \(\omega\), the weighted volume has character \(\omega^2\), and the equation is fixed. The native pole normalizations are nonzero scalars and preserve this invariance. Composing \(L\) with restriction to the function field gives the original native residue map. If \(L\) has a nonzero kernel, any vector in that kernel already gives the required rational relation. Otherwise \(L\) is an isomorphism by the dimension count. In this case \(L^{-1}x\ne0\) gives the relation because \(x\) restricts to zero. This proves the kernel assertion in both cases. [Character and ordering of both label sets](GeometricUniversalJacobianFrames.lean) · [Upper restriction](GeometricNativeUpperFrame.lean) · [Lower restriction](GeometricNativeLowerFrame.lean) · [Global residue frame](../../docs/cycle-q2-third-pass.md#5-the-global-weighted-frame-is-now-explicit-mathematically)

If a component or resolution was chosen over a finite coefficient extension \(K'/K\), the relation descends. Scale its coordinates so one is \(1\). Geometric integrality of \(T\) identifies the extended function field with \(K'(T)\). A primitive for the scaled relation lives over this field. Take the field trace divided by \([K':K]\) on coefficients and differential forms. This commutes with the relative exterior derivative for a separable constant extension and fixes the selected coordinate \(1\). The descended vector is therefore still nonzero. The arithmetic kernel dichotomy and specialization then give the protected certificate from this kernel vector. This argument proves the outer assertion of `genericFrameKernel_ne_bot` by Gysin pushforward from \(S\). The particular graph coefficient requested by the current local Lean step \(\texttt{hgeometry}\) is a different statement. [Arithmetic implication](GeometricWeightedPoleThree.lean) · [Certificate entry](Solution.lean)

Lean 4.36 verifies the projective relative Čech class for all 33 columns, its change of coefficients on overlaps, preservation and reflection of boundaries under a quotient of the coefficient ring, and the formula for pulling a double-pole representative to a smooth surface. The marked trace and identification of these representatives with the specified native columns also check against the archived Lean 4.33.1 incidence geometry. The higher-direct-image comparison in steps 3–4 and the Hodge-to-de Rham injection in step 5 remain to be formalized for this family. The invariant-space argument for the protected certificate also remains open. [Projective Čech class](GeometricRelativeGradientRow.lean) · [Marked and generic specializations](GeometricRelativeColumn.lean)

On a fixed affine cover, changing the coherent representative of a closed filtered graph cochain amounts to subtracting the total differential of a single Čech cochain of two-forms. Its other components retain filtration at least two. The same correction applies to the test edge, so their ordinary degree-seven cup can be computed from either choice of coherent representatives. [Graph edge correction](GeometricGraphCupEdge.lean) · [Native columns](GeometricMarkedColumnCup.lean)

Specialization on coherent Čech cohomology carries each of the 33 projective columns to the class of its coordinate formula on every preimage overlap. For a two-term finite free presentation, adjoining a representative as a column detects a nonzero cokernel class by a rank increase. If the marked and generic cokernel dimensions agree, specialization of matrix rank shows that the same representative is nonzero over the function field. Applying this calculation to the incidence family still requires a presentation computing the cohomology on both fibers and identifying the specialized section with the marked trace. [Coefficient change](GeometricRelativeRowSpecialization.lean) · [Marked cokernels](GeometricMarkedCokernel.lean)

For the first upper column, write \(a_{ij}\) for its ordered two-form edge and \(g_j=u_{jk}g_k\) for the incidence section rows in one affine coordinate chart. Lift the edge by the numerator \(dg_j\wedge a_{ij}\). In the last frame its Čech boundary is \(g_k\,d\log u_{jk}\wedge a_{ij}\). This identity uses the positive-divisor transition and keeps the time differential over the fixed sextic. On the principal open obtained by inverting both matrix pivots and both gradient denominators, the actual first-order incidence map carries this face to the one computed from the marked coordinates and transition unit. [Cartier faces](GeometricColumnCartierFaces.lean) · [Incidence equations and specialization](GeometricIncidenceCartierFaces.lean)

On each marked Jacobian patch the first-order surface admits a velocity of unit epsilon speed. All such velocities give the same contraction of three-forms to marked two-forms, compatibly with restriction to affine overlaps. For a principal curve quotient with a compatible normalized curve velocity, the contracted numerator has the form \(-d\bar g_j\wedge\beta_{ij}+\bar g_j z_{ij}\). Here \(\beta_{ij}\) restricts to the contraction of the native curve edge, and \(z_{ij}\) is regular on the marked patch. To apply the generic trace criterion one still needs a relative Čech representative on the projective coordinate cover and a proof that its specialization represents the signed marked class in \(H^2(\omega)\). [Marked contraction and residue lift](GeometricColumnCartierContraction.lean)

The nine homogeneous pivot opens give degree-zero equations \(g_p=(\sum_j t_j M_{p_1 j})/M_p\) and transition units \(u_{pq}=M_{p_1q_2}/M_p\). The rank-one minors give \(g_p=u_{pq}g_q\) and \(u_{pq}u_{qr}=u_{pr}\). Intersecting these opens with the sixteen projective gradient opens gives an ordered Čech cocycle for column zero on the incidence surface over the gradient locus. Its faces are \(d\log u_{jk}\wedge a_{ij}\). Rescaling each equation by a vertex unit \(v_i\) changes the cocycle by the boundary of the explicit edge \(d\log v_j\wedge a_{ij}\). Specialization on the quotient by all boundaries sends this class to the cocycle computed from the pulled-back units and column on the first-order surface. [Projective equations](GeometricProjectiveCartierTransitions.lean) · [Change of frame](GeometricCartierCechCup.lean) · [Moving faces](GeometricProjectiveColumnFaces.lean) · [Specialization](GeometricProjectiveCartierSpecialization.lean)

The refined opens cover the entire marked first-order surface \(S_\varepsilon\). Normalizing its ordered cocycle by an explicit coboundary gives a class in \(H^2(S_\varepsilon,\Omega^3_{S_\varepsilon/\mathbb C})\). A zero moving Čech class maps to zero there. The projective surface \(S_0\) used in the marked trace is its scheme-theoretic closed fiber, and the inclusions of the original divisor curve agree. [Derived realization](GeometricProjectiveCartierSheaf.lean) · [Full marked cover](GeometricProjectiveMarkedCartierCover.lean) · [Closed surface and curve](GeometricCartierMarkedSurfaceFiber.lean)

The fixed positive-divisor faces on \(S_0\) give \(+3\) times the marked cubic class in \(H^2(S_0,\omega_{S_0})\). On the common refinement of the projective and native covers, the signed marked pole has the negative reference faces as its boundary. Its residue equals the evaluated graph numerator on every overlap, and its connecting class is \(-3\) times the marked cubic class. [Marked face sign](GeometricMarkedCartierFaceSign.lean) · [Signed pole and graph residue](GeometricCartierCommonCover.lean)

For the actual moving pole, take an affine open of the thickening inside a projective triple and a native divisor frame on its closed inverse image. Contract each specialized numerator by a tangent of unit time velocity, then divide by the unit relating its terminal projective equation to the native frame. The resulting poles satisfy \(P_{12}-P_{02}+P_{01}=\iota(F)\), where \(F\) is the directly contracted face and \(\iota\) includes regular canonical forms in the pole sheaf. The frame derivative contributes to the face, and the three residues have alternating sum zero. [Time contraction](GeometricCartierAffineTime.lean) · [Contracted numerator](GeometricCartierContractedEdges.lean) · [Divided moving poles](GeometricCartierMovingPoles.lean)

The two chart indices on the common refinement vary independently. On some framed affine overlap the moving chart repeats. The actual divided pole has zero residue there, and the signed graph residue in the same quotient sheaf is nonzero. Changing the endpoints of the evaluated graph cochain contributes an explicit difference of vertex terms. The declaration `exists_affine_vertex_difference` uses the same affine overlap to witness two distinct restrictions of the proposed vertex sections. [Repeated-chart obstruction and change of endpoints](GeometricCartierCommonCover.lean) · [Vertex sections](GeometricCartierResidueComparison.lean)

For each of the 33 upper columns, its coherent class on the generic time fiber vanishes exactly when some nonzero time coefficient multiplies its original edge row into a Čech boundary. The proof identifies the actual map of sections on every intersection with localization and clears denominators in a primitive. Passing from the coefficient ring to its fraction field also preserves and reflects these boundaries. If the time-local cohomology module is finite and its marked fiber dimension is at most its generic fiber dimension, lifts of a marked basis form a basis over the local ring. Under these hypotheses, proving that the first-order specialized row for column zero has no primitive suffices for generic nonvanishing. The finiteness, dimension bound and compatibility with tangent contraction still require proofs for the incidence family. [Time localization](GeometricMarkedTimeCohomology.lean) · [Native columns](GeometricGenericTimeColumn.lean)

At the marked threefold, the actual projection pulls the projective gradient opens back to the pivots in the original trace calculation. On every compatible pair of subopens, the pullback of a homogeneous polynomial is its coefficient specialization followed by the shifted marked chart map. This includes the numerator and the partial derivatives in the denominators. On the marked seed curve the tangent-contracted edge row has no Čech primitive, since such a primitive would make its computed trace zero. [Marked charts and contracted row](GeometricMarkedProjectiveCharts.lean)

The same trace proves nonvanishing before contraction on the original first-order curve. On a finite Čech representative, pulling a sheaf class through the moving family and then to the seed composes the two coefficient maps on each overlap. A zero two-form class on the first-order curve would therefore have zero trace after contraction. In particular the pulled sheaf-valued row on that curve admits no Čech primitive. [First-order two-form class](GeometricMarkedGermClass.lean)

The sixteen marked opens are inverse images of the native gradient opens. On each overlap the specialized row can be evaluated in either coordinate frame. Pulling all five coordinates through the marked projective map gives the coordinates of the marked test, including the shifted coordinate of weight two. In the reversed ordering the normal-pair form changes sign. These identities identify the realized native row with the signed test cochain on the marked threefold. [Specialized edge formula](GeometricRelativeRowSpecialization.lean) · [Signed marked comparison](GeometricMarkedEdgeComparison.lean)

Pullback along the incidence projection and then along the first-order curve commutes with realization on the refined cover. A native Čech primitive on that curve would give a sheaf primitive for the signed test cochain, contradicting its nonzero tangent trace. Consequently the native row of column zero has no Čech primitive on the marked first-order curve. Its coherent pullback class on the total moving incidence family is also nonzero, since a zero class there would specialize to zero on the curve. [Realized pullback](GeometricNativeRowRealization.lean) · [Specialization on cohomology](GeometricFiberColumnPullback.lean) · [Nonvanishing of the native column](GeometricMarkedGermDetection.lean)

Inverting every coefficient that is nonzero at the marked point preserves the nonzero class. Indeed, if a coefficient times the column is a boundary, specialization carries the equation to the marked curve. A nonzero value of the coefficient would give a primitive there by division. Thus the annihilator of the column is contained in the kernel of evaluation at the marked point. [Coefficient localization](GeometricColumnLocalization.lean) · [Localization at the marked point](GeometricMarkedGermDetection.lean)

Lean 4.36 compiled and replayed the change of frame, the pullback of the specialized row, and the localization argument. The signed comparison and its application to the moving incidence family compiled with the archived Lean 4.33.1 incidence geometry. The remaining graph-cup implication must show that vanishing of the averaged cup on the generic product forces this class to vanish after localization at the marked point. The fixed third de Rham cohomology must also be proved finite of dimension at most 66. [Certificate entry](Solution.lean)

## The sign of the marked residues and the generic graph cup

Write \(M\) for the residue of the actual contracted moving pole and \(G\) for the signed graph residue. With the branch's conventions, the comparison on the marked fiber is \([M]=-[G]\). Below are the vertex sections and a paper argument for the generic cup implication in `hgeometry`. The generic argument uses fiber integration from Chapter 3D.7 and standard algebraic de Rham and coherent duality theorems. [`Solution.lean`](Solution.lean#L374) · [Fiber integration in the project book](../../docs/03d-hodge-loci.md#3d7-the-criterion-from-weight-one)

### The local calculation

Let \(\widetilde S\) be the first-order surface over \(\mathbb C[\epsilon]/(\epsilon^2)\), and \(\widetilde Z\subset\widetilde S\) the moving Cartier curve. Write \(S,Z\) for their closed fibers. Use the smooth marked curve supplied by the seed data. Locally let \(g\) cut out \(\widetilde Z\) and let \(g_0=g|_S\). For a two-form \(\alpha\) on \(\widetilde S\), let \(E(\alpha)\) be its pullback to \(\widetilde Z\), contracted in the unit time direction and restricted to \(Z\). Write \(J\) for the branch's adjunction map from one-forms on \(Z\) to \(\omega_S(Z)/\omega_S\). It sends \(\beta\) to the class of \(dg_0\wedge\widetilde\beta/g_0\), for a lift \(\widetilde\beta\) of \(\beta\). [`GeometricProjectiveColumnFaces.lean`](GeometricProjectiveColumnFaces.lean#L91) · [`GeometricLiteralMovingResidueAdjunction.lean`](GeometricLiteralMovingResidueAdjunction.lean#L125) · [`GeometricLiteralMovingResidueCurve.lean`](GeometricLiteralMovingResidueCurve.lean#L124)

On \(Z\) use \(d\epsilon,dg,dz\) as local generators of \(\Omega^1_{\widetilde S/\mathbb C}|_Z\), where \(z\) is a relative parameter on the smooth curve. Such a frame exists locally by smoothness of the pair. Write
\[
 \alpha|_Z=a\,d\epsilon\wedge dz+b\,dg\wedge dz+c\,d\epsilon\wedge dg
 \quad\text{in }\bigwedge^2(\Omega^1_{\widetilde S/\mathbb C}|_Z).
\]
Pullback to the first-order curve sets \(dg=0\), so \(E(\alpha)=a\,dz\). In the ambient exterior algebra, \(dg\wedge\alpha=-a\,d\epsilon\wedge dg\wedge dz\) along \(Z\). Contract with any velocity \(v\) with \(v(\epsilon)=1\) and reduce the remaining slots to \(S\). The result along \(Z\) is \(-a\,dg_0\wedge dz\). Restriction of the numerator to \(Z\) determines the simple pole modulo regular forms. Consequently
\[
 \left[\frac{\iota_v(dg\wedge\alpha)|_S}{g_0}\right]=-J(E(\alpha)).
\]
Both constructions take unit time speed. Replacing \(g\) by \(ug\) multiplies the numerator along \(Z\) and the denominator by the same unit. Thus this formula also computes the residue after the branch changes to its native divisor frame. Outside \(Z\) the residue quotient is zero. [`GeometricCartierAffineTime.lean`](GeometricCartierAffineTime.lean#L249) · [`GeometricLiteralAbelJacobiEvaluationNormalized.lean`](GeometricLiteralAbelJacobiEvaluationNormalized.lean#L34) · [`GeometricColumnCartierContraction.lean`](GeometricColumnCartierContraction.lean#L308) · [Divided pole on the curve](GeometricCartierPoleResidueLift.lean#L134)

### Vertex sections on the common cover

For a common vertex \(i\), denote its moving gradient vertex by \(u_i\), the coordinate chart underlying that gradient vertex by \(p_i\), and the native test chart at the other half of the vertex by \(c_i\). Equivalently one can index the moving gradient opens by the marked gradient vertices through `markedIndex`. The corresponding projective and marked opens agree on the first-order curve. On the closed curve over vertex \(i\), both test charts \(c_i,p_i\) are therefore available. [`GeometricProjectiveMarkedCartierCover.lean`](GeometricProjectiveMarkedCartierCover.lean#L32) · [`GeometricMarkedGermComparison.lean`](GeometricMarkedGermComparison.lean#L19) · [`GeometricLiteralThreefoldCurveEvaluationRefinement.lean`](GeometricLiteralThreefoldCurveEvaluationRefinement.lean#L37)

There is one map of the **first-order** curve to the ambient coefficient threefold in this computation. The route through \(\widetilde S\) composes `firstOrderCurveToOriginalCurve`, `originalToAmbient` and the inverse native isomorphism. The marked evaluation gives the same composite by the projection identity for the first-order time family. Thus a pulled-back projective two-form and its marked gradient expression have the same time coefficient. This identification uses the map on the thickening, where the derivative is taken. [`GeometricFirstOrderCurve.lean`](GeometricFirstOrderCurve.lean#L53) · [`GeometricLiteralIncidenceCylinderMap.lean`](GeometricLiteralIncidenceCylinderMap.lean#L49) · [`GeometricRelativeColumn.lean`](GeometricRelativeColumn.lean#L148) · [`GeometricRelativeColumn.lean`](GeometricRelativeColumn.lean#L190) · [`GeometricMarkedEdgeComparison.lean`](GeometricMarkedEdgeComparison.lean#L272)

Let \(e_{ab}\) be the evaluated native test edge in charts \(a,b\). Let \(L_i\) be the time evaluation of the pullback of `localGauge` at \(u_i\), a one-form on the curve over vertex \(i\). The projective gauge identity, pulled back and evaluated, makes the time coefficient of the projective edge \(e_{p_i p_j}+L_j-L_i\). Changing the endpoints of the signed graph edge gives \(e_{p_i p_j}+e_{c_i p_i}-e_{c_j p_j}\). All terms below are restricted from their indicated opens. The local residue formula and the branch's positive adjunction of the graph coefficient now give
\[
 \begin{aligned}
 M_{ij}&=-J(e_{p_i p_j}+L_j-L_i),\\
 G_{ij}&=\phantom{-}J(e_{p_i p_j}+e_{c_i p_i}-e_{c_j p_j}),\\
 b_i&=J(L_i+e_{c_i p_i}),\\
 M_{ij}+G_{ij}&=b_i|_{ij}-b_j|_{ij}.
 \end{aligned}
\]
The right side defines compatible sections on all subopens, so the affine moving residues glue and this is an identity in the quotient sheaf. For equal moving vertices the \(L\) terms agree and the two endpoint terms account for the reported nonzero graph edge. [`GeometricMarkedProjectiveTest.lean`](GeometricMarkedProjectiveTest.lean#L174) · [`GeometricMarkedColumnSpread.lean`](GeometricMarkedColumnSpread.lean#L251) · [Vertex primitive](GeometricCartierNativeResidueVertices.lean#L32) · [Signed coboundary](GeometricCartierGraphResidue.lean#L132)

It follows that \(\partial[M]=-\partial[G]=+\mathrm{positiveFaceClass}\). This class has nonzero complex trace. In particular \([M]\ne[G]\), since equality together with the displayed formula would force twice that trace to vanish. [Connecting class](GeometricCartierCommonCover.lean#L307) · [`GeometricMarkedCartierFaceSign.lean`](GeometricMarkedCartierFaceSign.lean#L39)

### A proper trace detecting the generic cup

**The differential that spreads.** Let \(A\) be the monic coefficient base, \(K\) its function field, and \(B\to A\) the integral affine time neighborhood through the marked point \(b\) supplied by `SeedCompatible`. It is smooth of relative dimension one. The dense test open \(D\) of the proper generic parameter curve \(C\) is also a dense open of \(B_K\). Write \(p:\mathcal Z\to B\) for the smooth proper incidence family of curves and \(q\) for its map to the family of threefolds. The relative column-zero edge defines a class \(\alpha\) after pullback in \(H^1(\mathcal Z,\Omega^2_{\mathcal Z/A})\). One can shrink to the smooth coefficient locus containing the marked member. The sixteen gradient charts then cover, and their edge cocycle and the rule for base change give this class on the indicated neighborhood. [`GeometricMarkedProjectionSurvives.lean`](GeometricMarkedProjectionSurvives.lean#L129) · [`GeometricRelativeColumn.lean`](GeometricRelativeColumn.lean#L80) · [Time family and coherent edge](solution.md#from-the-marked-tangent-to-the-generic-surface)

Taking determinants of the smooth cotangent sequence gives \(\Omega^2_{\mathcal Z/A}=p^*\Omega^1_{B/A}\otimes\omega_{\mathcal Z/B}\), with time first. Apply Leray on the affine base, the projection formula, and the relative Serre trace. This produces a regular section
\[
 \lambda=(1\otimes\operatorname{Tr}_p)(\alpha)
       \ \in\ \Gamma(B,\Omega^1_{B/A}).
\]
Formation of the relative trace for a smooth proper curve commutes with base change. Evaluating \(\lambda_b\) on the marked tangent \(v\) therefore gives the Serre trace on \(Z\) of the same evaluated column used above. In local coordinates \(du\wedge dz\) goes to \(v(u)\,dz\). The projective gauge and endpoint changes contribute coboundaries to this evaluation. [`GeometricRelativeColumn.lean`](GeometricRelativeColumn.lean#L181) · [`GeometricMarkedProjectiveTrace.lean`](GeometricMarkedProjectiveTrace.lean#L29)

Let \(L=\operatorname{Frac}(B)\). Lean proves that first cohomology of the coefficient-relative Čech row on the generic time fibre is the localization of the same row on the time chart. A generic boundary therefore has a class killed by a nonzero element of \(B\). For any \(B\)-linear trace into \(\Omega^1_{B/A}\), smoothness makes the target torsion-free. The trace extends uniquely to an \(L\)-linear map with values in \(\Omega^1_{L/A}\). If a marked tangent evaluates the original trace to a nonzero scalar, its value on the pulled-back class remains nonzero in \(\Omega^1_{L/K}\) over the coefficient function field \(K\). Constructing the geometric trace and identifying its evaluation on this column remain the relative duality steps. [`GeometricMarkedTimeCohomology.lean`](GeometricMarkedTimeCohomology.lean#L436)

**Comparison of trace normalizations.** The branch's `differentialTrace` is the composite of \(J\), the Cartier connecting map, and `algebraicTrace` on \(H^2(S,\omega_S)\). For smooth \(Z\subset S\), adjunction identifies this connecting map with the dual under Serre duality of \(H^0(S,\mathcal O_S)\to H^0(Z,\mathcal O_Z)\). Indeed the canonical residue sequence is the dual of the Cartier ideal sequence, with the quotient identified by \(dg_0\) first. Pairing with \(1_S\) pairs with \(1_Z\) after restriction. The branch's surface trace is a linear isomorphism from the one-dimensional \(H^2(S,\omega_S)\), so it differs from the Serre trace by a nonzero scalar. This proves \(\lambda_b(v)\ne0\) from the branch's nonzero marked trace. The unit \(1_Z\) restricts to one on every component, so the comparison includes the full sum even for a disconnected fiber. Since \(B\) is integral and \(\Omega^1_{B/A}\) is a line bundle, \(\lambda\) is nonzero at the generic point of \(B\), hence on \(D\). [`GeometricLiteralMovingCurveDifferential.lean`](GeometricLiteralMovingCurveDifferential.lean#L58) · [`GeometricLiteralCotangentTrace.lean`](GeometricLiteralCotangentTrace.lean#L72) · [`GeometricMarkedColumnSpread.lean`](GeometricMarkedColumnSpread.lean#L288)

**Comparison with the chosen graph.** Put \(T=T_K\) and let \(\eta=\mathtt{upperClass}\,0\in F^2H^3_{\rm dR}(T/K)\). Its two-form edge on the generic coefficient fiber is the specialization of the relative column used for \(\lambda\). Over \(D\) the graph is the entire smooth incidence family \(\mathcal Z_D\subset D\times T\). In degree four its supported fundamental class is represented on a regular equation chart by the double boundary of \(df/f\wedge dh/h\) for the two local equations \(f,h\). Its iterated residue is one, with the common boundary sign fixed by convention. In coordinates given by the two defining equations, this is the product of the two one-equation fundamental classes. The branch imposes this local class on every such chart of the smooth open. The boundary of the graph closure has dimension at most one in the smooth fourfold \(C\times T\). The uniqueness of the normalized extension therefore identifies the branch's \(\xi\) with the ordinary class of the graph closure, up to the same overall convention. This fixes the multiplicity on every component. [`GeometricMarkedColumnSpread.lean`](GeometricMarkedColumnSpread.lean#L192) · [`GeometricSmoothSurfaceGysin.lean`](GeometricSmoothSurfaceGysin.lean#L112) · [`GeometricMarkedFundamentalClass.lean`](GeometricMarkedFundamentalClass.lean#L850) · [`GeometricMarkedFundamentalClass.lean`](GeometricMarkedFundamentalClass.lean#L1280) · [`GeometricMarkedFundamentalClass.lean`](GeometricMarkedFundamentalClass.lean#L1393)

Proper fiber integration now gives
\[
 \theta=(\operatorname{pr}_C)_*(\xi\smile\operatorname{pr}_T^*\eta)
       \ \in\ F^1H^1_{\rm dR}(C/K)=H^0(C,\Omega^1_{C/K}).
\]
Its restriction **as a regular one-form** to \(D\) is \(\pm\lambda|_D\). To see this, resolve the graph closure in characteristic zero, preserving its smooth open \(\mathcal Z_D\). By the projection formula its action is pullback to the resolution followed by proper pushforward to \(C\). On \(D\) the pushforward on the two-form Hodge edge is the determinant map followed by the relative Serre trace used to define \(\lambda\). The vertex three-forms pull back to zero on the smooth surface. This is the fiber-integration calculation of Chapter 3D.7 applied to the whole graph. It identifies the differentials themselves on \(D\), where regular one-forms can be exact in ordinary de Rham cohomology. On the smooth proper \(C\), the regular one-form injects into ordinary \(H^1_{\rm dR}\). Consequently \(\theta\ne0\) there. [Fiber integration](../../docs/03d-hodge-loci.md#3d7-the-criterion-from-weight-one) · [`GeometricIntrinsicOrdinaryComparison.lean`](GeometricIntrinsicOrdinaryComparison.lean#L393) · [`GeometricCechRegularOneForms.lean`](GeometricCechRegularOneForms.lean)

Choose `tr` in `hgeometry` to be the proper de Rham trace \(H^6_{\rm dR}(T/K)\to K\). It is invariant under the spatial automorphism because the structure morphism composed with that automorphism is the same structure morphism and the automorphism has degree one. Thus composing it with the order-three average leaves its value unchanged. Under Künneth, proper pushforward by \(\operatorname{pr}_C\) applies this trace to the \((1,6)\) component. This identifies the exact cup coefficient in the antecedent of the Lean implication with \(\theta\). Its nonvanishing proves the implication to `atSeed = 0` by contradiction. [`KunnethPushforward.lean`](../../formal/lean/HodgeComputer/Constructions/CechDeRham/KunnethPushforward.lean#L797) · [`GeometricSupportedUpperRank.lean`](GeometricSupportedUpperRank.lean#L163) · [`Solution.lean`](Solution.lean#L376)

On vertex \(i\), let \(q_i\) be the time evaluation of its moving gradient gauge and \(p_i\) the evaluated transition from its native chart to that gradient vertex’s coordinate chart. The proposed section is \(b_i=J(q_i+p_i)\), where \(J\) is marked-curve adjunction. Write \(e_{ij}\) for the evaluated edge between the two coordinate charts. With all sections restricted to the overlap, the two expressions are
\[
 M_{ij}=-J(e_{ij}+q_j-q_i),\qquad G_{ij}=J(e_{ij}+p_i-p_j).
\]
Additivity of \(J\) cancels \(e_{ij}\) and gives \(M_{ij}+G_{ij}=b_i-b_j\).

Lean 4.36 and independent kernel replay check the two vertex one-forms on the original common cover. The endpoint transition gives the change of native charts on every ordered overlap. The evaluated projective edge differs from the coordinate edge by the restriction of \(q_j-q_i\). Applying the marked curve's adjunction map to both one-forms gives the residue zero-cochain \(u_i=-J(q_i+p_i)\). The theorem `evaluated_native_coboundary` proves \(M_{\rm eval}+G_{\rm native}=\delta u\) in the actual Cartier residue quotient. Here \(M_{\rm eval}\) is the negative adjunction of the evaluated projective edge and \(G_{\rm native}\) is the adjunction of the signed native test edge. When the moving chart repeats, `poleOn_add_native_same_chart` proves the formula for the original divided pole even when the native endpoints differ. [Endpoint transitions](GeometricCartierEndpointSections.lean) · [Marked vertex one-forms](GeometricCartierMarkedVertices.lean) · [Residue zero-cochain and coboundary](GeometricCartierNativeResidueVertices.lean)

On a framed affine overlap, `exists_evaluated_coefficient` gives a single surface one-form whose pullback is the time evaluation on the marked curve. Wedging the negative differential of the terminal equation with that one-form recovers the moving numerator modulo the equation. The four chart evaluations agree on their intersections. The theorem `fixed_projective_column` identifies the marked projective representative with the normalized sextic column, including the sign on reversed edges. On every framed affine overlap, `poleOn_evaluated_edge` identifies the residue of the original divided moving pole with the negative adjunction of the moving two-form’s time evaluation. The calculation includes the unit relating the two Cartier equations. Lean has also replayed the terminal boundary, the pole’s vanishing on repeated moving charts, and the theorem that tests a residue cochain identity on affine lifts of every ordered pair. [Moving coefficient](GeometricCartierCurveEvaluation.lean) · [Marked projective column](GeometricMarkedNativeColumn.lean) · [Residue of the divided pole](GeometricCartierPoleResidueLift.lean) · [Affine descent](GeometricCartierAffineEdgeDescent.lean)

On the dual-number overlap, `sexticEdge_time` evaluates the original sextic-relative two-form at the marked moving point. The theorem `movingCoefficient_eq` identifies its ambient curve coefficient with the native coefficient, and `edge_coefficient` projects it to contraction by the normalized curve velocity. On the fixed threefold, `fixed_projective_cochain` identifies the full ordered projective cochain with the native fiber column. On the marked curve, `numerator_cochain_eq` identifies the cochain of the original graph numerator with the native test on all twelve chart opens, including reversed and repeated indices. [Time specialization](GeometricMarkedTimeEdge.lean) · [Graph coefficient](GeometricMarkedGraphCoefficient.lean) · [Marked column](GeometricMarkedNativeColumn.lean) · [Graph cochain](GeometricMarkedGraphCochain.lean)

The theorem `signedResidue_coboundary` proves \(M+G=\delta u\) for the original signed graph numerator in the marked surface residue quotient. On every common subopen, `evaluatedProjective_add_graph` computes the sum as \(u_j|_{ij}-u_i|_{ij}\). The signed graph is closed because the evaluated native test is a cocycle. The theorem `movingResidue_class_eq_neg_graph` then gives \([M]=-[G]\) in first sheaf cohomology. All three comparisons passed Lean 4.36 kernel replay. [Signed comparison](GeometricCartierGraphResidue.lean) · [Marked cohomology classes](GeometricCartierResidueClasses.lean)

The signed graph class is the image of the tangent-evaluated projective column on the marked curve. More precisely, push the curve class along its closed embedding, then apply the Cartier residue map on the marked surface. Lean identifies the resulting class with \([G]\) by refining the curve cocycle to the preimages of the surface opens. Thus the divided moving poles represent the negative of this same adjunction image. This equality takes place in the marked surface's first sheaf cohomology. [`GeometricCartierResidueClasses.lean`](GeometricCartierResidueClasses.lean#L113)

On every framed affine overlap, `evaluated_affine_eq_projective` identifies the time evaluation of the original moving two-form with the restriction of the marked projective edge. The theorem `poleOn_add_graph` therefore gives the same vertex difference for the quotient of the actual divided pole and the signed graph numerator, for every ordered pair. The theorems `movingResidue_on_affine` and `movingResidue_unique` characterize the global moving cochain by those affine residues. [Time evaluation before adjunction](GeometricCartierAffineResidueComparison.lean) · [Divided poles and the signed graph](GeometricCartierResidueEdges.lean)

The generic cup argument still needs the identifications of relative duality, filtered proper pushforward and the normalized supported class with the branch's cohomology constructions. The generic implication uses the relative trace independently of the marked residue comparison. The fixed-space dimension bound remains a separate obligation. This uses the moving-curve argument of Voisin, the fiber-integration formulation of `benediamond` and collaborators, and the branch computations prepared for `fqlx`, as credited in the [proposal](solution.md#attribution). This note was prepared with OpenAI Codex assistance.

## Verification status

The current entry constructs the ordinary image of the specified graph, chooses the smaller common native patch, and reduces the goal to the invariant frame and a nonzero curve-valued cup pairing. The abstract averaging argument and its use in this reduction passed independent Lean 4.36 kernel replay. The equation-chart restriction and the generic spatial automorphism also compiled against the Lean 4.33.1 native geometry. The full imports of the protected certificate have yet to pass Lean 4.36 verification. [Certificate entry](Solution.lean) · [Ordinary comparison](GeometricIntrinsicOrdinaryComparison.lean) · [Orbit argument](GeometricSupportedUpperRank.lean)

The marked numerator calculation, the support-to-function-field implication, and the extraction of a supported threefold class from a nonzero curve-valued pairing compiled with the pinned Lean 4.36 toolchain and passed independent `leanchecker` replay. The axiom reports for these theorems list only `propext`, `Classical.choice`, and `Quot.sound`. [Numerator](GeometricMarkedDoublePole.lean) · [Affine implication](GeometricMarkedChartSupport.lean) · [Pairing](SupportedFrame.lean)

A separate Lean 4.36 kernel replay used the actual two lists of 33 labels, the normal residue recurrence, and the finite sum on the right side of `genericFrameRealization_eq_sum`. For that sum, the first upper unit vector belongs to the kernel exactly when the displayed three-form is a rational boundary. Connecting this check to the named realization requires its full proposal import graph. [Residue realization](GeometricWeightedPoleThree.lean)

On the chart overlaps, the differential of the double-pole edge is the difference of its two vertex forms. The resulting finite-cover construction gives a global class when supplied with compatible forms on the threefold. Both modules also passed Lean 4.36 compilation and replay. [Overlap differential](GeometricHomogeneousDoublePolePair.lean) · [Finite-cover construction](GeometricDoublePoleCech.lean)

`GeometricNormalPolePrimitive` and `GeometricCechRegularOneForms` previously passed compilation and kernel replay. The exact triple-pole replacement declaration was also compiled and replayed in isolation.

The full polynomial all-pole module, the Fermat pole reduction, and the universal Jacobian frame now compile with their actual pinned Lean 4.36 proposal dependencies and pass independent kernel replay. The resulting unique coordinates apply to polynomial pole symbols. The native-residue corollaries in `GeometricWeightedPoleThree` still await their full import build and the protected certificate has not passed replay. The admission in `Submission.genericFrameKernel_ne_bot` remains, so this is still an incomplete proof.

## Attribution

The geometric argument comes from `benediamond` and collaborators. It draws on Claire Voisin’s moving-cycle strategy, Griffiths’ residue and Abel–Jacobi formulas, Dolgachev’s weighted residues, Aoki–Shioda-type cycles studied by Braun, Fortin, Lopez Garcia and Villaflor Loyola, and Grothendieck’s affine de Rham comparison. [Chapter 3D](../../docs/03d-hodge-loci.md) · [Instance discussion](https://github.com/hodge-computer/sextics/discussions/61)

The chart formalization draws on prior work by `hodgepodgeconjecture`, `DiamondJM`, `fqlx`, and the Hodge Computer collaborators. The finite-cover Čech–de Rham library was contributed by `benediamond` with the four-plus-two residual solve. This draft was prepared for `fqlx` with OpenAI ChatGPT assistance. [Earlier chart construction](../two-ternary-dense-two-odd-hessian-d48/solution.md) · [Four-plus-two residual solve](../four-plus-two-residual/solution.md)


## Native generic cotangent comparisons and Jacobian generators

The December 9 continuation retains the original protected equation and source.
The admission in `hgeometry` remains open. The following are development
results; they do not establish the complete certificate or the required bound
on the actual fixed third cohomology.

The original generic threefold has ordinary relative cotangent frames over
its structural coefficient field. The actual conormal presentation is exact
and surjective on genuine principal chart subopens. The positive normal map
is surjective under its original chart-gradient unit-ideal hypothesis. Its
kernel acts on ordinary cotangent forms, and the resulting dual map is
surjective on localized chart sections with kernel exactly the original
radial image. [Ordinary frames](NativeRelativeCotangentFrames.lean) ·
[Conormal exactness](NativeRelativeConormalExact.lean) ·
[Positive normal map](NativePositiveNormalExact.lean) ·
[Cotangent dual](NativePositiveCotangentDual.lean)

The original oriented canonical volume has its actual overlap identity.
Contraction is independent of the anchor and respects restrictions with
different source and target anchors. These statements retain the original
section maps, volume normalization, and ordinary relative-form carrier.
[Volume overlap](GenericCanonicalVolumeOverlap.lean) ·
[Contraction and face restrictions](NativeCanonicalContractionFaces.lean)

Let \(w_j\) be the weight of the j-th coordinate and let \(P\) be homogeneous
of weight \(w_j\). The original normal morphism satisfies, on every open,
\[
N(e_j s_P)=s_{P\,\partial_jF}.
\]
The companion negative identity is an equality of the original sheaf
morphisms
\[
m_{P\,\partial_jF}=m_P\circ c_j:
\mathcal O(-6)\longrightarrow\mathcal O,
\qquad
c_j:\mathcal O(-6)\longrightarrow\mathcal O(-w_j).
\]
Both hold over any commutative coefficient ring, with no additional
smoothness, trace, pairing, or cohomological premise. The first identifies
the actual positive normal generators; the second provides the matching
multiplication identity before a trace is applied.
[Homogeneous normal generators](NativePositiveHomogeneousNormal.lean) ·
[Negative gradient adjointness](NativeNegativeGradientAdjointness.lean)

The full ordered two-open Cech first cohomology, retaining repeated indices,
is identified with the cokernel of the original signed restriction map.
This comparison still needs the retained curve's actual coefficient modules
and specialization maps before it can serve the graph-cup trace argument.
[Ordered cokernel](OrderedTwoOpenCokernel.lean) ·
[First cohomology comparison](OrderedTwoOpenHOne.lean)

### Verification and remaining obligations

Twenty-five supporting modules received exact-source independent kernel
replay during this continuation with pinned Lean 4.36. The principal new
identities have only `propext`, `Classical.choice`, and `Quot.sound` as axioms.
The native cotangent dependency graph was reduced from 244 to 58 local
modules by extracting original pure declarations under their existing public
names. These bounded development checks are separate from protected proposal
acceptance. Other newly preserved modules include earlier checked support
and explicitly uncompiled drafts.

The actual ordered two-form assembly, the positive normal connecting map,
and the H1 surjection have now passed bounded elaboration and independent
kernel replay. The original homogeneous-polynomial section map is linear
for the structural coefficient field, is surjective onto H1 of ordinary
two-forms, and kills every original homogeneous product P times a partial
derivative of F. The actual negative connecting map is checked and injective.
[Polynomial class map](NativeCanonicalPolynomialLinear.lean) ·
[Conormal injection](NativeConormalCechInjection.lean) ·
[Global sections](NativeModuleGlobalSections.lean)

The original diagonal automorphism has been checked on actual projective
fractions, all four normalized affine equations, and all four actual residue
volumes. Its volume character is the square of the original cube root.
The original structure trace has the complementary character. The actual
scheme-isomorphism pullbacks give an equivalence of the literal fixed
kernels. These are calculations on the original scheme and section maps.
[All-chart volume action](NativeAllChartVolumeAction.lean) ·
[Structure-trace action](NativeStructureTraceAction.lean) ·
[Fixed-kernel transport](SchemeIsoFixedDeRham.lean)

### The fixed-space argument

Write S for the weighted polynomial ring in the original five coordinates,
with weights (1,1,1,1,2). Write z for the original primitive cube root; the
five coordinate characters are (z squared,z squared,z,1,1). The original
character-one degree-six polynomial subspace has 42 monomials. At the
Fermat specialization its nine nonstandard monomials are the five products
x0^5*x3, x1^5*x3, x2^5*x0, x2^5*x1, x3^5*x2 and the four products of w^2
with x0^2, x0*x1, x1^2, x2*x3. The remaining 33 are precisely the degree-six,
character-one monomials with each linear exponent at most four and the
weight-two exponent at most one. The original generic frame determinant
is a unit over the original generic coefficient field. Consequently every
class annihilating the original Jacobian products is spanned, or detected
dually, by these same 33 standard monomials.
[Original frame](GenericJacobianFrame.lean) ·
[Generic-field certificate](NativeGenericJacobianFrameImage.lean)

The positive normal sequence maps actual degree-six sections onto H1 of
the tangent sheaf, then contraction with the original oriented residue maps
them onto H1 of ordinary two-forms. Since the residue has character z squared,
the fixed target is reached from character-one source polynomials by the
order-three averaging projector. The original Jacobian products vanish.
The corresponding linear-algebra conclusion is checked without assuming a
fixed-space dimension. [Twisted fixed image](GenericFixedPolynomialImage.lean)

On the negative side the actual conormal boundary injects H2 of ordinary
one-forms into the original top quotient for the negative-sixth twist.
Multiplication and the original structure trace pair it with degree-six
polynomial sections. Trace separation is reduced to the original Laurent
coefficient calculation, rather than assumed as an abstract duality theorem.
The actual trace character forces a fixed class to be detected already by
character-one polynomials. The original gradient products pair to zero.
The resulting dual bound is again 33.
[Character restriction](GenericCharacterDualRestriction.lean) ·
[Negative assembly draft](NativeNegativeFixedBound.lean)

For the two end columns, the actual structure trace detects H3 of the
structure sheaf and has nontrivial character z; the actual canonical residue
generates H0 of ordinary three-forms and has nontrivial character z squared.
Thus their fixed spaces vanish. Exactness of taking order-three invariants
in characteristic zero and the original filtered Cech--de Rham dimension
bound combine the four estimates (0,33,33,0) into 66. No Hodge-to-de Rham
degeneration theorem or change of the generic base field is used.
[Top-form generation](NativeTopFormGlobalSections.lean) ·
[Four-column assembly draft](NativeFixedWeightedH3.lean)

The complete assembly, including the exact original generic fixed-kernel
statement, is still under development checking. In particular, direct
annotations comparing a geometric column with the original public column
map have reached bounded elaboration memory/time limits; a generic carrier
conversion is being checked to resolve that repeated issue. The conditional
and source-only endpoint files must not be read as an accepted certificate.
The retained incidence family's graph-cup trace comparison remains a separate
obligation, and the original protected admission in Solution.lean is unchanged.

This continuation was prepared for `fqlx` with OpenAI ChatGPT assistance.
It retains the original mathematical attribution and public declarations.

Publication also normalizes blank-line formatting. The development archive
retains the exact source hashes and replay logs from before that formatting;
no proof tokens are changed by the whitespace cleanup.

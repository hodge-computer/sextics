# Formalizing the Klein certificate

These Lean modules accompany the [matrix proof](../dihedral/algebraic.tex) at [PR 311, revision 38efcbdd](https://github.com/fqlx/sextics/tree/38efcbdd86a7f417d4b1ee2805eb40716d72177c). Prepared with OpenAI Codex.

The goal is the existential [`HasCertificate`](../../../../formal/lean/HodgeComputer/Verify.lean) proposition. As in [the final theorem for cycle-q2](../../../../data/cycle-q2/Solution.lean), the proof can establish it without computing the coefficients of a polynomial tuple. The modules here prove intermediate theorems. The protected target remains open in Lean.

## Main results

**[KleinDiscriminant.square](KleinDiscriminant.lean) verifies the squared Jacobian in the six original variables.** It uses the integral forms $a,b,c,U,V$ scaled by 14 from the [paper](../dihedral/lift.tex). In the expression evaluator the first two inputs are the root $h$ and the last spatial coordinate $z_5$, followed by $z_0,\ldots,z_4$. The theorem assumes the cubic equation for $h$, the values of the six derivations on these inputs, and nonvanishing of $z_5,c,b-a$ in the ambient field.

### Factoring the determinant check

Let $T$ be the symmetric matrix in [KleinAngular](KleinAngular.lean), $m=Y^{\mathsf T}TX$ and $\omega$ the derivative of $F$ in direction $(TX,-TY)$. The intermediate coordinates $(F,a,b,U,V,14Q)$ have determinant $-4\cdot14^3 c m\omega$. Expanding along the first row reduces this assertion to six homogeneous degree-five identities. Differentiating $ab=c^2$ gives the change to the pencil, with determinant $-8/(14^4 c)$. Hence the final Jacobian determinant is $16m\omega/7$.

Writing $d,P,E$ in the normalization of the paper, the remaining identities are

$$
m^2=28d,\qquad 7\big((256F-P)^2+E\big)=1024\omega^2.
$$

These checks have degrees four and twelve. All of them use the [shared Kronecker checker](../../../../formal/lean/HodgeComputer/Constructions/PolynomialEncoding/KroneckerCheck.lean) after cubic reduction and dehomogenization. For degree twelve the kernel interpolates one variable at $0,\ldots,12$ and uses positional encoding in the remaining four. Lean checks the degree and coefficient bounds and proves that these tests suffice over any characteristic-zero field satisfying the input conditions.

**[`KleinLift.of_chart`](KleinLift.lean) proves a conditional six-variable certificate theorem.** It concludes `HodgeComputer.HasCertificate F 1 A` from hypotheses on the sextic, the coordinate chart, and the branch polynomials. It supplies the rational vector field and clears it in the local ring of the prime sextic. The chart hypotheses still have to be checked for the protected instance.

For the chart $U=(F,\lambda,x,y,u,v)$ let $J$ be its Jacobian determinant. The proof uses $J^2=H+Fr$ and $Ar+2G=Fs$, where

$$
r=d(65536F-512P),\qquad s=65536dT^3,\qquad A=T^3,\qquad G=256dT^3P.
$$

Write $V=(A,0,w)$ in these coordinates and let $b$ be its inverse Jacobian pullback. The [Piola formula](../../../../formal/lean/HodgeComputer/Constructions/ResidueCalculus/Piola.lean) and the octic equation give

$$
2J^2\operatorname{div}_z b=F\left(2r\operatorname{div}_U V - V(r) -s\right).
$$

When the chart, the inverse determinant and the base field image are regular at the prime $(F)$, the quotient by $F$ is regular there. Clearing denominators in this local ring produces a denominator coprime to $F$. The shared normalization theorem then gives the certificate.

**[`KleinOctic.first`](KleinOctic.lean) proves the four-variable equation needed for the Klein sextic.** Let $k$ be any characteristic-zero field, $H$ any nonzero even octic and $G$ any odd octic in four variables. The sign is for simultaneous negation of the last two variables. Lean constructs an existence proof for a rational vector field $w$ over $k$ satisfying

$$
\operatorname{div} w-\frac{w(H)}{2H}=-\frac{G}{H}.
$$

[`KleinOctic.divergence`](KleinOctic.lean) treats all pole orders $j$ and odd numerators of degree $8j$. The results include singular octics. They impose no degree condition on the components of $w$. The [shared normalization theorem](../../../../formal/lean/HodgeComputer/Constructions/ResidueCalculus/HomogeneousCertificate.lean) allows this flexibility when proving the existential certificate.

### Specialization through a pole

For each numerator monomial, clear the spatial and parameter denominators over the rationals. Choose a line from the desired coefficients at $s=0$ to a point where one coefficient of the common denominator is nonzero. This gives a solution along the line. The denominator may vanish at $s=0$.

Write $H_s$ for the octic on the line and $T_d=d-d(H_s)/(2H_s)$ for the twisted derivative. Multiply the solution by $s^m$ to make every component regular at zero. Its right hand side is now $s^m y$, with $y$ regular there. The spatial operators commute with $T_{\partial_s}$, and for $m>0$ we have

$$
T_{\partial_s}(s^m y)=s^{m-1}\bigl(m y+s T_{\partial_s}y\bigr).
$$

Since $H_0$ is nonzero, applying this derivative preserves regularity. After $m$ steps the right side has value $m! y(0)$. Evaluate the components at zero and divide by $m!$. This proves the specialization used on page 3 without a Laurent series construction. Linearity then gives every odd numerator.

### Generic theorem

**[`KleinUniversal.divergence`](KleinUniversal.lean) proves the twisted divergence equation over the generic parameter field.** Write $H$ for the generic even octic and let $P$ be any odd homogeneous polynomial of degree $8j$ over that field. For every natural number $j$, Lean proves that a rational vector field $w$ exists with

$$
\operatorname{div} w-\frac{w(H)}{2H}=-\frac{P}{H^j}.
$$

This theorem has no hypotheses about a presentation, a relation, or the rank of a matrix. The specialization argument above applies to its rational witnesses even if they have poles in the parameters.

### How the first relation spreads

The Lean proof uses the following variant of pages 8–9. Order the frame by the base-seven number of the exponent tuple, with the first exponent least significant. A pivot is the first nonzero position of some rational relation at the Fermat point. If position $b$ is missing, there is a rational functional killing every relation, with last nonzero entry at $b$. Indeed on the space of relations the $b$-coordinate must factor through the preceding coordinates. Extend that linear map to the ambient space and subtract it from the $b$-coordinate.

Suppose $a$ is a pivot and $b=a+e$ belongs to the other level. Lift a relation starting at $a$ to a polynomial relation. Apply the connection in direction $e$ exactly $p$ times and evaluate at the Fermat point. Pair this rational relation with the functional ending at $b$. The scalar result is zero. For a sufficiently large prime $p$ congruent to one modulo eight, the same pairing modulo $p$ has exactly one nonzero term. Differentiation of the coefficient and exponent translation commute, so the $p$-th power of their difference is the difference of their $p$-th powers. The derivative term vanishes above the degree of the coefficients. The translation sends $a$ to $b$ with nonzero weight, and all later positions vanish or land after $b$. Only the fixed coefficient polynomials, the functional and the pivot entry constrain the prime.

This contradiction makes $b$ a pivot. Primes congruent to seven give the reverse implication. Every low vertex lies below a high one whose four entries are at least three. The low vertex $(1,2,2,3)$ therefore connects to all those high vertices. By complementation every high vertex has a low neighbor. Connectivity and one nonzero relation now give every pivot over the rationals, so the space is full. This argument avoids comparing ranks across primes.

### Intermediate theorems

**[`KleinValue.ne_bot`](KleinValue.lean) proves that the space of polynomial relations has a nonzero value at the Fermat point.** [`KleinKernel.nonzero`](KleinKernel.lean) first gives a nonzero polynomial relation among the reduced monomials. Its coefficients might all vanish at the chosen point. [`KleinJets.moments_mem`](KleinJets.lean) proves that any sequence of parameter derivatives with the connection correction still gives a value in the same space after Fermat reduction. Choose a shortest sequence detecting a nonzero coefficient. Each exponent shift uses fewer coefficient derivatives and hence contributes zero. This gives a direct argument for the nonzero specialization used on page 8.

**[`KleinKernel.numerator`](KleinKernel.lean) reduces rational exactness to full span at this point.** If the space of values is full, each frame vector lifts to a polynomial relation. The matrix of the lifts has determinant one at the special point, hence is invertible over the generic field. Homogeneous reduction gives the result for every odd numerator of degree $8j$ at pole $j$.

**[`KleinSeed.first_relation`](KleinSeed.lean) proves the first rational divergence relation for the generic even octic.** This theorem needs only the characteristic-zero rational function fields for the parameters and the spatial coordinates. The octic has 85 independent coefficients centered at the Fermat point $\frac18\sum_i x_i^8$. There are also 18 independent parameters that do not occur in the octic. Using all 104 presentation coefficients and adjoining 18 of them to the base leaves transcendence degree one. The proof chooses the 18 so that the remaining variation is outside the skew boundaries. This replaces the choice of a fixed affine slice in the paper.

**[`KleinNonexact.trace_nonexact`](KleinNonexact.lean) proves the trace lemma on page 6.** For a finitely generated field extension of transcendence degree at most one in characteristic zero, take a square matrix over the polynomial ring in four variables. Its square must be a scalar matrix defined over the base field. In a local quotient at the origin killing all four partial derivatives of that scalar, choose any base-field linear functional. Apply it to the trace of the product of the four spatial derivatives of the matrix and its coefficient derivative, in that order. If the resulting coordinate is nonzero, it lies outside the image of the field derivation.

**[`KleinSeparation.separate`](KleinSeparation.lean) applies the lemma to the moving determinant.** Given a presentation of the octic, a Jacobian ideal supported at the origin, and nonvanishing of the moving determinant modulo the extended ideal, it constructs a linear functional on the extension field. The functional kills the image of the coefficient derivation and retains a nonzero class of the determinant after projection to the base field. It works for the specific gradient quotient, with no additional local-ring or trace hypotheses.

**[`KleinPresentation.seed`](KleinPresentation.lean) constructs the first rational divergence relation under explicit geometric hypotheses.** Start with an even octic $f$ whose gradient ideal has radical the origin and whose partials form a regular sequence after base extension. A presentation over a finitely generated extension of transcendence degree at most one, with coprime entries and a velocity outside the skew boundaries, gives an odd polynomial $G$ of degree 16 outside the gradient ideal and a rational vector field $w$ satisfying

$$
\operatorname{div} w-\frac{w(f)}{2f}=\frac{G}{f^2}.
$$

The proof constructs the separating functional, clears the deformation denominators, and descends the relation to the base field. [`KleinGeneric.onto`](KleinGeneric.lean) and [`KleinCoprime.generic`](KleinCoprime.lean) verify the rank and coprimality assertions for independent presentation coefficients.

## Proof guide

The guide follows the matrix argument, then propagation on pages 8–9 and finally specialization on page 3. The matrix squared equals a scalar times the identity. For the Clifford matrix that scalar is $-f$.

| Module | Result |
| --- | --- |
| [KleinMatrix](KleinMatrix.lean) | `cliff_square`, `trace_five`, the commutator identities and the constant quadratic form along the deformation. |
| [KleinKoszul](KleinKoszul.lean) | `determinant_ne` iterates exterior multiplication modulo four regular elements. The regular sequence is written in reverse order because the wedge is on the left. `boundary_matrix` extracts skew coefficients. |
| [KleinTrace](KleinTrace.lean) | Change of basis, block additivity and the trace identity when each entry becomes a matrix. No descent of derivations to the Jacobian quotient is assumed. |
| [KleinDepth](KleinDepth.lean) | The kernel of a free cover gains a regular parameter. A full regular sequence generating the maximal ideal gives freeness. |
| [KleinExact](KleinExact.lean) | Independence of the chosen basis and additivity of the invariant in split exact sequences. |
| [KleinLattice](KleinLattice.lean) | `trace_regular` starts with the sum of the standard lattice and its image and takes successive companion matrix covers. The proof works for a parameter list of arbitrary length. |
| [KleinRestriction](KleinRestriction.lean) | Differentiating multiplication matrices gives exactly the commutator arising from the derivative of the basis. |
| [KleinPole](KleinPole.lean) | Polynomial division by a power of the scalar reduction clears nilpotent denominators. `no_simple_pole` evaluates a cleared identity at zero. |
| [KleinParameters](KleinParameters.lean) | The coordinate variables are a regular system of parameters at the origin of the polynomial chart. |
| [KleinLocalCalculus](KleinLocalCalculus.lean) | Extension and uniqueness of derivations on localizations by dual numbers. |
| [KleinChart](KleinChart.lean) | Application of the lattice theorem to the two local rings on the parameter line. |
| [KleinCoordinate](KleinCoordinate.lean) | Reading a scalar coordinate over the rational function field by clearing a common denominator. |
| [KleinBlock](KleinBlock.lean) | Replace coefficients by commuting matrices and spatial variables by central elements. |
| [KleinFiber](KleinFiber.lean) | A coordinate of the restricted trace is the field trace of that coordinate. |
| [KleinDirections](KleinDirections.lean) | The four spatial derivatives and one coefficient derivative commute. |
| [KleinEuler](KleinEuler.lean) | The logarithmic derivative $-u\,d/du$ and spatial derivatives agree under the chart maps. Uses [FiniteDifferentials](../../../../formal/lean/HodgeComputer/Constructions/ResidueCalculus/FiniteDifferentials.lean). |
| [KleinAtInfinity](KleinAtInfinity.lean) | `no_residue` combines restriction of scalars, the lattice, and the coordinate test. A field trace equal to $c/u$ forces $c=0$. |
| [KleinNonexact](KleinNonexact.lean) | A hypothetical primitive $g$ gives the parameter $u=1/g$. Its derivative is nonzero, so it is transcendental. The field trace would give a pole whose coefficient is the extension degree. |
| [KleinProjection](KleinProjection.lean) | Apply a functional coefficientwise, detect nonzero classes after extension of scalars, and commute projection with spatial differentiation. |
| [KleinHomotopy](KleinHomotopy.lean) | `det_variation` uses [Piola](../../../../formal/lean/HodgeComputer/Constructions/ResidueCalculus/Piola.lean). `exists_current` proves the integrated divergence and tangency identities. `spatial_current` removes the fifth derivative under the hypotheses on the functional. |
| [KleinSeparation](KleinSeparation.lean) | `value_cliff` identifies the trace with the column Jacobian determinant. `separate` proves the assertion on the linear functional used on page 7. |
| [KleinTransfer](KleinTransfer.lean) | Extend a linear functional through localization and commute it with differentiation. |
| [KleinMovement](KleinMovement.lean) | Descend the homotopy identities through the coefficient functional. |
| [KleinRelation](KleinRelation.lean) | Construct a rational vector field from the moving determinant and a Bézout identity. |
| [KleinDimension](KleinDimension.lean) | Transcendence degree drops along strict inclusions of primes. |
| [KleinBezout](KleinBezout.lean) | Deduce the needed Bézout identity from coprimality and the transcendence degree bound. |
| [KleinGrade](KleinGrade.lean) | Track total degree and parity and project onto each finite-dimensional piece. |
| [KleinPresentation](KleinPresentation.lean) | A nonboundary velocity gives a nonzero determinant class. The theorem `seed` assembles the first divergence relation. |
| [KleinLabels](KleinLabels.lean) | Count monomials by degree and parity, including 85 even octics and 80 odd octics. |
| [KleinRank](KleinRank.lean) | The tangent map has a kernel of dimension at least 19. The space of skew boundaries has dimension at most 18. |
| [KleinSample](KleinSample.lean) | Surjectivity of the tangent map at the sparse sample by four monomial reductions. |
| [KleinSpecializes](KleinSpecializes.lean) | Specialize polynomial expressions, determinants and rank tests at a point. |
| [KleinGeneric](KleinGeneric.lean) | Lift the sample surjectivity to algebraically independent presentation coefficients. |
| [KleinCoprime](KleinCoprime.lean) | Distinct monomials at a test point rule out a common factor of the required two entries. |
| [KleinNormal](KleinNormal.lean) | Replace seventh powers by partial derivatives of the octic. This gives a graded linear isomorphism specializing to the identity. |
| [KleinRegular](KleinRegular.lean) | Transport the regular sequence of seventh powers. Every homogeneous form of degree at least 25 lies in the gradient ideal, whose radical is the ideal of the origin. |
| [KleinSlice](KleinSlice.lean) | Choose 18 coordinate projections on the kernel leaving a nonboundary direction free. |
| [KleinDifferential](KleinDifferential.lean) | Independent differentials imply algebraic independence in characteristic zero by induction on the degree of a putative relation. |
| [KleinFamily](KleinFamily.lean) | The 85 coefficients and 18 fixed coordinates are algebraically independent and admit a nonboundary velocity killing all 103. |
| [KleinSeed](KleinSeed.lean) | Embed the base field, compute the relative transcendence degree and apply `seed` to the generic octic. |
| [KleinTwist](KleinTwist.lean) | Normalized symbols, the pole-lowering rule and commutation of the spatial and parameter operators on rational functions. |
| [KleinFrame](KleinFrame.lean) | The two allowed degrees and the integral reduction factors for every exponent at the normalized Fermat point. |
| [KleinExpansion](KleinExpansion.lean) | Cramer's rule in the normal basis provides a common polynomial multiplier with value one. |
| [KleinRepresent](KleinRepresent.lean) | Track a rational class, its specialized coordinates, and the degree-16 part modulo the gradient ideal. |
| [KleinReduction](KleinReduction.lean) | Reduce every homogeneous odd polynomial to the frame by induction on the pole order. |
| [KleinKernel](KleinKernel.lean) | A nonzero polynomial relation survives reduction. Full span at the Fermat point implies generic exactness. |
| [KleinJets](KleinJets.lean) | An arbitrary list of connection derivatives can be evaluated by shifting exponents and reducing once at the special point. |
| [KleinValue](KleinValue.lean) | A shortest list with nonvanishing coefficient derivative produces a nonzero specialized vector. |
| [KleinGraph](KleinGraph.lean) | Connectivity, allowed edge differences and a translation-invariant order on the frame. |
| [KleinPivots](KleinPivots.lean) | A missing pivot gives an annihilating functional. Having every pivot implies full span. |
| [KleinPrimes](KleinPrimes.lean) | Both prime progressions contain arbitrarily large primes. |
| [KleinShifts](KleinShifts.lean) | Determine the nonvanishing reduction factors for every prime in either class above eight. |
| [KleinPropagation](KleinPropagation.lean) | A nonzero rational subspace satisfying the modular pairing identities fills the frame. |
| [KleinGoodPrime](KleinGoodPrime.lean) | Control denominators through every derivative of a fixed coefficient polynomial. |
| [KleinIterate](KleinIterate.lean) | The characteristic-$p$ power of a difference of commuting operators leaves only the exponent shift. |
| [KleinUniversal](KleinUniversal.lean) | Verify the modular pairing identities, then deduce full span and the generic equation. |
| [KleinLine](KleinLine.lean) | Make the components regular along the line. Spatial derivatives commute with evaluation and the parameter derivative preserves regularity. |
| [KleinRemoval](KleinRemoval.lean) | Lower the order of vanishing of the right hand side, then evaluate the regular equation. |
| [KleinCleared](KleinCleared.lean) | One denominator in the spatial and parameter variables suffices for each numerator monomial. |
| [KleinPencil](KleinPencil.lean) | Choose the line avoiding that denominator and intertwine spatial derivatives. |
| [KleinOctic](KleinOctic.lean) | Specialize the generic result to every nonzero even octic, then sum over the numerator monomials. |
| [KleinLegal](KleinLegal.lean) | Convert a rational vector field regular at the prime sextic into a homogeneous certificate, given its normal and divergence identities. |
| [KleinPullback](KleinPullback.lean) | Transform divergence through the Jacobian and factor out the sextic using the squared determinant. |
| [KleinLift](KleinLift.lean) | Apply the octic equation and deduce the conditional certificate theorem from the chart data. |
| [KleinRadix](KleinRadix.lean) | Reduce ring expressions modulo the cubic equation for $h$ and check all three coefficients. |
| [KleinTangent](KleinTangent.lean) | Certify homogeneity, the affine restriction and the directional derivative of an expression. |
| [KleinGrid](KleinGrid.lean) | Combine interpolation in one variable with four-variable positional encoding. |
| [KleinAngular](KleinAngular.lean) | Record the integral forms, check $ab=c^2$ and identify the square of $m$. |
| [KleinEnergy](KleinEnergy.lean) | Verify the degree-twelve identity for the angular derivative. |
| [KleinMinor](KleinMinor.lean) | Check the six signed cofactors of the first Jacobian by degree-five identities. |
| [KleinRadial](KleinRadial.lean) | Apply the directional derivative to the sextic and combine the cofactors. |
| [KleinPencilJac](KleinPencilJac.lean) | Use $ab=c^2$ to compute the change to the pencil and its determinant. |
| [KleinDiscriminant](KleinDiscriminant.lean) | Combine both determinant factors and the angular identity in the ambient field. |

## Replay

Run from the repository root with the project's pinned Lean 4.36.0 and Mathlib.

```sh
python3 scripts/klein-orbits/paper/lean/replay_lean.py
```

For a detached copy, pass `--project /path/to/sextics/formal/lean`. The script builds the imports with Lake, uses a temporary directory for the research modules, compiles each with warnings as errors, and replays each separately with `leanchecker`. It audits the listed theorems for dependence on axioms. The allowed set is `propext`, `Classical.choice` and `Quot.sound`.

## Work still needed

Identify the cleared expressions with polynomials of the required degrees and signs on the base. Instantiate the chart and the normal derivative for the protected input, establish primality and regularity, and prove that the four-variable field embeds with the stated derivative identities. The current development does not prove `Submission.certificate`.

# Page 2 · Divisor support of the skew sextic residue

**Result.** [PageTwo.algebraic](PageTwo.lean) proves both equivalences in the box on page 2 in algebraic de Rham cohomology. [PageTwo.singular](PageTwo.lean) proves them in singular cohomology given the general de Rham comparison theorem cited as [9] in the paper. The formalization of the argument stops at that named input. Lean does not supply a proof of comparison itself.

The input is the 22 December 2026 PDF, SHA-256 `a4d1639004211b637660fddfb19caa5f028afca71770d60afbd901158c2da6a3`. The symbols and theorem names below refer to this version and the namespace `EllipticPoints`.

## Which fourfold?

Use the homogenization in $a$ of the $G$ in (1). Write $F=H+v^6$, where

$$
H=a^6+b^6+c^6+d^6+e^6 + b^3cde+
abde\left(a^2+\frac{d^2-e^2}{7}\right).
$$

The display on page 2 prints $ab^2cde$ in place of $b^3cde$. The two polynomials differ by $4$ at $(1,2,1,1,1,0)$, as checked in [Smooth.mismatch](Smooth.lean). A [check on the open where the pole is reduced](#a-point-where-the-printed-chart-fails) also finds a point of the corrected fourfold where the printed equation has value $-4$. Only the correction above gives the $G$ in (1), the pencil on page 3 and the [repository instance](../../../../../data/one-reflection-skew/instance.rec). The verification makes no claim that (1) tests support for the other fourfold.

Let $X=V_+(F)\subset\mathbf P^5_\mathbb C$. With the coordinates ordered $a,b,c,d,e,v$, let $\Omega$ be contraction of their volume form by the Euler field. Write $R_{\rm dR}$ for the image under the projective Poincaré residue map of $a^3d^3\Omega/F^2$. Then

$$
\text{(1) has a rational solution}
\quad\Longleftrightarrow\quad
\exists\,D\text{ effective Cartier on }X,\quad
R_{\rm dR}|_{X\setminus |D|}=0
\quad\Longleftrightarrow\quad
\text{(2) holds over a finite extension.}
$$

[PageTwo.lean](PageTwo.lean) displays both endpoint propositions. Equation (1) is over $\mathbb C(b,c,d,e)$, with $D=\partial_b$ and $T=\partial_c+b\partial_d+d\partial_e$. Equation (2) includes valid marking data, degree $24$ for the marking field and the nonzero coefficient. [Skew.cartier_iff_moving](CartierCriterion.lean) also works for any specified valid marking. These are equivalences. They give no solution or obstruction for this particular coefficient.

## Proof and where to check it

**1. Construct the projective pair.** [Cone.lean](Cone.lean) specifies the homogeneous equation, and [IntegralCone.lean](IntegralCone.lean) and [Fourfold.lean](Fourfold.lean) give the integral cone, its Proj and the principal opens. [ProjectivePair.lean](ProjectivePair.lean) verifies the closed immersion over $\mathbb C$ and identifies its complement. [SmoothScheme.lean](SmoothScheme.lean) proves smoothness. The fraction field of the chart is identified in [OpenRing.lean](OpenRing.lean).

**2. Start with the actual pole.** [AmbientGlobal.lean](AmbientGlobal.lean) proves that $a^3d^3\Omega/F^2$ descends to a unique closed five-form on $D_+(F)$. [AmbientOpen.lean](AmbientOpen.lean) restricts its class to the chosen affine chart. The two [pullback squares](AmbientSquare.lean) identify the chart of the hypersurface and the chart of its complement inside the same ambient open.

**3. Compute the residue.** Put $a=1$, $v=\chi w$, $\chi^6=-1$, $J=w^6-G$ and $\vartheta=\mathrm db\wedge\mathrm dc\wedge\mathrm dd\wedge\mathrm de$. Then $F=-J$. After removing the common factor $\chi$, [Chart.page_two](ChartCalculation.lean) proves on $wJ\ne0$

$$
\frac{d^3\,\vartheta\wedge\mathrm dw}{J^2}
 +\mathrm d\!\left(\frac{d^3\,\vartheta}{6w^5J}\right)
 =-\frac{5d^3}{36w^{11}}\,
    \vartheta\wedge\frac{\mathrm dJ}{J}.
$$

The regular residue on $U=X\cap D_+(av)$ is therefore
$$
\rho=-\frac{5\chi d^3}{36w^{11}}\,\vartheta=-\frac{\chi}{6}\Phi.
$$
Here $d$ in the coefficient is the coordinate. The differential is denoted $\mathrm d$.

[LogReduction.lean](LogReduction.lean) lowers pole order for closed forms and for primitives of logarithmic boundaries. [PoincareMap.lean](PoincareMap.lean) uses this to define the residue on cohomology, proving independence of the representative. [AmbientClass.lean](AmbientClass.lean) computes it for the given five-form.

**4. Identify the global class.** [GlobalResidue.lean](GlobalResidue.lean) constructs the degree-four Čech cocycle on the 36 opens $D_+(x_i\partial_jF)$. Its four-forms are closed, the differential of each overlap three-form is the signed difference of the four-forms, and the alternating sum on each triple overlap is zero. [ResidueExtraction.lean](ResidueExtraction.lean) identifies both components by extracting the logarithmic coefficients of the reduced pole and the differences of local corrections. It proves independence of the normal used for extraction.

[ProjectiveResidue.lean](ProjectiveResidue.lean) constructs a complex-linear map
$$
\operatorname{Res}_X\colon H^5_{\rm dR}(\mathbf P^5\setminus X)
  \longrightarrow H^4_{\rm dR}(X)
$$
on all ambient classes. [ResidueStair.lean](ResidueStair.lean) reduces the pole order successively on the charts and their intersections. [TotalResidue.lean](TotalResidue.lean) proves independence of the representative and of the logarithmic reduction. [LogChange.lean](LogChange.lean) checks the effect of changing the local equation by a unit. [PoleCochain.lean](PoleCochain.lean) computes the vertex and overlap coefficients for this pole. The theorem `AmbientSpace.pole_image` identifies its global image with the explicit Čech class before restricting to a dense open.

[ResidueSquare.lean](ResidueSquare.lean) proves that for every class of the complement, restricting the projective residue to $U$ agrees with first restricting to the chosen chart and then taking the affine residue. [FromAmbient.lean](FromAmbient.lean) gives a separate computation of the pole's restriction at the generic point.

**5. Pass between a rational primitive and support.** [Volume.lean](Volume.lean) proves that contracting the ordered volume against a vector field converts divergence into the exterior derivative. [GenericResidue.lean](GenericResidue.lean) uses Lemma 1 to identify (1) with vanishing of $[\rho]$ in $H^4_{\rm dR}(\mathbb C(X)/\mathbb C)$. In the forward direction a pair $u,v$ even gives a primitive by [contracting](PairPrimitive.lean) $\vartheta$ against
$$
-\frac{\chi}{6w^5}(u,v,bv,dv).
$$
Here $v$ in the vector is the second unknown of (1).

[Spread.lean](Spread.lean) proves that exactness at the generic point spreads to a nonempty principal open, including the step of clearing torsion after lifting forms. [AffineComparison.lean](AffineComparison.lean) computes algebraic de Rham cohomology on an affine by regular forms. [DivisorSupport.lean](DivisorSupport.lean) proves that one can shrink a nonempty open to the complement of a hypersurface section. In the reverse direction vanishing on a divisor complement restricts to a nonempty affine open of $U$, where a regular three-form primitive gives a rational one.

[Cartier.lean](Cartier.lean) presents effective Cartier divisors by local non-zero-divisor equations differing by units on overlaps. It proves nonemptiness of the complement and equivalence with using hypersurface sections. [CartierCriterion.lean](CartierCriterion.lean) also proves the equivalent lifting statement in cohomology with support.

**6. Finish with the moving-point criterion.** [PageTwo.moving](PageTwo.lean) uses the two directions of [Theorem A](Skew.lean) to give the last equivalence. The argument does not depend on first choosing a solution of (1) or (2).

## The comparison input

[Singular.lean](Singular.lean) defines cohomology using complex-valued cochains on continuous singular simplices. [PointHomeomorphism.lean](PointHomeomorphism.lean) identifies the complex points of the scheme with the subspace of complex projective space, compatibly with opens.

The external result is [Grothendieck, Theorem 1′, p. 6 of the linked scan](https://webusers.imj-prg.fr/~leila.schneps/grothendieckcircle/AG/AG-37.pdf#page=3). [Analytic.DeRhamComparison](Grothendieck.lean) specifies the part needed here in the chosen cohomology models. Its fields give a complex-linear degree-four comparison isomorphism for each smooth separated complex scheme with a finite affine cover and naturality for open immersions. This type mentions neither the sextic nor its pole. No global inhabitant is postulated.

Given such a comparison $C$, [BettiCriterion.lean](BettiCriterion.lean) defines $R_{\rm B}$ as the image of $R_{\rm dR}$ on $X(\mathbb C)$. It checks the hypotheses and proves for **each** effective Cartier divisor $D$ that
$$
R_{\rm B}|_{(X\setminus|D|)(\mathbb C)}=0
\quad\Longleftrightarrow\quad
R_{\rm dR}|_{X\setminus|D|}=0.
$$
The test is unchanged by multiplying the class by a nonzero scalar. No separate analytic tube-integral formula is asserted.

One may instead start with any singular class whose restriction to $U(\mathbb C)$ is the comparison image of $[\rho]$. For this version [AffineTransfer.lean](AffineTransfer.lean) uses only injectivity of affine comparison and compatibility with principal localizations, both supplied by the natural form of [Theorem 1](https://webusers.imj-prg.fr/~leila.schneps/grothendieckcircle/AG/AG-37.pdf#page=2). [CohomologicalResidue.lean](CohomologicalResidue.lean) derives this restriction identity for $R_{\rm B}$ using the full comparison input. Thus the singular theorem is conditional even though its Lean axiom report contains only the standard axioms.

## Additional checks

| Lean result | What it says |
| --- | --- |
| [PageTwo.fixed](PageTwo.lean), [Explicit.fixed_divisor_criterion](FixedDivisor.lean) | For each nonzero $S\in\mathbb C[b,c,d,e]$, vanishing off $avS^{\rm hom}=0$ is equivalent to a solution of (1) with common denominator $(GS)^m$ for some $m\ge0$. The reverse implication uses [trace descent](TracePoles.lean) and [elimination](TraceElimination.lean). |
| [PageTwo.degree](PageTwo.lean), [Cyclic.recover_section](NormSupport.lean) | A supporting hypersurface section of degree $d$ gives such an $S$ of degree at most $6d$ via the sixfold cyclic norm. This gives no bound on $m$ or the numerator degrees. |
| [PageTwo.extension](PageTwo.lean), [Coniveau.same_generic](Coniveau.lean) | Two degree-four classes with the same generic restriction differ by a divisor-supported class. Any extension of the generic residue gives the same support criterion. |
| [PageTwo.simplices](PageTwo.lean), [Singular.support_iff](SingularSupport.lean) | Given comparison, one can equivalently ask for a representative cocycle that vanishes on every singular four-simplex avoiding the supporting hypersurface. The general cochain lemma is unconditional. |
| [Reflection.fixed_residue](ReflectionClass.lean), [Reflection.betti_fixed](ReflectionBetti.lean) | The involution negating $d,e,v$ fixes the algebraic residue. It fixes the singular image under comparison. |

## A point where the printed chart fails

The discrepancy persists on the open used in the proof. At $(b,c,d,e)=(2,1,1,1)$ the page 1 polynomial gives $G=78$. Choose $w^6=78$ and $\chi^6=-1$. Then $v=\chi w$ is nonzero, $J=0$, and
$$
F_{\rm corrected}(1,2,1,1,1,v)=78-78=0,\qquad
F_{\rm printed}(1,2,1,1,1,v)=74-78=-4.
$$
Thus the specified chart does not map into the printed hypersurface. This refutes the identification in the printed argument. It leaves the support question for that other hypersurface undecided.

The following self-contained check imports the main module. The division by seven removes the common factor used in `Smooth.F` to clear denominators. The [verification script](../../../../../scripts/check-elliptic-points.py) extracts the code directly from this section and replays it separately.

```lean
import HodgeComputer.Constructions.EllipticPoints.PageTwo

open EllipticPoints EllipticPoints.Projective MvPolynomial

theorem printed_chart_failure :
    let p : Fin 4 → ℂ := ![2, 1, 1, 1]
    ∃ χ w : ℂ, χ^6 = -1 ∧ w^6 = 78 ∧ χ*w ≠ 0 ∧
      Chart.J p w = 0 ∧ equation (atOne χ p w) = 0 ∧
      Smooth.F true 1 2 1 1 1 (χ*w) / 7 = -4 := by
  intro p
  obtain ⟨χ,hχ⟩ := root_exists
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (78 : ℂ) (n := 6) (by decide)
  have hv : (χ*w)^6 = -78 := by rw [mul_pow, hχ, hw, neg_one_mul]
  have hg : aeval p Affine.g = 78 := by norm_num [p, Affine.g]
  refine ⟨χ,w,hχ,hw,?_,?_,?_,?_⟩
  · intro h
    norm_num [h] at hv
  · rw [Chart.J, hg, hw, sub_self]
  · rw [equation_atOne χ hχ, hg, hw, sub_self]
  · rw [Smooth.equation_printed, hv]
    norm_num

#print axioms printed_chart_failure
```

## Verification

Follow the [reproduction instructions](README.md#reproduce-the-check). The checker traces the types and proof terms of seven results, including indirect uses of the comparison type. It verifies that `PageTwo.algebraic` reaches the global restriction square, the affine pole calculation, spreading, Cartier support and Theorem A, with no dependency on the analytic or singular namespaces. The trace for `PageTwo.singular` includes `DeRhamComparison` and the restriction argument on divisor complements.

The kernel verifies the Lean statements. Matching those definitions to the paper requires the correction to $H$ described above. The equivalence leaves open whether the residue of this particular fourfold has divisor support.

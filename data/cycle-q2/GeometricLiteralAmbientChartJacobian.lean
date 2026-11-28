import Proposal.GeometricLiteralAmbientSmooth
import Proposal.GeometricLiteralAbelJacobiContraction
import Proposal.GeometricIncidenceChartDerivatives
import Proposal.GeometricIncidenceChartSeedFiber

/-!
# The Jacobian cover of the fixed threefold charts

On each shifted four-variable chart of the literal threefold, the four
partials of the affine equation generate the unit ideal. The triangular
coordinate derivative formula transfers the homogeneous Jacobian criterion
to the same chart equation used in the curve presentation.

Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md.
-/

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace CycleQ2LiteralAmbientChartJacobian

open MvPolynomial CycleQ2IncidenceEquations CycleQ2IncidenceDehomogenizedChart
  CycleQ2IncidenceChartDerivatives CycleQ2LiteralAbelJacobiEquations
  CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralAmbientSmooth

/-- The actual derivative class in the fixed affine coordinate ring. -/
abbrev derivative (i : Fin 4) (a : Option (Fin 3)) : T i :=
  Ideal.Quotient.mk (fixedIdeal i) (pderiv a (seedF i))

/-- At least one chart derivative survives in every prime quotient. -/
theorem exists_derivative_not_mem (i : Fin 4) (M : Ideal (T i)) [M.IsPrime] :
    ∃ a : Option (Fin 3), derivative i a ∉ M := by
  let q := Ideal.Quotient.mk (fixedIdeal i)
  let J := M.comap (q.comp (dehomogenize (S := ℂ) i).toRingHom)
  let : J.IsPrime := inferInstance
  have hseed : dehomogenize i (smoothF (57 : ℂ) Complex.I) = seedF i := by
    unfold seedF
    rw [← CycleQ2IncidenceChartSeedFiber.literal_pointEquationF]
  have hF : smoothF (57 : ℂ) Complex.I ∈ J := by
    change q (dehomogenize i (smoothF (57 : ℂ) Complex.I)) ∈ M
    rw [hseed]
    have hz : q (seedF i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [hz]
    exact M.zero_mem
  have hi : (X i.castSucc - 1 : MvPolynomial (Fin 5) ℂ) ∈ J := by
    change q (dehomogenize i (X i.castSucc - 1)) ∈ M
    simp
  obtain ⟨⟨j, hj⟩, hδ⟩ := literal_exists_other_derivative 57 i J hF hi
    (literal_jacobian_cover J i hi hF)
  obtain ⟨a, rfl⟩ := exists_chartIndex_of_ne i j hj
  by_contra! h
  apply hδ
  change q (dehomogenize i (pderiv (chartIndex i a) (smoothF (57 : ℂ) Complex.I))) ∈ M
  rw [dehomogenize_pderiv_chartIndex, hseed, map_add, map_mul]
  exact M.add_mem (h a) (M.mul_mem_left _ (h none))

/-- The four chart partials generate the unit ideal in the fixed affine ring. -/
theorem derivatives_span_top (i : Fin 4) : Ideal.span (Set.range (derivative i)) = ⊤ := by
  by_contra h
  obtain ⟨M, hm, hle⟩ := Ideal.exists_le_maximal _ h
  let : M.IsPrime := hm.isPrime
  obtain ⟨a, ha⟩ := exists_derivative_not_mem i M
  exact ha (hle (Ideal.subset_span ⟨a, rfl⟩))

/-- The four derivative opens cover the full shifted chart. -/
theorem derivative_opens_cover (i : Fin 4) :
    (⨆ a : Option (Fin 3), PrimeSpectrum.basicOpen (derivative i a)) = ⊤ :=
  PrimeSpectrum.iSup_basicOpen_eq_top_iff.mpr (derivatives_span_top i)

end CycleQ2LiteralAmbientChartJacobian

namespace CycleQ2MarkedGradientOpen
open MvPolynomial CycleQ2IncidenceEquations CycleQ2GeometricIncidenceProj
  CycleQ2IncidenceDehomogenizedChart CycleQ2IncidenceChartDerivatives

set_option maxHeartbeats 3000000 in
/-- On the actual shifted weight-one chart, a cone Jacobian certificate
for a power of its anchor gives a Bézout identity for its four partials. -/
theorem chart_span_of_coordinate_power {S : Type} [CommRing S] [Algebra ℂ S]
    (q : CycleQ2IncidenceEquations.Poly S) (hq : q.IsWeightedHomogeneous geometricWeight 6) (i : Fin 4)
    (n : ℕ) (hpow : X i.castSucc ^ n ∈ Ideal.span (Set.range (fun j => pderiv j q))) :
    let J := Ideal.span ({dehomogenize i q} : Set (ChartPolynomial S))
    Ideal.span (Set.range (fun a => Ideal.Quotient.mk J (pderiv a (dehomogenize i q)))) = ⊤ := by
  classical
  dsimp only
  let J := Ideal.span ({dehomogenize i q} : Set (ChartPolynomial S))
  let m := Ideal.span (Set.range (fun a => Ideal.Quotient.mk J (pderiv a (dehomogenize i q))))
  change m = ⊤
  apply (Ideal.eq_top_iff_one _).mpr
  let ρ := ((Ideal.Quotient.mk m).comp (Ideal.Quotient.mk J)).comp (dehomogenize i).toRingHom
  have hF : ρ q = 0 := by
    change Ideal.Quotient.mk m (Ideal.Quotient.mk J (dehomogenize i q)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), map_zero]
  have hx : ρ (X i.castSucc) = 1 := by simp [ρ]
  have retained (j : Fin 5) (hj : j ≠ i.castSucc) : ρ (pderiv j q) = 0 := by
    obtain ⟨a,rfl⟩ := exists_chartIndex_of_ne i j hj
    change Ideal.Quotient.mk m (Ideal.Quotient.mk J (dehomogenize i (pderiv (chartIndex i a) q))) = 0
    rw [dehomogenize_pderiv_chartIndex]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [map_add (Ideal.Quotient.mk J), map_mul (Ideal.Quotient.mk J)]
    exact m.add_mem (Ideal.subset_span ⟨a,rfl⟩)
      (m.mul_mem_left _ (Ideal.subset_span ⟨none,rfl⟩))
  have he := congrArg ρ hq.sum_weight_X_mul_pderiv
  simp only [map_sum, map_nsmul, map_mul, hF, nsmul_zero] at he
  rw [Finset.sum_eq_single i.castSucc] at he
  · rw [weight_castSucc, one_smul, hx, one_mul (ρ (pderiv i.castSucc q))] at he
    have hle' : Ideal.span (Set.range (fun j => pderiv j q)) ≤ RingHom.ker ρ := by
      apply Ideal.span_le.mpr
      rintro _ ⟨j,rfl⟩
      by_cases hj : j = i.castSucc
      · exact hj ▸ he
      · exact retained j hj
    have hz : ρ (X i.castSucc ^ n) = 0 := hle' hpow
    rw [map_pow, hx, one_pow (M := (ChartPolynomial S ⧸ J) ⧸ m) n] at hz
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((map_one (Ideal.Quotient.mk m)).trans hz)
  · intro j _ hj
    rw [retained j hj, mul_zero (ρ (X j)), nsmul_zero]
  · simp

open MvPolynomial CycleQ2IncidenceEquations CycleQ2IncidenceNormalForm
  CycleQ2IncidencePolynomialJacobianBinding CycleQ2IncidenceBasepointOpen
  CycleQ2IncidenceImageLine CycleQ2IncidenceGenericPointSemantics
  CycleQ2IncidenceUniversalChart CycleQ2GeometricIncidenceProj CycleQ2IncidenceDehomogenizedChart

/-- One polynomial in the original incidence coefficients contains the marked
seed and makes the four shifted partials span on each entire affine chart. -/
theorem exists_universal_whole_chart_gradient_open :
    ∃ s : Coeff, pointMap (seedPoint (57 : ℂ) Complex.I) s = 1 ∧
      ∀ (S : Type) [CommRing S] [Algebra ℂ S] (y : ParameterIndex → S),
        IsUnit (pointMap y s) → ∀ i : Fin 4,
          let f := dehomogenize i (pointEquationF y)
          let J := Ideal.span ({f} : Set (ChartPolynomial S))
          Ideal.span (Set.range (fun a => Ideal.Quotient.mk J (pderiv a f))) = ⊤ := by
  let σ : Coeff →ₐ[ℂ] ℂ := aeval (seedPoint (57 : ℂ) Complex.I)
  have hs : MvPolynomial.map σ.toRingHom familyF = smoothF (57 : ℂ) Complex.I := by
    change MvPolynomial.map (pointMap (seedPoint (57 : ℂ) Complex.I)) familyF = _
    rw [pointMap_familyF]
    exact seedSexticCoefficients_polynomial _ _
  have hg : HG familyF (6,0) := fullInvariantPolynomial_homogeneous _ _
  obtain ⟨s,n,hseed,hopen⟩ := exists_coordinate_power_open σ familyF hg hs
  refine ⟨s,hseed,?_⟩
  intro S _ _ y hu i
  exact chart_span_of_coordinate_power (pointEquationF y) (pointEquationF_homogeneous y) i n
    (hopen S (pointMap y) hu i)
end CycleQ2MarkedGradientOpen

end

#print axioms CycleQ2LiteralAmbientChartJacobian.derivatives_span_top
#print axioms CycleQ2LiteralAmbientChartJacobian.derivative_opens_cover

#print axioms CycleQ2MarkedGradientOpen.exists_universal_whole_chart_gradient_open

import Proposal.GeometricIncidenceAffineCurveAlgebra
import Proposal.GeometricLiteralAmbientElimination
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! The marked Bézout weights on the four actual shifted sextic charts. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open MvPolynomial CycleQ2IncidenceNormalForm CycleQ2IncidenceEquations
  CycleQ2IncidenceUniversalChart CycleQ2IncidenceImageLine CycleQ2GeometricIncidenceProj
  CycleQ2IncidenceDehomogenizedChart CycleQ2IncidencePolynomialJacobianBinding
namespace CycleQ2IncidenceChartSeedFiber
theorem literal_pointEquationF :
    pointEquationF (seedPoint (57 : ℂ) Complex.I) = smoothF (57 : ℂ) Complex.I := by
  rw [pointEquationF, pointMap_familyF]
  change fullInvariantPolynomial 6 (seedSexticCoefficients (57 : ℂ) Complex.I) = _
  exact seedSexticCoefficients_polynomial (57 : ℂ) Complex.I

end CycleQ2IncidenceChartSeedFiber

namespace CycleQ2LiteralAbelJacobiEquations
def seedF (i : Fin 4) := dehomogenize i (pointEquationF (seedPoint (57 : ℂ) Complex.I))

end CycleQ2LiteralAbelJacobiEquations

namespace CycleQ2LiteralAbelJacobiContraction
open CycleQ2LiteralAbelJacobiEquations
/-- The affine chart of the fixed weighted sextic threefold. -/
abbrev fixedIdeal (i : Fin 4) : Ideal (ChartPolynomial ℂ) := Ideal.span {seedF i}
abbrev T (i : Fin 4) := ChartPolynomial ℂ ⧸ fixedIdeal i

end CycleQ2LiteralAbelJacobiContraction

namespace CycleQ2LiteralAmbientSmooth
open CycleQ2GeometricSeedSmooth
open CycleQ2GeometricIncidenceProj CycleQ2IncidenceNormalForm in
/-- On a weight-one chart Euler's identity expresses the omitted derivative
in terms of the remaining derivatives modulo the hypersurface equation. -/
theorem literal_exists_other_derivative (r : ℂ) (i : Fin 4)
    (J : Ideal (MvPolynomial (Fin 5) ℂ))
    (hF : smoothF r Complex.I ∈ J) (hi : X i.castSucc - 1 ∈ J)
    (hδ : ∃ j : Fin 5, pderiv j (smoothF r Complex.I) ∉ J) :
    ∃ j : {j : Fin 5 // j ≠ i.castSucc}, pderiv j.1 (smoothF r Complex.I) ∉ J := by
  classical
  by_contra! h
  have hu : Ideal.Quotient.mk J (X i.castSucc) = 1 := by
    simpa only [map_sub, map_one, sub_eq_zero] using Ideal.Quotient.eq_zero_iff_mem.mpr hi
  have he : (smoothF r Complex.I).IsWeightedHomogeneous geometricWeight 6 :=
    homogeneous_of_character (smoothF_homogeneous r Complex.I)
  have hsum := congrArg (Ideal.Quotient.mk J) he.sum_weight_X_mul_pderiv
  simp only [map_sum, map_nsmul, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hF,
    nsmul_zero] at hsum
  rw [Finset.sum_eq_single i.castSucc] at hsum
  · rw [weight_castSucc, one_smul, hu, one_mul] at hsum
    obtain ⟨j, hj⟩ := hδ
    by_cases hji : j = i.castSucc
    · exact hj (hji ▸ Ideal.Quotient.eq_zero_iff_mem.mp hsum)
    · exact hj (h ⟨j, hji⟩)
  · intro j _ hji
    simp only [Ideal.Quotient.eq_zero_iff_mem.mpr (h ⟨j, hji⟩), mul_zero, nsmul_zero]
  · simp

/-- The prime-ideal form of the Jacobian condition on the four normalized charts. -/
def IncidenceJacobianCover (r : ℂ) : Prop :=
  ∀ (J : Ideal SeedPolynomial) [J.IsPrime] (i : Fin 4),
    X i.castSucc - 1 ∈ J → smoothF r Complex.I ∈ J →
    ∃ j : Fin 5, pderiv j (smoothF r Complex.I) ∉ J

/-- The coordinate chart Jacobian criterion holds at the literal trace seed. -/
theorem literal_jacobian_cover : IncidenceJacobianCover 57 :=
  CycleQ2LiteralAmbientEquation.ambient_prime_cover_of_gradient
    CycleQ2LiteralAmbientEquation.gradient_zero

end CycleQ2LiteralAmbientSmooth

namespace CycleQ2LiteralAmbientChartJacobian
open CycleQ2IncidenceChartDerivatives CycleQ2LiteralAbelJacobiEquations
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

end CycleQ2LiteralAmbientChartJacobian

namespace CycleQ2LiteralThreefoldChartLift
open CycleQ2LiteralAmbientChartJacobian CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralAbelJacobiEquations
abbrev q (i : Fin 4) := Ideal.Quotient.mkₐ ℂ (fixedIdeal i)

theorem bezout (i : Fin 4) : ∃ c : Option (Fin 3) → T i, ∑ j, c j * derivative i j = 1 :=
  Ideal.mem_span_range_iff_exists_fun.mp
    ((Ideal.eq_top_iff_one _).mp (derivatives_span_top i))

namespace MarkedSpread
/-- The chosen marked Bézout weights used in the canonical chart lift. -/
abbrev seedWeights (i : Fin 4) := (bezout i).choose

theorem seedWeights_identity (i : Fin 4) :
    ∑ a, seedWeights i a * q i (pderiv a (seedF i)) = 1 := (bezout i).choose_spec

end MarkedSpread

end CycleQ2LiteralThreefoldChartLift

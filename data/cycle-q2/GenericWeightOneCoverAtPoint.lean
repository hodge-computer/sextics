import Proposal.GeometricHodgeThreefoldCubicChart
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology

/-! Original declarations extracted for the actual generic fixed-space
comparison. Public names and mathematical definitions are retained.
Prepared with OpenAI ChatGPT assistance. -/

set_option autoImplicit false
noncomputable section

namespace CycleQ2ProjCoefficientPoint

open AlgebraicGeometry CategoryTheory MvPolynomial
open CycleQ2GeometricHodgeThreefold CycleQ2GenericSexticGradient

variable {R : Type} [CommRing R] (φ : CoeffRing →+* R)

theorem coefficient_mem (a : R) (q : threefold φ) :
    (a ∈ (toBase φ q).asIdeal) ↔ quotient φ (C a) ∈ q.asHomogeneousIdeal.toIdeal := by
  let W : (threefold φ).Opens := Proj.basicOpen (grade φ) 1
  have hW : W = ⊤ := Proj.basicOpen_one (grade φ)
  let e : threefold φ ⟶ W.toScheme :=
    (Scheme.topIso (threefold φ)).inv ≫ (Scheme.isoOfEq (threefold φ) hW).inv
  let x := e q
  have hx : W.ι x = q := by
    change W.ι (e q) = q
    rw [← Scheme.Hom.comp_apply]
    have he : e ≫ W.ι = 𝟙 _ := by
      dsimp only [e]
      rw [Category.assoc, Scheme.isoOfEq_inv_ι, ← Scheme.topIso_hom, Iso.inv_hom_id]
    rw [he]
    rfl
  have hToSpec : Scheme.forgetToLocallyRingedSpace.map (Proj.basicOpenToSpec (grade φ) 1) =
      ProjectiveSpectrum.Proj.toSpec (grade φ) 1 := by
    refine Eq.trans ?_ (ΓSpec.locallyRingedSpaceAdjunction.homEquiv_apply _ _ _).symm
    dsimp [Proj.basicOpenToSpec, Scheme.Opens.toSpecΓ]
    simp only [Category.assoc, ← Spec.map_comp]
    rfl
  have hr : (Proj.basicOpenToSpec (grade φ) 1) x =
      (ProjectiveSpectrum.Proj.toSpec (grade φ) 1).base x :=
    congrArg (fun f => f.base x) hToSpec
  change (a ∈ (Spec.map (CommRingCat.ofHom (coefficient φ))
    (Spec.map (CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom (grade φ) _))
      ((Proj.basicOpenToSpec (grade φ) 1) x))).asIdeal) ↔ _
  rw [hr]
  change HomogeneousLocalization.fromZeroRingHom (grade φ) _ (coefficient φ a) ∈
    ((ProjectiveSpectrum.Proj.toSpec (grade φ) 1).base x).asIdeal ↔ _
  rw [← hx]
  exact ProjectiveSpectrum.Proj.mk_mem_toSpec_base_apply (grade φ) x
    ⟨0, coefficient φ a, 1, Submonoid.one_mem _⟩
end CycleQ2ProjCoefficientPoint

namespace CycleQ2NativeGenericSmooth
open CategoryTheory AlgebraicGeometry MvPolynomial TopologicalSpace
open CycleQ2IncidenceNormalForm CycleQ2GenericSexticGradient CycleQ2GeometricHodgeThreefold
private theorem tail_support (e : FullSexticTailIndex) :
    ∃ j : Fin 4, fullExponentOf e.val.val j.castSucc ≠ 0 := by
  by_contra! h
  have hd := e.val.property.1
  have h4 := e.property
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp only [fullExponentOf_apply] at h0 h1 h2 h3
  change ((e.val.val 0).val = 0) at h0
  change ((e.val.val 1).val = 0) at h1
  change ((e.val.val 2).val = 0) at h2
  change ((e.val.val 3).val = 0) at h3
  simp only [fullDegree, h0, h1, h2, h3, zero_add] at hd
  omega

/-- Outside the coefficient vertex hyperplane, the usual four weight-one
charts cover the original projective scheme, also over a non-field ring. -/
theorem weightOne_at_point {R : Type} [CommRing R] (φ : CoeffRing →+* R)
    (q : threefold φ) (hq : φ vertexCoefficient ∉ (toBase φ q).asIdeal) :
    ∃ i : Fin 4, q ∈ coordinateOpen φ i := by
  by_contra! h
  let P := q.asHomogeneousIdeal.toIdeal
  let : P.IsPrime := q.isPrime
  let ρ := (Ideal.Quotient.mk P).comp (quotient φ)
  have nz : ρ (C (φ vertexCoefficient)) ≠ 0 := by
    intro he
    exact hq ((CycleQ2ProjCoefficientPoint.coefficient_mem φ _ q).mpr
      (Ideal.Quotient.eq_zero_iff_mem.mp he))
  have hz (j : Fin 4) : ρ (X j.castSucc) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have hj := h j
    change ¬(coord φ j.castSucc ∉ P) at hj
    exact not_not.mp hj
  have ht (e : FullSexticTailIndex) :
      ρ (monomial (fullExponentOf e.val.val) (φ (X e.val))) = 0 := by
    obtain ⟨j,hj⟩ := tail_support e
    obtain ⟨p,hp⟩ := (MvPolynomial.X_dvd_monomial (r := φ (X e.val))).mpr (Or.inr hj)
    rw [hp, map_mul, hz, zero_mul]
  have he : ρ (equation φ) = 0 := by
    change Ideal.Quotient.mk P (quotient φ (equation φ)) = 0
    rw [equation_zero, map_zero]
  have he' := (congrArg ρ (equation_raw φ)).symm.trans he
  rw [map_add, map_sum, Finset.sum_eq_zero (fun e _ => ht e), add_zero] at he'
  have hmul : ρ (C (φ vertexCoefficient)) * ρ (X (4 : Fin 5)) ^ 3 = 0 := by
    rw [← map_pow, ← map_mul, X_pow_eq_monomial, C_mul_monomial, mul_one]
    exact he'
  have h4 : coord φ 4 ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp
    (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hmul).resolve_left nz))
  apply q.not_irrelevant_le
  refine (irrelevant_le_coordinateIdeal φ).trans (Ideal.span_le.mpr ?_)
  rintro _ ⟨j,rfl⟩
  fin_cases j
  · exact Ideal.Quotient.eq_zero_iff_mem.mp (hz 0)
  · exact Ideal.Quotient.eq_zero_iff_mem.mp (hz 1)
  · exact Ideal.Quotient.eq_zero_iff_mem.mp (hz 2)
  · exact Ideal.Quotient.eq_zero_iff_mem.mp (hz 3)
  · exact h4
end CycleQ2NativeGenericSmooth

end

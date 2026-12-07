import Proposal.GeometricMarkedPivotAlgebra
import HodgeComputer.Constructions.CechDeRham.Local
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.Algebra.MvPolynomial.Division

/-! The weight-two derivative is regular on all four marked affine charts. Restriction to its
principal open detects equality of regular differential forms on smooth localizations.
Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/
noncomputable section
namespace CycleQ2MarkedNormalRegularity
open MvPolynomial Function
open CycleQ2IncidenceDehomogenizedChart CycleQ2GeometricIncidenceProj CycleQ2IncidenceEquations
private abbrev P := ChartPolynomial ℂ
open CycleQ2LiteralAbelJacobiEquations (seedF)
open CycleQ2LiteralAbelJacobiContraction (T)
open CycleQ2LiteralThreefoldChartLift (q)

theorem prime_regular_mod {R : Type*} [CommRing R] [IsDomain R] (W F : R) (hW : Prime W)
    (hF : ¬ W ∣ F) : IsRegular (Ideal.Quotient.mk (Ideal.span {F}) W) := by
  apply (Commute.isRegular_iff (fun b => mul_comm _ b)).mpr
  apply isLeftRegular_of_non_zero_divisor
  intro z hz
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hz
  obtain ⟨t, ht⟩ := hz
  have hwt : W ∣ F * t := ⟨p, ht.symm⟩
  obtain ⟨v, rfl⟩ := (hW.dvd_mul.mp hwt).resolve_left hF
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  refine ⟨v, mul_left_cancel₀ hW.ne_zero ?_⟩
  rw [ht]
  ring

abbrev wPolynomial (i : Fin 4) : P := dehomogenize i (X (Fin.last 4))

def translateNormal (i : Fin 4) (c : ℂ) : P →ₐ[ℂ] P :=
  aeval (fun a : Option (Fin 3) => match a with
    | none => X none + C c * (linearCoordinate i 2)^2
    | some b => X (some b))

theorem translate_linear (i k : Fin 4) (c : ℂ) : translateNormal i c (linearCoordinate i k) = linearCoordinate i k := by
  refine Fin.succAboveCases i ?_ (fun b => ?_) k
  · rw [linearCoordinate_self, map_one]
  · rw [linearCoordinate_succAbove, translateNormal, aeval_X]

private theorem translate_inverse (i : Fin 4) (c : ℂ) :
    (translateNormal i c).comp (translateNormal i (-c)) = AlgHom.id ℂ P := by
  apply MvPolynomial.algHom_ext
  intro a
  cases a with
  | none =>
    change translateNormal i c (translateNormal i (-c) (X none)) = X none
    rw [show translateNormal i (-c) (X none) = X none + C (-c) * (linearCoordinate i 2)^2 from aeval_X _ _,
      map_add, map_mul, map_pow, translate_linear, show translateNormal i c (X none) = _ from aeval_X _ _]
    rw [show translateNormal i c (C (-c)) = C (-c) from (translateNormal i c).commutes (-c), map_neg]
    ring
  | some b => simp [translateNormal]

private def translateEquiv (i : Fin 4) : P ≃ₐ[ℂ] P := AlgEquiv.ofAlgHom (translateNormal i 1)
    (translateNormal i (-1)) (translate_inverse i 1) (by simpa only [neg_neg] using translate_inverse i (-1))

theorem w_prime (i : Fin 4) : Prime (wPolynomial i) := by
  apply (MulEquiv.prime_iff (translateEquiv i)).mp
  change Prime (translateNormal i 1 (dehomogenize i (X (Fin.last 4))))
  rw [dehomogenize_last, map_sub, map_pow, translate_linear,
    show translateNormal i 1 (X none) = X none + C (1:ℂ) * (linearCoordinate i 2)^2 from aeval_X _ _,
    map_one, one_mul, add_sub_cancel_right]
  exact MvPolynomial.prime_X

-- At x₀=x₁=x₂=x₃=1 the affine anchor is immaterial. Native y=w+x₂² equals 1.
private theorem test_point (i : Fin 4) : (aeval (R := ℂ) (fun _ : Option (Fin 3) => (1 : ℂ))).comp (dehomogenize i) =
    aeval (![(1 : ℂ),1,1,1,0] : Fin 5 → ℂ) := by
  apply MvPolynomial.algHom_ext
  intro j
  have hx (k : Fin 4) : aeval (fun _ : Option (Fin 3) => (1 : ℂ)) (linearCoordinate (S := ℂ) i k) = 1 := by
    refine Fin.succAboveCases i ?_ (fun b => ?_) k <;> simp
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp only [AlgHom.comp_apply, dehomogenize_last, map_sub, map_pow, aeval_X, hx]
    norm_num
  · simp only [AlgHom.comp_apply, dehomogenize_castSucc, hx, aeval_X]
    fin_cases k <;> rfl

private theorem evaluate_seed : aeval (![(1 : ℂ),1,1,1,0] : Fin 5 → ℂ)
    (smoothF (57 : ℂ) Complex.I) = -185151 := by
  rw [smoothF, seedG, CycleQ2SegreSeed.seedG_expanded]
  norm_num [smoothB, smoothA, smoothH, smoothK, Complex.I_sq]
  all_goals ring_nf <;> norm_num

theorem w_not_dvd_seed (i : Fin 4) : ¬wPolynomial i ∣ seedF i := by
  rintro ⟨p, h⟩
  let f : P →ₐ[ℂ] ℂ := aeval (fun _ : Option (Fin 3) => (1 : ℂ))
  have he (p : MvPolynomial (Fin 5) ℂ) : f (dehomogenize i p) =
      aeval (![(1 : ℂ),1,1,1,0] : Fin 5 → ℂ) p := DFunLike.congr_fun (test_point i) p
  have hz : f (wPolynomial i) = 0 := by rw [wPolynomial, he, aeval_X]; rfl
  have hn : f (seedF i) = -185151 := by rw [← CycleQ2MarkedPivotAlgebra.seed_eq i, he, evaluate_seed]
  rw [h, map_mul, hz, zero_mul] at hn
  norm_num at hn

/-- The omitted normal is a nonzerodivisor on every actual marked affine chart. -/
theorem w_regular (i : Fin 4) : IsRegular (q i (wPolynomial i)) :=
  prime_regular_mod _ _ (w_prime i) (w_not_dvd_seed i)

open HodgeComputer.CechDeRham


/-- Exterior powers of projective modules are projective, via their split inclusion in a free module. -/
theorem projectiveExterior (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Projective R M] (p : ℕ) : Module.Projective R (⋀[R]^p M) := by
  classical
  obtain ⟨i, hi⟩ := (Module.projective_def' (R := R) (P := M)).mp inferInstance
  refine Module.Projective.of_split (exteriorPower.map p i) (exteriorPower.map p (Finsupp.linearCombination R id)) ?_
  rw [← exteriorPower.map_comp, hi, exteriorPower.map_id]

theorem restrict_forms_injective (K A B : Type) [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B] [Algebra.FormallySmooth K A]
    (r : A) [IsLocalization.Away r B] (hr : IsRegular r) (p : ℕ) :
    Function.Injective (deRhamMap (IsScalarTower.toAlgHom K A B) p) := by
  letI : Module.Projective A (deRhamModule K A p) := projectiveExterior A (KaehlerDifferential K A) p
  letI := isLocalizedModule_deRhamModule K A B (Submonoid.powers r) p
  change Function.Injective (deRhamMapA K A B p)
  apply (IsLocalizedModule.injective_iff_isRegular (Submonoid.powers r) (deRhamMapA K A B p)).mpr
  intro c
  obtain ⟨n, hn⟩ := c.property
  change IsSMulRegular (deRhamModule K A p) (c : A)
  rw [← hn]
  exact Module.Flat.isSMulRegular_of_isRegular (hr.pow n)

/-- A regular element stays regular under any localization, including one of a previously localized chart. -/
theorem map_regular_localization (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
    (M : Submonoid A) [IsLocalization M B] (r : A) (hr : IsRegular r) :
    IsRegular (algebraMap A B r) := by
  letI : Module.Flat A B := IsLocalization.flat B M
  have h : IsSMulRegular B r := Module.Flat.isSMulRegular_of_isRegular hr
  apply (Commute.isRegular_iff (fun b => mul_comm _ b)).mpr
  simpa only [IsLeftRegular, IsSMulRegular, Algebra.smul_def] using h

end CycleQ2MarkedNormalRegularity
#print axioms CycleQ2MarkedNormalRegularity.w_regular
#print axioms CycleQ2MarkedNormalRegularity.restrict_forms_injective

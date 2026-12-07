import Proposal.GeometricProtectedPencilQuotient
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.Algebra.QuadraticAlgebra.BaseChange
import HodgeComputer.Constructions.CechDeRham.Local

/-! Descent of affine de Rham forms under the paired sign on the open w ≠ 0. -/
noncomputable section

namespace CycleQ2PencilEtaleDescent
open Polynomial QuadraticAlgebra HodgeComputer.CechDeRham
open scoped TensorProduct
variable {A : Type} [CommRing A] (w : A)
abbrev Cover := QuadraticAlgebra A w 0

private def pair : StandardEtalePair A where
  f := X^2 - C w
  monic_f := monic_X_pow_sub_C _ (by decide)
  g := 2 * X
  cond := ⟨1,0,1,by simp [one_add_one_eq_two, map_ofNat]⟩

private theorem omega_sq : (omega : Cover w) ^ 2 = algebraMap A _ w := by
  rw [pow_two, omega_mul_omega_eq_mk]
  rfl

private theorem X_sq : (pair w).X ^ 2 = algebraMap A _ w := by
  have h := (pair w).hasMap_X.1
  change aeval (pair w).X (X^2 - C w) = 0 at h
  simpa [sub_eq_zero] using h

/-- The cover is étale wherever 2 and w are units. -/
theorem etale (h₂ : IsUnit (2 : A)) (hw : IsUnit w) : Algebra.Etale A (Cover w) := by
  let x : Cover w := omega
  have hx : (pair w).HasMap x := by
    constructor
    · change aeval x (X^2 - C w) = 0
      simp [x, omega_sq]
    · change IsUnit (aeval x (2 * X))
      simp only [map_mul, map_ofNat, aeval_X]
      apply IsUnit.mul (by simpa only [map_ofNat] using h₂.map (algebraMap A (Cover w)))
      apply (isUnit_pow_iff (show (2 : ℕ) ≠ 0 by decide)).mp
      rw [show x^2 = algebraMap A _ w from omega_sq w]
      exact hw.map _
  let back : Cover w →ₐ[A] (pair w).Ring :=
    QuadraticAlgebra.lift ⟨(pair w).X, by rw [← pow_two, X_sq]; simp [Algebra.smul_def]⟩
  apply Algebra.Etale.of_equiv (A := (pair w).Ring)
    (AlgEquiv.ofAlgHom ((pair w).lift x hx) back ?_ ?_)
  · apply QuadraticAlgebra.algHom_ext
    simp [back, x]
  · apply StandardEtalePair.hom_ext
    simp [back, x]


variable [Algebra ℂ A]
private abbrev incl : A →ₐ[ℂ] Cover w := IsScalarTower.toAlgHom ℂ A _
private abbrev sign : Cover w →ₐ[ℂ] Cover w :=
  (QuadraticAlgebra.starAlgEquiv : Cover w ≃ₐ[A] Cover w).toAlgHom.restrictScalars ℂ

abbrev pull (p : ℕ) := deRhamMap (incl w) p
abbrev action (p : ℕ) := deRhamMap (sign w) p

private theorem action_pull (p : ℕ) (η : deRhamModule ℂ A p) :
    action w p (pull w p η) = pull w p η := by
  change ((action w p).comp (pull w p)) η = _
  rw [action, pull, ← deRhamMap_comp]
  have h : (sign w).comp (incl w) = incl w := by
    apply AlgHom.ext
    intro a
    exact AlgHom.commutes (QuadraticAlgebra.starAlgEquiv : Cover w ≃ₐ[A] _).toAlgHom a
  rw [h]

variable [Algebra.FormallyEtale A (Cover w)]
private abbrev baseChange (p : ℕ) := deRhamModuleBaseChange ℂ A (Cover w) p

/-- The normalized trace takes the coefficient of 1 in the basis (1,u). -/
def normalizedTrace (p : ℕ) : deRhamModule ℂ (Cover w) p →ₗ[A] deRhamModule ℂ A p :=
  (TensorProduct.lid A _).toLinearMap.comp ((TensorProduct.map
    (QuadraticAlgebra.reₗ w 0) LinearMap.id).comp
    ((baseChange w p).symm.toLinearMap.restrictScalars A))

private theorem trace_smul_pull (p : ℕ) (z : Cover w) (η : deRhamModule ℂ A p) :
    normalizedTrace w p (z • pull w p η) = z.re • η := by
  rw [← deRhamModuleBaseChange_tmul]
  simp [normalizedTrace, baseChange]

theorem trace_pull (p : ℕ) (η : deRhamModule ℂ A p) :
    normalizedTrace w p (pull w p η) = η := by
  simpa using trace_smul_pull w p 1 η

omit [Algebra.FormallyEtale A (Cover w)] in
private theorem two_re (z : Cover w) :
    incl w z.re + incl w z.re = z + sign w z := by
  change algebraMap A (Cover w) z.re + algebraMap A _ z.re = z + star z
  ext <;> simp

theorem pull_trace (p : ℕ) (α : deRhamModule ℂ (Cover w) p) :
    pull w p (normalizedTrace w p α) = (1/2 : ℂ) • (α + action w p α) := by
  obtain ⟨t,rfl⟩ := (baseChange w p).surjective α
  suffices h : pull w p (normalizedTrace w p (baseChange w p t)) +
      pull w p (normalizedTrace w p (baseChange w p t)) =
      baseChange w p t + action w p (baseChange w p t) by
    rw [← h, ← two_smul ℂ, smul_smul]
    norm_num
  induction t using TensorProduct.inductionOn with
  | tmul z η =>
    rw [deRhamModuleBaseChange_tmul, trace_smul_pull, pull, deRhamMap_smul,
      ← add_smul, two_re, add_smul]
    congr 1
    change sign w z • pull w p η = action w p (z • pull w p η)
    rw [action, deRhamMap_smul, ← action, action_pull]
  | add s t hs ht =>
    simp only [map_add] at *
    rw [add_add_add_comm, hs, ht, add_add_add_comm]

theorem trace_diff (p : ℕ) (α : deRhamModule ℂ (Cover w) p) :
    normalizedTrace w (p+1) (deRhamDiff ℂ _ p α) =
      deRhamDiff ℂ A p (normalizedTrace w p α) := by
  apply (Function.LeftInverse.injective (trace_pull w (p+1)))
  rw [pull_trace, show pull w (p+1) (deRhamDiff ℂ A p (normalizedTrace w p α)) =
      deRhamDiff ℂ (Cover w) p (pull w p (normalizedTrace w p α)) from deRhamMap_diff _ _ _,
    pull_trace, map_smul, map_add, action, deRhamMap_diff]

/-- An invariant cohomology class descends. Invariance may hold modulo a boundary. -/
theorem descend_closed (p : ℕ) (α : deRhamModule ℂ (Cover w) (p+1))
    (hclosed : deRhamDiff ℂ _ (p+1) α = 0)
    (θ : deRhamModule ℂ (Cover w) p) (hθ : action w (p+1) α - α = deRhamDiff ℂ _ p θ) :
    ∃ η : deRhamModule ℂ A (p+1), deRhamDiff ℂ A (p+1) η = 0 ∧
      ∃ ξ : deRhamModule ℂ (Cover w) p, pull w (p+1) η - α = deRhamDiff ℂ _ p ξ := by
  refine ⟨normalizedTrace w _ α, ?_, (1/2 : ℂ) • θ, ?_⟩
  · rw [← trace_diff, hclosed, map_zero]
  · rw [pull_trace, map_smul, ← hθ]
    module

/-- A pulled-back form is exact precisely when its downstairs representative is exact. -/
theorem exact_pull_iff (p : ℕ) (η : deRhamModule ℂ A (p+1)) :
    (∃ ξ, deRhamDiff ℂ (Cover w) p ξ = pull w (p+1) η) ↔ ∃ ζ, deRhamDiff ℂ A p ζ = η := by
  constructor
  · rintro ⟨ξ,hξ⟩
    exact ⟨normalizedTrace w p ξ, by rw [← trace_diff, hξ, trace_pull]⟩
  · rintro ⟨ζ,rfl⟩
    exact ⟨pull w p ζ, (deRhamMap_diff _ _ _).symm⟩

end CycleQ2PencilEtaleDescent


namespace CycleQ2ProtectedPencilQuotient
open HodgeComputer.CechDeRham
open CycleQ2PencilDoubleCover CycleQ2PencilEtaleDescent
open scoped TensorProduct
variable {R : Type} [CommRing R] [Algebra ℂ R] (l : R)

abbrev Down := Hyp (equation l)

scoped instance originalAlgebra : Algebra (Down l) (Original l) := (CycleQ2ProtectedPencilQuotient.pull l).toRingHom.toAlgebra

/-- The presentation over the actual downstairs equation ring. -/
def originalModel : Original l ≃ₐ[Down l] Model (equation l) where
  __ := ((identifyOriginal l).trans (presentation (equation l))).toRingEquiv
  commutes' a := by
    change toModel _ (identifyOriginal l ((identifyOriginal l).symm (inclusion _ a))) = _
    rw [AlgEquiv.apply_symm_apply, toModel_inclusion]
    rfl

theorem originalModel_pairedSign (z : Original l) :
    originalModel l (pairedSign l z) = star (originalModel l z) := by
  change presentation (equation l) (identifyOriginal l ((identifyOriginal l).symm
    (involution (equation l) (identifyOriginal l z)))) = star (presentation _ (identifyOriginal l z))
  rw [AlgEquiv.apply_symm_apply, presentation_involution]

/-- Pass to the projective chart Z0=1, then to the open where w is a unit. -/
abbrev Slice := Down l ⧸ Ideal.span {cls (equation l) (MvPolynomial.X 0) - 1}
abbrev chartW : Slice l := Ideal.Quotient.mk _ (w (equation l))
abbrev OpenRing := Localization.Away (chartW l)
abbrev openW : OpenRing l := algebraMap (Down l) (OpenRing l) (w (equation l))
abbrev OpenCover := Cover (openW l)

/-- The quadratic presentation commutes with an arbitrary change of the downstairs ring. -/
def baseChangePresentation (T : Type) [CommRing T] [Algebra (Down l) T] :
    T ⊗[Down l] Original l ≃ₐ[T] QuadraticAlgebra T (algebraMap (Down l) T (w (equation l))) 0 :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : T ≃ₐ[T] _) (originalModel l)).trans (by
    have e := QuadraticAlgebra.baseChangeEquiv T (w (equation l)) 0
    rw [map_zero] at e
    exact e)

/-- Every field-valued fiber over w=0 contains a nonzero element whose square vanishes. -/
theorem branch_fiber (k : Type) [Field k] [Algebra (Down l) k]
    (h : algebraMap (Down l) k (w (equation l)) = 0) :
    ∃ a : k ⊗[Down l] Original l, a ≠ 0 ∧ a^2 = 0 := by
  let e := baseChangePresentation l k
  let a : QuadraticAlgebra k (algebraMap (Down l) k (w (equation l))) 0 := QuadraticAlgebra.omega
  refine ⟨e.symm a, ?_, ?_⟩
  · intro ha
    have hz : a = 0 := by simpa using congrArg e ha
    have him := congrArg QuadraticAlgebra.im hz
    change (1 : k) = 0 at him
    exact one_ne_zero him
  · apply e.injective
    rw [map_pow, AlgEquiv.apply_symm_apply, map_zero]
    change (QuadraticAlgebra.omega : QuadraticAlgebra k _ 0)^2 = 0
    rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_mk]
    ext <;> simp [h]

/-- The open quadratic cover is the base change of the original protected pencil. -/
def openPresentation : OpenRing l ⊗[Down l] Original l ≃ₐ[OpenRing l] OpenCover l :=
  baseChangePresentation l (OpenRing l)

instance openEtale : Algebra.Etale (OpenRing l) (OpenCover l) := by
  apply etale
  · simpa only [map_ofNat] using (isUnit_of_invertible (2 : ℂ)).map (algebraMap ℂ (OpenRing l))
  · change IsUnit (algebraMap (Down l) (OpenRing l) (w (equation l)))
    rw [IsScalarTower.algebraMap_apply (Down l) (Slice l) (OpenRing l)]
    exact IsLocalization.Away.algebraMap_isUnit (S := OpenRing l) (chartW l)

theorem original_open_descent (p : ℕ) (α : deRhamModule ℂ (OpenCover l) (p+1))
    (hclosed : deRhamDiff ℂ _ (p+1) α = 0)
    (θ : deRhamModule ℂ (OpenCover l) p)
    (hθ : action (openW l) (p+1) α - α = deRhamDiff ℂ _ p θ) :
    ∃ η : deRhamModule ℂ (OpenRing l) (p+1), deRhamDiff ℂ _ (p+1) η = 0 ∧
      ∃ ξ : deRhamModule ℂ (OpenCover l) p,
        CycleQ2PencilEtaleDescent.pull (openW l) (p+1) η - α = deRhamDiff ℂ _ p ξ :=
  descend_closed _ _ _ hclosed θ hθ

end CycleQ2ProtectedPencilQuotient
#print axioms CycleQ2ProtectedPencilQuotient.openPresentation
#print axioms CycleQ2ProtectedPencilQuotient.original_open_descent

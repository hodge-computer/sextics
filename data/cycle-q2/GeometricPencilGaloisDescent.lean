import Proposal.GeometricPencilFiberBoundary
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Etale.Field
import HodgeComputer.Constructions.CechDeRham.Local

/-! A primitive on a finite Galois extension of the pencil function field descends.
The trace on forms acts on the field coefficient in the étale base-change isomorphism. -/
noncomputable section
namespace CycleQ2PencilGaloisDescent
open HodgeComputer.CechDeRham
open scoped TensorProduct
variable (k A B : Type) [Field k] [CharZero k] [Field A] [Field B]
  [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
  [FiniteDimensional A B] [IsGalois A B]
attribute [local instance] Algebra.FormallyEtale.of_isSeparable

private abbrev incl := IsScalarTower.toAlgHom k A B
private abbrev pull (p : ℕ) := deRhamMap (incl k A B) p
private abbrev action (σ : B ≃ₐ[A] B) (p : ℕ) :=
  deRhamMap (σ.toAlgHom.restrictScalars k) p

omit [CharZero k] [FiniteDimensional A B] [IsGalois A B] in
private theorem action_pull (σ : B ≃ₐ[A] B) (p : ℕ) (η : deRhamModule k A p) :
    action k A B σ p (pull k A B p η) = pull k A B p η := by
  change ((action k A B σ p).comp (pull k A B p)) η = _
  rw [action,pull,← deRhamMap_comp]
  have h : (σ.toAlgHom.restrictScalars k).comp (incl k A B) = incl k A B := by
    ext a
    exact σ.commutes a
  rw [h]

private abbrev bc (p : ℕ) := deRhamModuleBaseChange k A B p

def traceForm (p : ℕ) : deRhamModule k B p →ₗ[A] deRhamModule k A p :=
  (TensorProduct.lid A _).toLinearMap.comp ((TensorProduct.map
    (Algebra.trace A B) LinearMap.id).comp ((bc k A B p).symm.toLinearMap.restrictScalars A))

omit [CharZero k] [FiniteDimensional A B] in
private theorem trace_smul (p : ℕ) (z : B) (η : deRhamModule k A p) :
    traceForm k A B p (z • pull k A B p η) = Algebra.trace A B z • η := by
  rw [← deRhamModuleBaseChange_tmul]
  simp [traceForm,bc]

omit [CharZero k] in
private theorem trace_pull (p : ℕ) (η : deRhamModule k A p) :
    traceForm k A B p (pull k A B p η) = (Module.finrank A B : k) • η := by
  have h := trace_smul k A B p 1 η
  have ht : Algebra.trace A B 1 = (Module.finrank A B : A) := by
    simpa using Algebra.trace_algebraMap (R := A) (S := B) (1:A)
  simpa only [one_smul,ht,Nat.cast_smul_eq_nsmul] using h

private theorem pull_injective (p : ℕ) : Function.Injective (pull k A B p) := by
  intro x y h
  have e := congrArg (traceForm k A B p) h
  rw [trace_pull,trace_pull] at e
  exact (smul_right_injective _ (by exact_mod_cast Module.finrank_pos (R := A) (M := B) |>.ne')) e

omit [CharZero k] in
private theorem pull_trace (p : ℕ) (α : deRhamModule k B p) :
    pull k A B p (traceForm k A B p α) = ∑ σ : B ≃ₐ[A] B, action k A B σ p α := by
  obtain ⟨t,rfl⟩ := (bc k A B p).surjective α
  induction t using TensorProduct.inductionOn with
  | tmul z η =>
    rw [deRhamModuleBaseChange_tmul,trace_smul,pull,deRhamMap_smul]
    change algebraMap A B (Algebra.trace A B z) • pull k A B p η = _
    rw [trace_eq_sum_automorphisms,Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro σ _
    change _ = deRhamMap (σ.toAlgHom.restrictScalars k) p (z • pull k A B p η)
    rw [deRhamMap_smul, ← action, action_pull]
    rfl
  | add s t hs ht =>
    simp only [map_add, Finset.sum_add_distrib,hs,ht]

theorem trace_diff (p : ℕ) (α : deRhamModule k B p) :
    traceForm k A B (p+1) (deRhamDiff k B p α) = deRhamDiff k A p (traceForm k A B p α) := by
  apply pull_injective k A B (p+1)
  rw [pull_trace, show pull k A B (p+1) (deRhamDiff k A p (traceForm k A B p α)) =
    deRhamDiff k B p (pull k A B p (traceForm k A B p α)) from deRhamMap_diff _ _ _,
    pull_trace,map_sum]
  exact Finset.sum_congr rfl fun σ _ => deRhamMap_diff _ _ _

theorem exact_pull_iff (p : ℕ) (ω : deRhamModule k A (p+1)) :
    (∃ η, deRhamDiff k B p η = pull k A B (p+1) ω) ↔
      ∃ ξ, deRhamDiff k A p ξ = ω := by
  constructor
  · rintro ⟨η,h⟩
    have hn : (Module.finrank A B : k) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := A) (M := B)).ne'
    refine ⟨(Module.finrank A B : k)⁻¹ • traceForm k A B p η, ?_⟩
    rw [map_smul,← trace_diff,h,trace_pull,inv_smul_smul₀ hn]
  · rintro ⟨ξ,rfl⟩
    exact ⟨pull k A B p ξ,(deRhamMap_diff _ _ _).symm⟩

open CycleQ2PencilFiberBoundary (F spatialForm)
open CycleQ2ProtectedWeightedResidue (E)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option synthInstance.maxHeartbeats 350000 in
theorem certificate_of_galois_boundary (L : Type) [Field L] [Algebra E L]
    [FiniteDimensional E L] [IsGalois E L] :
    letI : Algebra F L := ((algebraMap E L).comp (algebraMap F E)).toAlgebra
    letI : SMul F E := (inferInstance : Algebra F E).toSMul
    letI : SMul F L := (inferInstance : Algebra F L).toSMul
    letI : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq' rfl
    (∃ η, deRhamDiff F L 2 η = deRhamMap (IsScalarTower.toAlgHom F E L) 3 (spatialForm F)) →
      HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  let : Algebra F L := ((algebraMap E L).comp (algebraMap F E)).toAlgebra
  let : SMul F E := (inferInstance : Algebra F E).toSMul
  let : SMul F L := (inferInstance : Algebra F L).toSMul
  let : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq' rfl
  intro h
  exact CycleQ2PencilFiberBoundary.certificate_of_fiber_boundary ((exact_pull_iff F E L 2 (spatialForm F)).mp h)

end CycleQ2PencilGaloisDescent
#print axioms CycleQ2PencilGaloisDescent.certificate_of_galois_boundary

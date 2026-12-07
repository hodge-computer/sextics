import HodgeComputer.Constructions.CechDeRham.Support
import Proposal.GeometricMovingCurveResidue
import Proposal.GeometricSupportedMixedComponent
import Proposal.GeometricAffineResidueEvaluation

/-! A specialized degree-six correspondence can provide the residue on the
protected chart even if the curve used to construct it has bad reduction.
The left factor may be the entire projective threefold. -/

set_option maxHeartbeats 750000
noncomputable section
namespace CycleQ2MovingCurveProjector
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HodgeComputer.CechDeRham
open CycleQ2SupportedFrame (curveCoefficient map_curveCoefficient)

section Product
variable {k : Type} [Field k] {X T : Scheme} [X.IsSeparated] [T.IsSeparated]
  (c : X ⟶ Spec (CommRingCat.of k)) (s : T ⟶ Spec (CommRingCat.of k))
  (hX : Nonempty (FinAffineCover X)) (hT : Nonempty (FinAffineCover T))
  (U : T.Opens) (hU : IsAffineOpen U)
local notation "D" => KProdData.ofPullback c s
local notation "j" => KProdHom.ofRestrictRight D U
local notation "covU" => Nonempty.intro (FinAffineCover.ofIsAffineOpen hU)
local notation "covP" => Nonempty.intro (KProdData.cover D (Classical.choice hX) (Classical.choice hT))
local notation "covPU" => Nonempty.intro (KProdData.cover (KProdData.restrictRight D U)
  (Classical.choice hX) (FinAffineCover.ofIsAffineOpen hU))

/-- Contract the left degree-three factor of a class supported away from X × U.
For a projector fixing the residue, Poincaré pairing with the residue on the
projective left factor gives the required functional. -/
def IsSupportedCoefficient (α : H_dR s hT 3) : Prop :=
  ∃ (Θ : H_dR_support (j).hP covP covPU 6) (l : H_dR c hX 3 →ₗ[k] k),
    let ξ := H_dR_support_to_H_dR (j).hP covP covPU 6 Θ
    α = curveCoefficient l (HdRTensor.proj c hX s hT 3 3 rfl
      ((H_dR_kunnethEquiv D hX hT covP 6).symm ξ))

local notation "res" => H_dR_pullback (KProdHom.hY j) covU hT 3

private theorem degreeThree_restrict (ξ : H_dR (pullback.fst c s ≫ c) covP 6)
    (hz : H_dR_pullback (j).hP covPU covP 6 ξ = 0) :
    TensorProduct.map LinearMap.id res (HdRTensor.proj c hX s hT 3 3 rfl
      ((H_dR_kunnethEquiv D hX hT covP 6).symm ξ)) = 0 := by
  let t := (H_dR_kunnethEquiv D hX hT covP 6).symm ξ
  have hξ : H_dR_kunnethMap D hX hT covP 6 t = ξ :=
    (H_dR_kunnethEquiv D hX hT covP 6).apply_symm_apply ξ
  have hnat := H_dR_kunnethMap_natural_apply j hX covU covPU hX hT covP 6 t
  rw [hξ] at hnat
  let restricted : HdRTensor c hX (U.ι ≫ s) covU 6 := fun p q h =>
    TensorProduct.map (H_dR_pullback (j).hX hX hX (Int.ofNat p))
      (H_dR_pullback (j).hY covU hT (Int.ofNat q)) (t p q h)
  have hzero : restricted = 0 := by
    apply (H_dR_kunnethMap_bijective ((D).restrictRight U) hX covU covPU 6).1
    rw [map_zero]
    exact hnat.symm.trans hz
  have h33 := congrArg (HdRTensor.proj c hX (U.ι ≫ s) covU 3 3 rfl) hzero
  change TensorProduct.map (H_dR_pullback (Category.id_comp c) hX hX 3) res
    (HdRTensor.proj c hX s hT 3 3 rfl t) = 0 at h33
  rwa [H_dR_pullback_id] at h33

/-- Restriction to U annihilates every such coefficient of bidegree (3,3). -/
theorem restrict_zero (α : H_dR s hT 3) (ha : IsSupportedCoefficient c s hX hT U hU α) :
    H_dR_pullback (f := U.ι) (sY := s) rfl covU hT 3 α = 0 := by
  obtain ⟨Θ,l,ha⟩ := ha
  let ξ := H_dR_support_to_H_dR (j).hP covP covPU 6 Θ
  have hξ := H_dR_pullback_support_to_H_dR (j).hP covP covPU 6 Θ
  have he : (res).lTensor (H_dR c hX 3) (HdRTensor.proj c hX s hT 3 3 rfl
      ((H_dR_kunnethEquiv D hX hT covP 6).symm ξ)) = 0 :=
    degreeThree_restrict c s hX hT U hU ξ hξ
  rw [ha]
  change res (curveCoefficient l _) = 0
  rw [map_curveCoefficient, he]
  simp [curveCoefficient]
end Product

attribute [local instance 2100] Algebra.toSMul

open CycleQ2AffineResidueEvaluation (specBase)
open CycleQ2AffinePatchComparison (formClass exact_of_formClass_zero_on_principal)
open CycleQ2MovingCurveDivisor (normalChart divisorEquation regularResidue)
open CycleQ2MovingCurveResidue (regularResidue_closed)
open CycleQ2ProtectedWeightedResidue (E)

/-- A supported representative of the invariant projector on the chosen fiber
only needs to have the protected class as a coefficient on the right chart. -/
def HasProtectedCoefficient (z : ℂ) (hz : Transcendental ℚ z)
    (H : MvPolynomial (Fin 3) ℂ) {X : Scheme} [X.IsSeparated]
    (c : X ⟶ Spec (CommRingCat.of ℂ)) (hX : Nonempty (FinAffineCover X)) : Prop :=
  letI : Algebra ℂ (AlgebraicClosure E) := (CycleQ2PencilAlgebraicDescent.complexScalars z hz).toAlgebra
  let A := normalChart (AlgebraicClosure E)
  let a := divisorEquation (AlgebraicClosure E) H
  IsSupportedCoefficient c (specBase ℂ A) hX ⟨FinAffineCover.ofAffine _⟩
    (PrimeSpectrum.basicOpen a) (IsAffineOpen.Spec_basicOpen (R := CommRingCat.of A) a)
    (formClass (regularResidue (AlgebraicClosure E)) (regularResidue_closed z hz))

theorem certificate_of_supported_coefficient (z : ℂ) (hz : Transcendental ℚ z)
    (H : MvPolynomial (Fin 3) ℂ) (hH : H ≠ 0) {X : Scheme} [X.IsSeparated]
    (c : X ⟶ Spec (CommRingCat.of ℂ)) (hX : Nonempty (FinAffineCover X))
    (h : HasProtectedCoefficient z hz H c hX) :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  let : Algebra ℂ (AlgebraicClosure E) := (CycleQ2PencilAlgebraicDescent.complexScalars z hz).toAlgebra
  apply CycleQ2MovingCurveDivisor.certificate_of_boundary_off z hz H hH
  let A := normalChart (AlgebraicClosure E)
  let a := divisorEquation (AlgebraicClosure E) H
  let U : (Spec (CommRingCat.of A)).Opens := PrimeSpectrum.basicOpen a
  let hU : IsAffineOpen U := IsAffineOpen.Spec_basicOpen (R := CommRingCat.of A) a
  exact exact_of_formClass_zero_on_principal a (regularResidue (AlgebraicClosure E))
    (regularResidue_closed z hz) U rfl ⟨FinAffineCover.ofIsAffineOpen hU⟩
    (restrict_zero c (specBase ℂ A) hX ⟨FinAffineCover.ofAffine _⟩ U hU _ h)

end CycleQ2MovingCurveProjector

#print axioms CycleQ2MovingCurveProjector.restrict_zero
#print axioms CycleQ2MovingCurveProjector.certificate_of_supported_coefficient

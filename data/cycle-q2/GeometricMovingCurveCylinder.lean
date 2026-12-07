import HodgeComputer.Constructions.CechDeRham.Support
import Proposal.GeometricSupportedMixedComponent
import Proposal.GeometricMovingCurveSpecialization
import Proposal.GeometricMovingCurveResidue
import Proposal.GeometricAffineResidueEvaluation
import Proposal.SeedLinkageComponents

/-! The spatial degree-three coefficients of a degree-four correspondence
supported over the swept divisor vanish on the common orbit complement. -/

noncomputable section
namespace CycleQ2MovingCurveCylinder
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HodgeComputer.CechDeRham
open CycleQ2SupportedFrame

section Cylinder
variable {C T : Scheme} [C.IsSeparated] [T.IsSeparated]
  (c : C ⟶ Spec (CommRingCat.of ℂ)) (s : T ⟶ Spec (CommRingCat.of ℂ))
  (hC : Nonempty (FinAffineCover C)) (hT : Nonempty (FinAffineCover T))
  (U : T.Opens) (hU : IsAffineOpen U)
local notation "D" => KProdData.ofPullback c s
local notation "j" => KProdHom.ofRestrictRight D U
local notation "covP" => Nonempty.intro (KProdData.cover D (Classical.choice hC) (Classical.choice hT))
local notation "covPU" => Nonempty.intro (KProdData.cover (KProdData.restrictRight D U) (Classical.choice hC)
  (FinAffineCover.ofIsAffineOpen hU))

/-- Ordinary spatial coefficient of a class with support outside C × U, averaged
over the three translates. The forget-support map is applied before the Künneth projection. -/
def averagedCylinder (g : T ⟶ T) (hg : g ≫ s = s)
    (Γ : H_dR_support (j).hP covP covPU 4) (l : H_dR c hC 1 →ₗ[ℂ] ℂ) : H_dR s hT 3 :=
  orderThreeAverage (H_dR_pullback hg hT hT 3) (curveCoefficient l
    (mixedComponent c s hC hT (H_dR_support_to_H_dR (j).hP covP covPU 4 Γ)))

/-- The linear span of the averaged spatial coefficients of supported correspondences. -/
def cylinderSpace (g : T ⟶ T) (hg : g ≫ s = s) : Submodule ℂ (H_dR s hT 3) :=
  Submodule.span ℂ (Set.range (fun v : H_dR_support (j).hP covP covPU 4 ×
    (H_dR c hC 1 →ₗ[ℂ] ℂ) => averagedCylinder c s hC hT U hU g hg v.1 v.2))

/-- Every linear combination of averaged curve coefficients is zero on an affine
open avoiding the sweep and its two translates. -/
theorem cylinder_span_vanishes (g : T ⟶ T) (hg : g ≫ s = s)
    (W : T.Opens) (hW : Nonempty (FinAffineCover W.toScheme))
    (h₀ : W ≤ U) (h₁ : W ≤ g ⁻¹ᵁ U) (h₂ : W ≤ (g ≫ g) ⁻¹ᵁ U) :
    cylinderSpace c s hC hT U hU g hg ≤
      LinearMap.ker (H_dR_pullback (f := W.ι) (sY := s) rfl hW hT 3) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨Γ,l⟩,rfl⟩
  let ξ := H_dR_support_to_H_dR (j).hP covP covPU 4 Γ
  let covU := Nonempty.intro (FinAffineCover.ofIsAffineOpen hU)
  let res := H_dR_pullback (f := U.ι) (sY := s) rfl covU hT 3
  have hξ := H_dR_pullback_support_to_H_dR (j).hP covP covPU 4 Γ
  have he : res.lTensor (H_dR c hC 1) (mixedComponent c s hC hT ξ) = 0 :=
    mixed_restrict_zero (hC := hC) (hT := hT) (hU := hU) ξ hξ
  apply averagedPullback_zero_on_subopen s hT g hg U W h₀ h₁ h₂ covU hW 3
  change res (curveCoefficient l (mixedComponent c s hC hT ξ)) = 0
  rw [map_curveCoefficient, he]
  simp [curveCoefficient]

end Cylinder

open CycleQ2AffineResidueEvaluation (specBase)
open CycleQ2AffinePatchComparison (formClass exact_of_formClass_zero_on_principal)
open CycleQ2MovingCurveDivisor (normalChart divisorEquation regularResidue)
open CycleQ2ProtectedWeightedResidue (E)

section Affine
variable {C : Scheme} [C.IsSeparated] (c : C ⟶ Spec (CommRingCat.of ℂ))
  (hC : Nonempty (FinAffineCover C))
  {A : Type} [CommRing A] [Algebra ℂ A]
local notation "T" => Spec (CommRingCat.of A)
local notation "hT" => Nonempty.intro (FinAffineCover.ofAffine T)

/-- A curve-correspondence criterion on the whole affine chart. The principal
open D(a) must avoid the support of all three terms of the average. -/
def ClassInCylinderSpan (a : A) (α : H_dR (specBase ℂ A) hT 3) : Prop :=
  ∃ (U : (T).Opens) (hU : IsAffineOpen U) (g : T ⟶ T)
    (hg : g ≫ specBase ℂ A = specBase ℂ A),
    let W : (T).Opens := PrimeSpectrum.basicOpen a
    ((g ≫ g) ≫ g = 𝟙 T) ∧ W ≤ U ∧ W ≤ g ⁻¹ᵁ U ∧ W ≤ (g ≫ g) ⁻¹ᵁ U ∧
    α ∈ cylinderSpace c (specBase ℂ A) hC hT U hU g hg

/-- The class of the given regular three-form belongs to the supported span. -/
def InCylinderSpan (a : A) (ω : deRhamModule ℂ A 3) (hω : deRhamDiff ℂ A 3 ω = 0) : Prop :=
  ClassInCylinderSpan c hC a (formClass ω hω)

/-- A comparison with a supported relative class may be verified after clearing a
parameter denominator, even when that denominator vanishes on the chosen fiber. -/
theorem inCylinderSpan_of_generic_cycle (a : A) (ω : deRhamModule ℂ A 3)
    (hω : deRhamDiff ℂ A 3 ω = 0)
    {V : Type} [AddCommGroup V] [Module ℂ V] [Module (Polynomial ℂ) V]
    [IsScalarTower ℂ (Polynomial ℂ) V] (D : V →ₗ[ℂ] V)
    (hD : ∀ v : V, D (Polynomial.X (R := ℂ) • v) = v + Polynomial.X (R := ℂ) • D v)
    (sp : V →ₗ[ℂ] H_dR (specBase ℂ A) hT 3)
    (hsp : ∀ v : V, sp (Polynomial.X (R := ℂ) • v) = 0) (x y : V)
    (hxy : ∃ p : Polynomial ℂ, p ≠ 0 ∧ p • (x-y) = 0)
    (hx : sp x = formClass ω hω) (hy : ClassInCylinderSpan c hC a (sp y)) :
    InCylinderSpan c hC a ω hω := by
  change ClassInCylinderSpan c hC a (formClass ω hω)
  rw [← hx, CycleQ2MovingCurveSpecialization.specialize_of_generic_equality D hD sp hsp x y hxy]
  exact hy

theorem exact_off_of_cylinder_span (a : A) (ω : deRhamModule ℂ A 3)
    (hω : deRhamDiff ℂ A 3 ω = 0) (h : InCylinderSpan c hC a ω hω) :
    ∃ η, deRhamDiff ℂ (Localization.Away a) 2 η =
      deRhamMap (IsScalarTower.toAlgHom ℂ A (Localization.Away a)) 3 ω := by
  obtain ⟨U,hU,g,hg,_,h₀,h₁,h₂,hm⟩ := h
  let W : (T).Opens := PrimeSpectrum.basicOpen a
  let hW := Nonempty.intro (FinAffineCover.ofIsAffineOpen (IsAffineOpen.Spec_basicOpen (R := CommRingCat.of A) a))
  exact exact_of_formClass_zero_on_principal a ω hω W rfl hW
    (cylinder_span_vanishes c (specBase ℂ A) hC hT U hU g hg W hW h₀ h₁ h₂ hm)

end Affine

attribute [local instance 2100] Algebra.toSMul

open CycleQ2MovingCurveResidue (averagedVertex averaged_vertex_eq regularResidue_closed)
open CycleQ2LinkageComponentAlgebra (complexRoot complexRoot_cube)

/-- The one remaining comparison on the chosen fiber: the normalized average
belongs to the span of the spatial curve coefficients on the whole normal chart. -/
def ProtectedInCylinderSpan (z : ℂ) (hz : Transcendental ℚ z)
    (H : MvPolynomial (Fin 3) ℂ) {C : Scheme} [C.IsSeparated]
    (c : C ⟶ Spec (CommRingCat.of ℂ)) (hC : Nonempty (FinAffineCover C)) : Prop :=
  letI : Algebra ℂ (AlgebraicClosure E) := (CycleQ2PencilAlgebraicDescent.complexScalars z hz).toAlgebra
  let M := AlgebraicClosure E
  let h := averaged_vertex_eq z hz complexRoot complexRoot_cube
  InCylinderSpan c hC (divisorEquation M H) (averagedVertex M z complexRoot)
    ((congrArg (deRhamDiff ℂ (normalChart M) 3) h).trans (regularResidue_closed z hz))

private theorem replace_form {A : Type} [CommRing A] [Algebra ℂ A] {C : Scheme} [C.IsSeparated]
    {c : C ⟶ Spec (CommRingCat.of ℂ)} {hC : Nonempty (FinAffineCover C)} {a : A}
    {ω ν : deRhamModule ℂ A 3} {hω : deRhamDiff ℂ A 3 ω = 0} {hν : deRhamDiff ℂ A 3 ν = 0}
    (he : ω = ν) (h : InCylinderSpan c hC a ω hω) : InCylinderSpan c hC a ν hν := by
  subst ν
  exact h

/-- Membership of the protected averaged residue in the supported cylinder span
on a single transcendental complex fiber yields the original certificate. -/
theorem certificate_of_moving_curve_span (z : ℂ) (hz : Transcendental ℚ z)
    (H : MvPolynomial (Fin 3) ℂ) (hH : H ≠ 0)
    {C : Scheme} [C.IsSeparated] (c : C ⟶ Spec (CommRingCat.of ℂ))
    (hC : Nonempty (FinAffineCover C)) (hm : ProtectedInCylinderSpan z hz H c hC) :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  let : Algebra ℂ (AlgebraicClosure E) := (CycleQ2PencilAlgebraicDescent.complexScalars z hz).toAlgebra
  apply CycleQ2MovingCurveDivisor.certificate_of_boundary_off z hz H hH
  apply exact_off_of_cylinder_span c hC _ _ (regularResidue_closed z hz)
  exact replace_form (averaged_vertex_eq z hz complexRoot complexRoot_cube) hm

end CycleQ2MovingCurveCylinder

#print axioms CycleQ2MovingCurveCylinder.cylinder_span_vanishes
#print axioms CycleQ2MovingCurveCylinder.certificate_of_moving_curve_span

#print axioms CycleQ2MovingCurveCylinder.inCylinderSpan_of_generic_cycle

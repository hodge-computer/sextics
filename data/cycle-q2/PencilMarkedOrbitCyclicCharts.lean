import Proposal.GeometricLiteralOrbitAction
import Proposal.PencilMarkedOrbitGradedRestriction
import Proposal.PencilMarkedOrbitCurveKernel

/-! The cyclic projective automorphism pulls back each homogeneous chart
section by the diagonal action, divided by the character of its denominator. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2PencilMarkedOrbitCyclicCharts
open CategoryTheory Opposite AlgebraicGeometry MvPolynomial HomogeneousLocalization
  CycleQ2SeedCyclicLocalization CycleQ2GeometricSeedNormalIdeals CycleQ2SeedTrace CycleQ2NormalConnecting CycleQ2GeometricCartierNormalLift CycleQ2CartierSurfaceGrading
  CycleQ2GeometricSurfaceDehomogenizedCharts CycleQ2SurfaceCoordinateSections
  CycleQ2SeedProjectiveImageCocycle CycleQ2SeedCyclicAction CycleQ2LiteralOrbitAction
  CycleQ2PencilMarkedOrbitDivisorCharts
variable (z : ℂ) (hz : z^3=1)
abbrev σ := closedProjectiveAction z hz
abbrev den (i : Fin 3) := surfaceQuotient 57 1 (X i.succ.castSucc)
abbrev f := surfaceGradedAction z hz
abbrev hf := cyclic_irrelevant_le_map (f z hz) (surfaceAction_cube z hz)

def charUnit (i : Fin 3) : ℂˣ := (show IsUnit (baseScalars z i) by
  fin_cases i
  · exact (cube_root_isUnit z hz).pow 2
  · exact cube_root_isUnit z hz
  · exact isUnit_one).unit
abbrev qC : ℂ →+* SurfaceRing 57 1 := (surfaceQuotient 57 1).comp C
abbrev c (i : Fin 3) := Units.map qC.toMonoidHom (charUnit z hz i)
theorem coord_action (i : Fin 3) : polynomialAction z (X i.succ.castSucc) =
    C (charUnit z hz i).val * X i.succ.castSucc := by
  rw [polynomialAction_X,show (charUnit z hz i).val = baseScalars z i from IsUnit.unit_spec _]
  fin_cases i <;> simp [actionValues,baseScalars]

theorem den_action (i : Fin 3) : f z hz (den i) = den i * (c z hz i).val := by
  change surfaceQuotient 57 1 (polynomialAction z (X i.succ.castSucc)) = _
  rw [coord_action z hz,map_mul,mul_comm]
  rfl

theorem stable (i : Fin 3) : (σ z hz).hom ⁻¹ᵁ Patch i = Patch i :=
  CycleQ2PencilMarkedOrbitGradedRestriction.preimage _ (f z hz) (hf z hz) _ _ (den_action z hz i)

def pulled (A : Chart) : Chart := ⟨(σ z hz).hom ⁻¹ᵁ A.V,A.i,
  ((σ z hz).hom.preimage_mono A.within).trans (stable z hz A.i).le⟩
abbrev polySection (A : Chart) := polynomialSection A.i A.V A.within

def adjusted (i : Fin 3) (n : ℕ) (p : WeightedPoly) : WeightedPoly :=
  polynomialAction z p * C (((charUnit z hz i)⁻¹).val ^ n)

private theorem adjusted_mem (i : Fin 3) (n : ℕ) (p : WeightedPoly) (hp : p.IsWeightedHomogeneous weight n) :
    (adjusted z hz i n p).IsWeightedHomogeneous weight n := by
  unfold adjusted
  simpa only [add_zero] using (polynomialAction_weighted z hp).mul (isWeightedHomogeneous_C weight (((charUnit z hz i)⁻¹).val ^ n))

private theorem full_section (i : Fin 3) (n : ℕ) (p : WeightedPoly) (hp : p.IsWeightedHomogeneous weight n) :
    polynomialSection i (Patch i) le_rfl p = Proj.awayToSection (surfaceGrade 57 1) (den i)
      (homogeneousFraction 57 1 i.succ n p hp) :=
  (coordinatePolynomialSection_fraction 57 1 i.succ (Patch i) le_rfl n p hp).trans
    (ConcreteCategory.congr_hom (Surface.presheaf.map_id (op (Patch i))) _)

theorem full_action (i : Fin 3) (n : ℕ) (p : WeightedPoly) (hp : p.IsWeightedHomogeneous weight n) :
    (σ z hz).hom.appLE (Patch i) (Patch i) (stable z hz i).ge (polynomialSection i (Patch i) le_rfl p) =
      polynomialSection i (Patch i) le_rfl (adjusted z hz i n p) := by
  let u := c z hz i
  have hc (a : ℂ) : qC a ∈ surfaceGrade 57 1 0 := surfaceQuotient_mem_grade 57 1 (isWeightedHomogeneous_C weight a)
  have h := CycleQ2PencilMarkedOrbitGradedRestriction.fraction _ (f z hz) (hf z hz) (den i) u
    (den_action z hz i) (coordinate_mem_grade 57 1 i.succ) (hc _) (hc _) n (surfaceQuotient 57 1 p)
    (by simpa using surfaceQuotient_mem_grade 57 1 hp)
  rw [full_section i n p hp,full_section i n _ (adjusted_mem z hz i n p hp)]
  refine h.trans (congrArg (Proj.awayToSection _ (den i)) ?_)
  apply HomogeneousLocalization.val_injective
  simp only [homogeneousFraction,Away.val_mk]
  apply congrArg₂ Localization.mk _ rfl
  change surfaceQuotient 57 1 (polynomialAction z p) * (qC _) ^ n =
    surfaceQuotient 57 1 (polynomialAction z p * C (_ ^ n))
  rw [map_mul,←map_pow qC]
  rfl

theorem section_action (A : Chart) (n : ℕ) (p : WeightedPoly) (hp : p.IsWeightedHomogeneous weight n) :
    (σ z hz).hom.app A.V (polySection A p) = polySection (pulled z hz A) (adjusted z hz A.i n p) := by
  let τ := (σ z hz).hom
  let B := pulled z hz A
  let s := polynomialSection A.i (Patch A.i) le_rfl p
  have h₁ := ConcreteCategory.congr_hom (τ.map_appLE (V := τ ⁻¹ᵁ A.V) le_rfl (homOfLE A.within).op) s
  have h₂ := ConcreteCategory.congr_hom (τ.appLE_map (stable z hz A.i).ge (homOfLE B.within).op) s
  have h₀ := polynomialSection_restrict A.i (Patch A.i) A.V A.within le_rfl p
  calc
    _ = τ.appLE A.V B.V le_rfl (Surface.presheaf.map (homOfLE A.within).op s) := (congrArg (τ.app A.V) h₀.symm).trans
      (ConcreteCategory.congr_hom (τ.app_eq_appLE (U := A.V)) _)
    _ = _ := h₁.trans h₂.symm
    _ = _ := (congrArg (Surface.presheaf.map (homOfLE B.within).op) (full_action z hz A.i n p hp)).trans
      (polynomialSection_restrict A.i (Patch A.i) B.V B.within le_rfl _)

end CycleQ2PencilMarkedOrbitCyclicCharts
#print axioms CycleQ2PencilMarkedOrbitCyclicCharts.section_action

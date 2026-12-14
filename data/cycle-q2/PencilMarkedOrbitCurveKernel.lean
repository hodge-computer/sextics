import Proposal.PencilMarkedOrbitDivisorLine
import Proposal.GeometricSurfaceCurveCharts

/-! The unshifted component of the pole quotient is defined by the kernel
of the actual closed immersion, on all three projective coordinate charts. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2PencilMarkedOrbitCurveKernel
open CategoryTheory Opposite AlgebraicGeometry HomogeneousLocalization MvPolynomial
  CycleQ2SeedTrace CycleQ2NormalConnecting
  CycleQ2GeometricSeedNormalIdeals CycleQ2GeometricCartierNormalLift CycleQ2CartierSurfaceGrading
  CycleQ2GeometricSurfaceCurveCharts CycleQ2GeometricSurfaceDehomogenizedCharts
  CycleQ2GeometricProjectiveCurve CycleQ2SeedProjectiveImageChart CycleQ2SeedProjectiveImageCocycle
  CycleQ2SurfaceCoordinateSections CycleQ2SeedOrbitDivisor CycleQ2PencilMarkedOrbitChartQuotient
  CycleQ2PencilMarkedOrbitDivisorCharts
open CycleQ2GeometricLiteralSurface (curveToSurface substitute_homogeneous)
abbrev full (i : Fin 3) : Chart := ⟨Patch i,i,le_rfl⟩

private theorem equation_weight (a : Fin 3) : ∃ d, (curveEquations 57 1 a).IsWeightedHomogeneous weight d := by
  fin_cases a
  · exact ⟨2,originalF1_homogeneous 57⟩
  · exact ⟨2,originalF2_homogeneous⟩
  · exact ⟨3,thetaH_homogeneous 1⟩

private theorem of_fraction (i : Fin 3) (n : ℕ) (p : WeightedPoly) (hp : p.IsWeightedHomogeneous weight n) :
    chartSectionMap i (Patch i) le_rfl (affinePolynomial i p) =
      Proj.awayToSection (surfaceGrade 57 1) (surfaceQuotient 57 1 (X i.succ.castSucc))
        (homogeneousFraction 57 1 i.succ n p hp) := by
  have e := coordinatePolynomialSection_fraction 57 1 i.succ (Patch i) le_rfl n p hp
  exact e.trans (ConcreteCategory.congr_hom (Surface.presheaf.map_id (op (Patch i))) _)

private theorem image_fraction (i : Fin 3) (n : ℕ) (p : WeightedPoly) (hp : p.IsWeightedHomogeneous weight n) :
    coordinateSectionMap 57 1 i.succ (Proj.awayToSection (surfaceGrade 57 1) (surfaceQuotient 57 1 (X i.succ.castSucc))
      (homogeneousFraction 57 1 i.succ n p hp)) =
    Proj.awayToSection (curveGrade 57 1) (curveMap 57 1 (X i.succ))
      (CycleQ2GeometricDehomogenizedCharts.homogeneousFraction 57 1 i.succ n (substitute p) (substitute_homogeneous hp)) :=
  (coordinateSectionMap_awayToSection 57 1 i.succ (homogeneousFraction 57 1 i.succ n p hp)).trans
    (congrArg (Proj.awayToSection (curveGrade 57 1) (curveMap 57 1 (X i.succ)))
      (coordinateCurveMap_homogeneousFraction 57 1 i.succ n p hp))

private theorem kills_equation (i : Fin 3) (k : Fin 3) :
    coordinateSectionMap 57 1 i.succ (chartSectionMap i (Patch i) le_rfl (affinePolynomial i (curveEquations 57 1 k))) = 0 := by
  let p := curveEquations 57 1 k
  obtain ⟨d,hd⟩ := equation_weight k
  have hz : curveMap 57 1 (substitute p) = 0 :=
    (CycleQ2ActualCurveQuotient.ambientCurveMap_kernel 57 1).ge (curveEquation_mem 57 1 k)
  have h0 : CycleQ2GeometricDehomogenizedCharts.homogeneousFraction 57 1 i.succ d (substitute p)
        (substitute_homogeneous hd) = 0 := by
    apply HomogeneousLocalization.val_injective
    simp only [CycleQ2GeometricDehomogenizedCharts.homogeneousFraction_val,hz,map_zero,zero_mul,HomogeneousLocalization.val_zero]
  exact (congrArg (coordinateSectionMap 57 1 i.succ) (of_fraction i d p hd)).trans
    ((image_fraction i d p hd).trans ((congrArg (Proj.awayToSection (curveGrade 57 1) (curveMap 57 1 (X i.succ))) h0).trans (map_zero _)))

private theorem part_ideal (i : Fin 3) : part (full i) 0 = (originalAffineCurveIdeal i).map
    (chartSectionMap i (Patch i) le_rfl) := by
  change (originalCurveTranslateIdeal i 1).map _ = _
  rw [originalCurveTranslateIdeal_one]

private theorem to_kernel (i : Fin 3) : part (full i) 0 ≤ RingHom.ker (coordinateSectionMap 57 1 i.succ) := by
  rw [part_ideal,originalAffineCurveIdeal]
  change (((ambientCurveIdeal 57 1).map _).map _).map _ ≤ _
  rw [Ideal.map_map,Ideal.map_map,ambientCurveIdeal,Ideal.map_span,←Set.range_comp]
  apply Ideal.span_le.mpr
  rintro _ ⟨k,rfl⟩
  exact kills_equation i k

private theorem of_kernel (i : Fin 3) : RingHom.ker (coordinateSectionMap 57 1 i.succ) ≤ part (full i) 0 := by
  intro s hs
  let e := Proj.basicOpenIsoAway (surfaceGrade 57 1) (surfaceQuotient 57 1 (X i.succ.castSucc))
    (coordinate_mem_grade 57 1 i.succ) (by decide)
  obtain ⟨z,rfl⟩ := e.commRingCatIsoToRingEquiv.surjective s
  obtain ⟨n,a,ha,rfl⟩ := Away.mk_surjective (surfaceGrade 57 1) (coordinate_mem_grade 57 1 i.succ) z
  obtain ⟨p,hp,rfl⟩ := ha
  have hp' : p.IsWeightedHomogeneous weight n := by simpa using hp
  let f := homogeneousFraction 57 1 i.succ n p hp'
  change coordinateSectionMap 57 1 i.succ (Proj.awayToSection _ _ f) = 0 at hs
  have hs' := (image_fraction i n p hp').symm.trans hs
  let ec := Proj.basicOpenIsoAway (curveGrade 57 1) (curveMap 57 1 (X i.succ))
    (CycleQ2GeometricProjectiveCurve.coordinate_mem_grade 57 1 i.succ) (by decide)
  have hz := ec.commRingCatIsoToRingEquiv.map_eq_zero_iff.mp hs'
  have hv := congrArg HomogeneousLocalization.val hz
  rw [CycleQ2GeometricDehomogenizedCharts.homogeneousFraction, Away.val_mk,Localization.mk_eq_mk',
    HomogeneousLocalization.val_zero, IsLocalization.mk'_eq_zero_iff] at hv
  obtain ⟨⟨_,m,rfl⟩,hm⟩ := hv
  let a := surfaceQuotient 57 1 (X i.succ.castSucc)^m * surfaceQuotient 57 1 p
  have mem : a ∈ curveIdealOnSurface 57 1 := by
    rw [←CycleQ2ActualCurveQuotient.surfaceToCurve_kernel]
    change CycleQ2GeometricLiteralSurface.curveGradedMap 57 1 a = 0
    change CycleQ2GeometricLiteralSurface.curveGradedMap 57 1 (_ ^ m * _) = 0
    rw [map_mul,map_pow]
    exact (congrArg₂ (· * ·) (congrArg (· ^ m) (curveGradedMap_coordinate 57 1 i.succ))
      (curveGradedMap_quotient 57 1 p)).trans hm
  have he := Ideal.mem_map_of_mem (surfaceToDehomogenized 57 1 i.succ) mem
  change surfaceToDehomogenized 57 1 i.succ a ∈ originalAffineCurveIdeal i at he
  simp only [a,map_mul,map_pow,surfaceToDehomogenized_self,one_pow,one_mul] at he
  rw [part_ideal]
  change Proj.awayToSection _ _ f ∈ _
  rw [←of_fraction i n p hp']
  exact Ideal.mem_map_of_mem _ he

theorem chart_kernel (i : Fin 3) : part (full i) 0 = RingHom.ker ((curveToSurface 57 1).app (Patch i)).hom :=
  (le_antisymm (to_kernel i) (of_kernel i)).trans (coordinateSectionMap_ker 57 1 i.succ)

abbrev original := curveToSurface 57 1
private instance : IsClosedImmersion original := CycleQ2ProjectiveClosedImmersion.curveToSurface_isClosedImmersion 57 1

private theorem full_affine (i : Fin 3) : IsAffineOpen (Patch i) :=
  Proj.isAffineOpen_basicOpen (surfaceGrade 57 1) (surfaceQuotient 57 1 (X i.succ.castSucc))
    (coordinate_mem_grade 57 1 i.succ) (by decide)

theorem affine_kernel (A : Chart) (hA : IsAffineOpen A.V) :
    part A 0 = RingHom.ker (original.app A.V).hom := by
  let V : Surface.affineOpens := ⟨Patch A.i,full_affine A.i⟩
  let W : Surface.affineOpens := ⟨A.V,hA⟩
  have h : W ≤ V := A.within
  have H := original.ker.map_ideal h
  rw [original.ker_apply V,original.ker_apply W] at H
  exact (CycleQ2PencilMarkedOrbitOverlapNormal.component_res A.i A.i (Patch A.i) le_rfl A.within A.within 0).symm.trans
    ((congrArg (Ideal.map (CycleQ2PencilMarkedOrbitOverlapNormal.resMap (Patch A.i) A.within)) (chart_kernel A.i)).trans H)

def curveSections (A : Chart) (hA : IsAffineOpen A.V) :
    (scalar A ⧸ part A 0) ≃+* Γ(projectiveCurve 57 1, original ⁻¹ᵁ A.V) :=
  (Ideal.quotEquivOfEq (affine_kernel A hA)).trans
    (RingHom.quotientKerEquivOfSurjective (original.app_surjective A.V hA))

theorem curveSections_mk (A : Chart) (hA : IsAffineOpen A.V) (r : scalar A) :
    curveSections A hA (Ideal.Quotient.mk _ r) = original.app A.V r := rfl

end CycleQ2PencilMarkedOrbitCurveKernel
#print axioms CycleQ2PencilMarkedOrbitCurveKernel.curveSections

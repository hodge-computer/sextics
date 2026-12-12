import Proposal.GeometricAffineExteriorAcyclicity

/-! Ordinary forms, the four-open total complex and the top de Rham trace on the torus of the
literal seed threefold, moved unchanged out of `GeometricAffineExteriorAcyclicity.lean`.

Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/

/-! Ordinary forms on the actual four-open torus.  The coefficient
equivalence below is the original scheme-section pullback followed by
the original cubic localization, with its complex algebra structure
verified on the native chart coefficients. -/

noncomputable section
namespace CycleQ2LiteralTorusOrdinaryForms

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open CycleQ2LiteralThreefoldFirstDifferential (X structural coeff)
open CycleQ2LiteralThreefoldTopTrace (Face Torus faceSectionEquiv face_affine)
open CycleQ2LiteralThreefoldCubicSectionComparison (toCubicSections
  toCubicSections_chartAlgebraMap)
open CycleQ2LiteralThreefoldCubicCoordinates (LocalCubic localizedMap)
open CycleQ2HodgeTwistLocalization (inverted)
open CycleQ2GeometricSectionDifferentials (sectionAlgebra)
open CycleQ2LiteralIntrinsicExterior (Literal canonicalAffineSections toExterior_bijective)
open CycleQ2WeightedCoordinateExterior (Form)
open CycleQ2ExteriorSectionNaturality (exteriorDifferentialMap)
open CycleQ2OrdinaryExteriorSections (toExterior)

local instance sectionAlgebraΓ (W : X.Opens) : Algebra ℂ Γ(X,W) :=
  sectionAlgebra X.sheaf coeff W

local instance sectionAlgebraS (W : X.Opens) :
    Algebra ℂ (CycleQ2GeometricSectionDifferentials.SectionRing X.sheaf W) :=
  sectionAlgebra X.sheaf coeff W

local instance literalSectionModule (n : ℕ) (W : X.Opens) :
    Module (CycleQ2GeometricSectionDifferentials.SectionRing X.sheaf W)
      ((Literal n).obj.obj (op W)) :=
  ((CycleQ2OrdinaryExteriorSections.Exterior X.sheaf coeff n).val.obj (op W)).isModule

local instance literalSectionModuleΓ (n : ℕ) (W : X.Opens) :
    Module Γ(X,W) ((Literal n).obj.obj (op W)) :=
  literalSectionModule n W

local instance exteriorSectionModule (n : ℕ) (W : X.Opens) :
    Module (CycleQ2GeometricSectionDifferentials.SectionRing X.sheaf W)
      ((CycleQ2OrdinaryExteriorSections.Exterior X.sheaf coeff n).val.obj (op W)) :=
  ((CycleQ2OrdinaryExteriorSections.Exterior X.sheaf coeff n).val.obj (op W)).isModule

/-- The actual section equivalence is complex-linear because its
commuting square is already proved on the original affine chart. -/
def sectionEquiv (i : Fin 4) (S : Finset (Fin 4)) (hi : i ∈ S) :
    letI := sectionAlgebra X.sheaf coeff (Face S)
    Γ(X,Face S) ≃ₐ[ℂ] LocalCubic i (inverted i S) := by
  letI := sectionAlgebra X.sheaf coeff (Face S)
  refine AlgEquiv.ofRingEquiv
    (f := (faceSectionEquiv S).trans (toCubicSections i S hi)) ?_
  intro a
  change toCubicSections i S hi (faceSectionEquiv S
    (algebraMap ℂ Γ(X,Face S) a)) = algebraMap ℂ (LocalCubic i (inverted i S)) a
  have h := toCubicSections_chartAlgebraMap i S hi
    (algebraMap ℂ (CycleQ2LiteralAbelJacobiContraction.T i) a)
  simp only [AlgHom.commutes] at h
  exact h

theorem sectionEquiv_chart (i : Fin 4) (S : Finset (Fin 4)) (hi : i ∈ S)
    (a : CycleQ2LiteralAbelJacobiContraction.T i) :
    sectionEquiv i S hi
      (CycleQ2LiteralThreefoldHodgeCech.chartAlgebraMap i (Face S) (Finset.inf_le hi) a) =
        localizedMap i (inverted i S) a :=
  toCubicSections_chartAlgebraMap i S hi a

abbrev Cubic := LocalCubic 0 (inverted 0 Finset.univ)
abbrev nativeMap := localizedMap 0 (inverted 0 Finset.univ)

private theorem torus_affine : IsAffineOpen Torus := face_affine Finset.univ (by simp)

local instance : Algebra ℂ Γ(X,Torus) := sectionAlgebra X.sheaf coeff Torus

def torusEquiv : Γ(X,Torus) ≃ₐ[ℂ] Cubic := sectionEquiv 0 Finset.univ (Finset.mem_univ 0)

/-- Every ordinary form on the cubic localization is realized as an
actual exterior sheaf section, and every such section is obtained. -/
def realize (n : ℕ) : Form ℂ Cubic n ≃+ (Literal n).obj.obj (op Torus) :=
  (CycleQ2AffineExteriorForms.extAlgEquiv ℂ torusEquiv.symm n).trans
    (canonicalAffineSections torus_affine n).toAddEquiv

theorem realize_apply (n : ℕ) (ω : Form ℂ Cubic n) :
    realize n ω = toExterior X.sheaf coeff Torus n
      (exteriorDifferentialMap torusEquiv.symm.toAlgHom n ω) := rfl

theorem realize_smul (n : ℕ) (a : Cubic) (ω : Form ℂ Cubic n) :
    realize n (a • ω) = torusEquiv.symm a • realize n ω := by
  rw [realize_apply, map_smulₛₗ]
  exact (toExterior X.sheaf coeff Torus n).map_smul' _ _

private theorem native_coefficient_map : torusEquiv.symm.toAlgHom.comp nativeMap =
    CycleQ2LiteralThreefoldHodgeCech.chartAlgebraMap 0 Torus
      (Finset.inf_le (Finset.mem_univ 0)) := by
  ext a
  apply torusEquiv.injective
  rw [AlgHom.comp_apply]
  refine (torusEquiv.apply_symm_apply (nativeMap a)).trans ?_
  exact (sectionEquiv_chart 0 Finset.univ (Finset.mem_univ 0) a).symm

/-- The realization of an original affine chart form is its actual
chart section; this fixes the coefficient and orientation normalization. -/
theorem realize_native (n : ℕ)
    (ω : Form ℂ (CycleQ2LiteralAbelJacobiContraction.T 0) n) :
    realize n (exteriorDifferentialMap nativeMap n ω) =
      CycleQ2ChartExteriorBinding.chartExteriorSheafSection
        (CycleQ2LiteralAmbientCharts.fixedChart 0).symm structural
        (by simpa only [Iso.symm_inv, ← Category.assoc,
          CycleQ2LiteralAmbientCharts.chartInclusion] using
            CycleQ2LiteralAmbientCharts.chartInclusion_overComplex 0)
        n (Over.mk (homOfLE (Finset.inf_le (Finset.mem_univ 0)))) ω := by
  rw [realize_apply]
  change toExterior X.sheaf coeff Torus n
    (CycleQ2ExactFrameThreeDeRham.exteriorPullback torusEquiv.symm.toAlgHom n
      (CycleQ2ExactFrameThreeDeRham.exteriorPullback nativeMap n ω)) = _
  rw [← CycleQ2AffineDeRhamFunctorial.exteriorPullback_comp, native_coefficient_map]
  exact CycleQ2ChartExteriorBinding.exteriorSectionLift_differentialMap
    X.sheaf coeff CycleQ2LiteralThreefoldFirstDifferential.OneModule
    (CycleQ2GeometricDifferentialSheaf.universalDifferential X.sheaf coeff) Torus
    _ _ (RingHom.id _) (fun _ => rfl)
    (CycleQ2LiteralThreefoldHodgeCech.chartAlgebraMap 0 Torus
      (Finset.inf_le (Finset.mem_univ 0))) (fun _ => rfl) n ω

/-- Exact two-wedges on the original localized cubic are differentiated
by the original sheaf differential. -/
theorem realize_d_pair (a b c : Cubic) :
    CycleQ2LiteralThreefoldSecondDifferential.secondDifferential.hom.app (op Torus)
      (realize 2 (a • exteriorPower.ιMulti Cubic 2
        ![KaehlerDifferential.D ℂ Cubic b, KaehlerDifferential.D ℂ Cubic c])) =
      realize 3 (exteriorPower.ιMulti Cubic 3
        ![KaehlerDifferential.D ℂ Cubic a, KaehlerDifferential.D ℂ Cubic b,
          KaehlerDifferential.D ℂ Cubic c]) := by
  let φ := torusEquiv.symm.toAlgHom
  have hpair : exteriorDifferentialMap φ 2
      (exteriorPower.ιMulti Cubic 2
        ![KaehlerDifferential.D ℂ Cubic b, KaehlerDifferential.D ℂ Cubic c]) =
      exteriorPower.ιMulti Γ(X,Torus) 2
        ![KaehlerDifferential.D ℂ Γ(X,Torus) (φ b),
          KaehlerDifferential.D ℂ Γ(X,Torus) (φ c)] := by
    rw [CycleQ2ExteriorSectionNaturality.exteriorDifferentialMap_wedge]
    congr 1
    funext j
    fin_cases j <;> apply CycleQ2GeometricAffineOverlap.differentialMap_D
  have htriple : exteriorDifferentialMap φ 3
      (exteriorPower.ιMulti Cubic 3
        ![KaehlerDifferential.D ℂ Cubic a, KaehlerDifferential.D ℂ Cubic b,
          KaehlerDifferential.D ℂ Cubic c]) =
      exteriorPower.ιMulti Γ(X,Torus) 3
        ![KaehlerDifferential.D ℂ Γ(X,Torus) (φ a),
          KaehlerDifferential.D ℂ Γ(X,Torus) (φ b),
          KaehlerDifferential.D ℂ Γ(X,Torus) (φ c)] := by
    rw [CycleQ2ExteriorSectionNaturality.exteriorDifferentialMap_wedge]
    congr 1
    funext j
    fin_cases j <;> apply CycleQ2GeometricAffineOverlap.differentialMap_D
  rw [realize_apply, realize_apply, map_smulₛₗ, hpair, htriple]
  exact CycleQ2LiteralIntrinsicExterior.secondDifferential_exact_wedge Torus (φ a) (φ b) (φ c)

end CycleQ2LiteralTorusOrdinaryForms
end

#print axioms CycleQ2LiteralTorusOrdinaryForms.sectionEquiv_chart
#print axioms CycleQ2LiteralTorusOrdinaryForms.realize_native
#print axioms CycleQ2LiteralTorusOrdinaryForms.realize_d_pair

noncomputable section
namespace CycleQ2LiteralTorusOrdinaryForms

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open CycleQ2LiteralThreefoldFirstDifferential (X structural coeff)
open CycleQ2LiteralThreefoldTopTrace (Torus faceSectionEquiv)
open CycleQ2GeometricHodgeThreefoldIncidence (literalEval literal_vertex_unit)
open CycleQ2GeometricHodgeThreefold (threefold coordinateOpen)
open CycleQ2HodgeTwistCech (sections negativeExponent)
open CycleQ2HodgeTwistLocalization (inverted intersectionCoordinates localizationOffset)
open CycleQ2HodgeTwistDehom (chartCoordinates exponentEquiv)
open CycleQ2HodgeTwistCubicFaces (structureCoordinates)
open CycleQ2LiteralThreefoldCubicSectionComparison (toCubicSections)
open CycleQ2LiteralThreefoldCanonicalFrame (canonicalIso)
open CycleQ2LiteralThreefoldChartVolume (chartVolume)
open CycleQ2LiteralThreefoldChartVolumeFrame (chartVolumeEquiv)
open CycleQ2ExteriorSectionNaturality (exteriorDifferentialMap)
open CycleQ2GeometricSectionDifferentials (sectionAlgebra)

local instance : Algebra ℂ Γ(X,Torus) := sectionAlgebra X.sheaf coeff Torus

private theorem intersection_top_coefficient (p : sections ℂ 0 Finset.univ) :
    (CycleQ2SeedCechLocalization.localizationToLaurent ℂ (inverted 0 Finset.univ)
      (intersectionCoordinates ℂ 0 Finset.univ 0 (Finset.mem_univ 0) p 2)).coeff
        (fun _ => -1) = p.val 2 negativeExponent := by
  let e : {e : CycleQ2HodgeTwistCech.Exp //
      CycleQ2HodgeTwistCech.Allowed 0 Finset.univ 2 e} :=
    ⟨negativeExponent, by unfold CycleQ2HodgeTwistCech.Allowed; decide⟩
  let d := exponentEquiv 0 2 0 Finset.univ (Finset.mem_univ 0) e
  have h := DFunLike.congr_fun
    ((localizationOffset ℂ 0 Finset.univ).apply_symm_apply
      (chartCoordinates 0 0 Finset.univ (Finset.mem_univ 0) p 2)) d
  change (CycleQ2SeedCechLocalization.localizationToLaurent ℂ (inverted 0 Finset.univ)
      (intersectionCoordinates ℂ 0 Finset.univ 0 (Finset.mem_univ 0) p 2)).coeff
        (fun _ => -1) =
    (chartCoordinates 0 0 Finset.univ (Finset.mem_univ 0) p 2) d at h
  refine h.trans ?_
  change Finsupp.equivMapDomain
    (exponentEquiv 0 2 0 Finset.univ (Finset.mem_univ 0))
    ((p.val 2).subtypeDomain (CycleQ2HodgeTwistCech.Allowed 0 Finset.univ 2))
    (exponentEquiv 0 2 0 Finset.univ (Finset.mem_univ 0) e) = _
  rw [Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The actual structure-sheaf trace reads the ordinary all-minus-one
coefficient of the original cubic power coordinate. -/
theorem structure_trace_cubic
    (s : Γ(threefold literalEval, Finset.univ.inf (coordinateOpen literalEval))) :
    CycleQ2HodgeTwistTorusChart.structureTopSectionTrace literalEval literal_vertex_unit s =
      CycleQ2TorusCubicTrace.residueTrace literalEval 0 literal_vertex_unit
        (inverted 0 Finset.univ) (toCubicSections 0 Finset.univ (Finset.mem_univ 0) s) := by
  let E := intersectionCoordinates ℂ 0 Finset.univ 0 (Finset.mem_univ 0)
  let b := CycleQ2GeometricHodgeThreefoldCubic.localizedBasis
    literalEval 0 literal_vertex_unit
    (Submonoid.powers (CycleQ2SeedCechLocalization.baseProduct ℂ (inverted 0 Finset.univ)))
  let x := toCubicSections 0 Finset.univ (Finset.mem_univ 0) s
  let p := E.symm (b.equivFun x)
  have hp : CycleQ2HodgeTwistCoordinates.read
      (CycleQ2HodgeTwistTorusChart.structureChart literalEval literal_vertex_unit)
      (CycleQ2HodgeTwistAnchor.torus_le_face literalEval Finset.univ) s = p.val := by
    rw [CycleQ2HodgeTwistTorusChart.read_structure_face
      literalEval literal_vertex_unit 0 Finset.univ (Finset.mem_univ 0)]
    change (structureCoordinates literalEval 0 literal_vertex_unit Finset.univ
      (Finset.mem_univ 0) 0
      (CycleQ2GeometricProjectiveCurve.Twisted.resEquiv (threefold literalEval).sheaf
        (CycleQ2HodgeTwistFaces.face_inf literalEval 0 Finset.univ (Finset.mem_univ 0)).le
        (CycleQ2HodgeTwistFaces.face_inf literalEval 0 Finset.univ (Finset.mem_univ 0)).ge
        ((CycleQ2HodgeThreefoldTwist.chartFrame literalEval 0 0 _
          (Finset.inf_le (Finset.mem_univ 0)))
          ((CycleQ2HodgeThreefoldTwist.chartFrame literalEval 0 0 _
            (Finset.inf_le (Finset.mem_univ 0))).symm s)))).val = p.val
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have hc := intersection_top_coefficient p
  change (CycleQ2SeedCechLocalization.localizationToLaurent ℂ (inverted 0 Finset.univ)
    (E (E.symm (b.equivFun x)) 2)).coeff (fun _ => -1) = p.val 2 negativeExponent at hc
  rw [AddEquiv.apply_symm_apply] at hc
  change (CycleQ2HodgeTwistCoordinates.read
      (CycleQ2HodgeTwistTorusChart.structureChart literalEval literal_vertex_unit)
      (CycleQ2HodgeTwistAnchor.torus_le_face literalEval Finset.univ) s) 2 negativeExponent =
    (CycleQ2SeedCechLocalization.localizationToLaurent ℂ (inverted 0 Finset.univ)
      (b.equivFun x 2)).coeff (fun _ => -1)
  rw [hp]
  exact hc.symm

abbrev volume : CycleQ2WeightedCoordinateExterior.Form ℂ Cubic 3 :=
  exteriorDifferentialMap nativeMap 3 (chartVolume 0)

private theorem realize_volume_coefficient :
    canonicalIso.hom.val.app (op Torus) (realize 3 volume) = (1 : Γ(X,Torus)) := by
  rw [realize_native, CycleQ2LiteralThreefoldCanonicalFrame.canonicalIso_hom_native]
  have hv : (chartVolumeEquiv 0).symm (chartVolume 0) = 1 := by
    apply (chartVolumeEquiv 0).injective
    rw [LinearEquiv.apply_symm_apply]
    change chartVolume 0 = (1 : CycleQ2LiteralAbelJacobiContraction.T 0) • chartVolume 0
    rw [one_smul]
  simp only [Fin.val_zero, pow_zero, one_mul, hv, map_one]
  rfl

/-- The canonical-form trace is exactly the scalar cubic residue trace
in the original affine volume, with the zeroth-chart orientation. -/
theorem canonical_trace_realize_volume (a : Cubic) :
    CycleQ2LiteralThreefoldTopTrace.canonicalSectionTrace (realize 3 (a • volume)) =
      CycleQ2TorusCubicTrace.residueTrace literalEval 0 literal_vertex_unit
        (inverted 0 Finset.univ) a := by
  refine (CycleQ2LiteralThreefoldTopTrace.canonicalSectionTrace_coefficient
    (realize 3 (a • volume))).trans ?_
  refine (structure_trace_cubic _).trans ?_
  have h1 : canonicalIso.hom.val.app (op Torus) (realize 3 (a • volume)) =
      torusEquiv.symm a := by
    rw [realize_smul]
    refine ((canonicalIso.hom.val.app (op Torus)).hom.map_smul (torusEquiv.symm a)
      (realize 3 volume)).trans ?_
    rw [realize_volume_coefficient]
    exact mul_one (torusEquiv.symm a)
  refine congrArg _ ?_
  exact (congrArg (fun x => torusEquiv x) h1).trans (torusEquiv.apply_symm_apply a)

end CycleQ2LiteralTorusOrdinaryForms
end

#print axioms CycleQ2LiteralTorusOrdinaryForms.structure_trace_cubic
#print axioms CycleQ2LiteralTorusOrdinaryForms.canonical_trace_realize_volume

/-! The genuine canonical section trace annihilates the exterior
derivative of every actual two-form section on the four-open torus. -/

noncomputable section
namespace CycleQ2LiteralTorusOrdinaryForms

open CategoryTheory Opposite
open CycleQ2LiteralThreefoldTopTrace (Torus canonicalSectionTrace)
open CycleQ2LiteralThreefoldSecondDifferential (secondDifferential)
open CycleQ2LiteralThreefoldCubicCoordinates
open CycleQ2LiteralThreefoldResidueMinors (coord)
open CycleQ2LiteralThreefoldTorusForms (pairLeft pairRight)
open CycleQ2HodgeTwistLocalization (inverted)
open CycleQ2CubicCoefficientTrace (normal)

theorem canonical_trace_d_coordinatePair (a : Cubic) (p : Fin 6) :
    canonicalSectionTrace (secondDifferential.hom.app (op Torus)
      (realize 2 (a • coordinatePair 0 (inverted 0 Finset.univ) p))) = 0 := by
  obtain ⟨b,hb⟩ := exists_native_normal 0 (inverted 0 Finset.univ) a
  rw [← hb]
  change canonicalSectionTrace (secondDifferential.hom.app (op Torus)
    (realize 2 (normal (nativeMap (coord 0 0)) b •
      exteriorPower.ιMulti Cubic 2
        ![KaehlerDifferential.D ℂ Cubic (nativeMap (coord 0 (pairLeft p))),
          KaehlerDifferential.D ℂ Cubic (nativeMap (coord 0 (pairRight p)))]))) = 0
  rw [realize_d_pair]
  refine (congrArg (fun t => canonicalSectionTrace (realize 3 t))
    (native_normal_coordinate_wedge 0 (inverted 0 Finset.univ) b p)).trans ?_
  rw [canonical_trace_realize_volume, nativePairCoefficient_residue_zero]

/-- This is the original sheaf differential and original fixed
canonical trace. The six coordinate wedges span the ordinary module,
and the proved affine comparison realizes every actual sheaf section. -/
theorem canonical_trace_secondDifferential
    (s : (CycleQ2LiteralIntrinsicExterior.Literal 2).obj.obj (op Torus)) :
    canonicalSectionTrace (secondDifferential.hom.app (op Torus) s) = 0 := by
  classical
  obtain ⟨ω,rfl⟩ := (realize 2).surjective s
  obtain ⟨a,ha⟩ := exists_coordinatePair_sum 0 (inverted 0 Finset.univ) ω
  rw [← ha]
  refine (congrArg (fun t => canonicalSectionTrace (secondDifferential.hom.app (op Torus) t))
    (map_sum (realize 2) _ Finset.univ)).trans ?_
  refine (congrArg canonicalSectionTrace
    (map_sum (secondDifferential.hom.app (op Torus)).hom _ Finset.univ)).trans ?_
  refine (map_sum canonicalSectionTrace _ Finset.univ).trans ?_
  apply Finset.sum_eq_zero
  intro p _
  exact canonical_trace_d_coordinatePair (a p) p

end CycleQ2LiteralTorusOrdinaryForms
end

#print axioms CycleQ2LiteralTorusOrdinaryForms.canonical_trace_d_coordinatePair
#print axioms CycleQ2LiteralTorusOrdinaryForms.canonical_trace_secondDifferential

/-! Complete the original finite four-open total complex.  Its middle
maps are the already constructed unfiltered degree-two and degree-three
maps; the upper maps retain the same sign convention. -/

noncomputable section
namespace CycleQ2FourOpenDeRhamTotal

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open CycleQ2InjectiveCech CycleQ2CechTwoToDerived CycleQ2CechTwoComparison

variable {X : TopCat.{0}} (U : Fin 4 → Opens X) (F₀ F₁ F₂ F₃ : AbSheaf X)

abbrev TotalZero := Zero F₀ U
abbrev TotalOne := Zero F₁ U × One F₀ U
abbrev TotalFive := Two F₃ U × Three F₂ U
abbrev TotalSix := Three F₃ U

variable {F₀ F₁ F₂ F₃}
  (d : F₀ ⟶ F₁) (e : F₁ ⟶ F₂) (f : F₂ ⟶ F₃)

def differentialZero : TotalZero U F₀ →+ TotalOne U F₀ F₁ where
  toFun x := (mapZero U d x, d0 F₀ U x)
  map_zero' := by rw [mapZero_zero, d0_zero] <;> rfl
  map_add' x y := by rw [mapZero_add, d0_add] <;> rfl

def differentialOne : TotalOne U F₀ F₁ →+ TotalTwo U F₀ F₁ F₂ where
  toFun x := (mapZero U e x.1, d0 F₁ U x.1 - mapOne U d x.2, d1 F₀ U x.2)
  map_zero' := by
    simp only [Prod.fst_zero, Prod.snd_zero, mapZero_zero, d0_zero,
      mapOne_zero, d1_zero, sub_self] <;> rfl
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, mapZero_add, d0_add, mapOne_add, d1_add]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change _ = (_ - _) + (_ - _)
    abel

def differentialFour : TotalFour U F₁ F₂ F₃ →+ TotalFive U F₂ F₃ where
  toFun x := (d1 F₃ U x.1 + mapTwo U f x.2.1,
    d2 F₂ U x.2.1 - app e _ x.2.2)
  map_zero' := by
    simp only [Prod.fst_zero, Prod.snd_zero, d1_zero, mapTwo_zero,
      d2_zero, map_zero, add_zero, sub_self] <;> rfl
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, d1_add, mapTwo_add, d2_add, map_add]
    refine Prod.ext ?_ ?_ <;>
      simp only [Prod.fst_add, Prod.snd_add] <;> abel

/-- The only incoming map to total degree six is the actual four-face
restriction minus the exterior derivative on the quadruple intersection. -/
def differentialFive : TotalFive U F₂ F₃ →+ TotalSix U F₃ where
  toFun x := d2 F₃ U x.1 - app f _ x.2
  map_zero' := by simp only [Prod.fst_zero, Prod.snd_zero, d2_zero, map_zero, sub_self]
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, d2_add, map_add]
    abel

theorem differentialOne_zero (hd : d ≫ e = 0) (x : TotalZero U F₀) :
    differentialOne U d e (differentialZero U d x) = 0 := by
  change (mapZero U e (mapZero U d x),
    d0 F₁ U (mapZero U d x) - mapOne U d (d0 F₀ U x),
    d1 F₀ U (d0 F₀ U x)) = 0
  rw [mapZero_comp, hd, mapZero_zeroHom, mapOne_d0, sub_self, d1_d0] <;> rfl

theorem boundary_differentialOne (hd : d ≫ e = 0) (he : e ≫ f = 0)
    (x : TotalOne U F₀ F₁) : boundary U d e f (differentialOne U d e x) = 0 := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · change mapZero U f (mapZero U e x.1) = 0
    rw [mapZero_comp, he, mapZero_zeroHom]
  · change d0 F₂ U (mapZero U e x.1) -
      mapOne U e (d0 F₁ U x.1 - mapOne U d x.2) = 0
    rw [mapOne_sub, mapOne_comp, hd, mapOne_zeroHom, sub_zero, mapOne_d0, sub_self]
  · change d1 F₁ U (d0 F₁ U x.1 - mapOne U d x.2) + mapTwo U d (d1 F₀ U x.2) = 0
    rw [d1_sub, d1_d0, mapTwo_d1, zero_sub, neg_add_cancel]
  · exact d2_d1 F₀ U x.2

theorem differentialFour_three (hd : d ≫ e = 0) (he : e ≫ f = 0)
    (x : TotalThree U F₀ F₁ F₂ F₃) :
    differentialFour U e f (differential U d e f x) = 0 := by
  refine Prod.ext ?_ ?_
  · change d1 F₃ U (d0 F₃ U x.1 - mapOne U f x.2.1) +
      mapTwo U f (d1 F₂ U x.2.1 + mapTwo U e x.2.2.1) = 0
    rw [d1_sub, d1_d0, mapTwo_add, mapTwo_comp, he, mapTwo_zeroHom,
      add_zero, mapTwo_d1, zero_sub, neg_add_cancel]
  · change d2 F₂ U (d1 F₂ U x.2.1 + mapTwo U e x.2.2.1) -
      app e _ (d2 F₁ U x.2.2.1 - app d _ x.2.2.2) = 0
    rw [d2_add, d2_d1, map_sub, app_comp, hd, app_zero, sub_zero,
      zero_add, mapThree_d2, sub_self]

theorem differentialFive_four (he : e ≫ f = 0) (x : TotalFour U F₁ F₂ F₃) :
    differentialFive U f (differentialFour U e f x) = 0 := by
  change d2 F₃ U (d1 F₃ U x.1 + mapTwo U f x.2.1) -
    app f _ (d2 F₂ U x.2.1 - app e _ x.2.2) = 0
  rw [d2_add, d2_d1, map_sub, app_comp, he, app_zero, sub_zero,
    zero_add, mapThree_d2, sub_self]

variable (F₀ F₁ F₂ F₃)

/-- All terms of the original finite total complex, with its genuine
zero tail beyond the dimension of the cover and the threefold. -/
def object : ℕ → AddCommGrpCat.{0}
  | 0 => AddCommGrpCat.of (TotalZero U F₀)
  | 1 => AddCommGrpCat.of (TotalOne U F₀ F₁)
  | 2 => AddCommGrpCat.of (TotalTwo U F₀ F₁ F₂)
  | 3 => AddCommGrpCat.of (TotalThree U F₀ F₁ F₂ F₃)
  | 4 => AddCommGrpCat.of (TotalFour U F₁ F₂ F₃)
  | 5 => AddCommGrpCat.of (TotalFive U F₂ F₃)
  | 6 => AddCommGrpCat.of (TotalSix U F₃)
  | _ + 7 => AddCommGrpCat.of PUnit

variable {F₀ F₁ F₂ F₃}

def next : (n : ℕ) → object U F₀ F₁ F₂ F₃ n ⟶ object U F₀ F₁ F₂ F₃ (n+1)
  | 0 => AddCommGrpCat.ofHom (differentialZero U d)
  | 1 => AddCommGrpCat.ofHom (differentialOne U d e)
  | 2 => AddCommGrpCat.ofHom (boundary U d e f)
  | 3 => AddCommGrpCat.ofHom (differential U d e f)
  | 4 => AddCommGrpCat.ofHom (differentialFour U e f)
  | 5 => AddCommGrpCat.ofHom (differentialFive U f)
  | _ + 6 => 0

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem next_square (hd : d ≫ e = 0) (he : e ≫ f = 0) :
    ∀ n, next U d e f n ≫ next U d e f (n+1) = 0
  | 0 => by ext x; exact differentialOne_zero U d e hd x
  | 1 => by ext x; exact boundary_differentialOne U d e f hd he x
  | 2 => by ext x; exact differential_boundary U d e f hd he x
  | 3 => by ext x; exact differentialFour_three U d e f hd he x
  | 4 => by ext x; exact differentialFive_four U e f he x
  | 5 => by simp only [next, comp_zero]
  | _ + 6 => by simp only [next, zero_comp]

def complex (hd : d ≫ e = 0) (he : e ≫ f = 0) :
    CochainComplex AddCommGrpCat.{0} ℕ :=
  CochainComplex.of (object U F₀ F₁ F₂ F₃) (next U d e f)
    (next_square U d e f hd he)

theorem complex_d (hd : d ≫ e = 0) (he : e ≫ f = 0) (n : ℕ) :
    (complex U d e f hd he).d n (n+1) = next U d e f n :=
  CochainComplex.of_d _ _ n

end CycleQ2FourOpenDeRhamTotal
end

#print axioms CycleQ2FourOpenDeRhamTotal.differentialFive_four
#print axioms CycleQ2FourOpenDeRhamTotal.complex

noncomputable section
namespace CycleQ2LiteralTopDeRhamTrace

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open CycleQ2InjectiveCech (AbSheaf Sections)
open CycleQ2CechTwoToDerived (Two Three app app_res d2)
open CycleQ2GeometricSheafLocalIso (res res_comp res_self)
open CycleQ2LiteralAmbientCharts (fixedOpen fixedOpen_cover)
open CycleQ2LiteralThreefoldFirstDifferential
  (X functionDifferential differential function_differential_zero)
open CycleQ2LiteralThreefoldSecondDifferential
  (secondDifferential first_second_zero)
open CycleQ2LiteralThreefoldCanonicalFrame
  (CanonicalForms CanonicalAdditiveSheaf globalFrame)
open CycleQ2LiteralThreefoldTopTrace
  (Torus canonicalSectionTrace canonicalTrace canonicalTrace_connecting
    framedGenerator framedSectionTrace_generator)
open CycleQ2HodgeTwistTopDerived
  (nativeTopOpen_eq_ordered nativeTopOrdered nativeTopConnecting_boundary)
open CycleQ2HodgeTwistCoordinates (NativeTopFaces nativeTopBoundary)

/-- The full total complex uses the unchanged original three sheaf
differentials and all four original weight-one opens. -/
abbrev complex : CochainComplex AddCommGrpCat.{0} ℕ :=
  CycleQ2FourOpenDeRhamTotal.complex fixedOpen
    functionDifferential differential secondDifferential
    function_differential_zero first_second_zero

private abbrev F := CanonicalAdditiveSheaf
private abbrev OrderedTop := (((fixedOpen 0 ⊓ fixedOpen 1) ⊓ fixedOpen 2) ⊓ fixedOpen 3)

/-- This only transports a section along equality of its two original
open-set expressions. -/
def toNative (G : AbSheaf (show TopCat from X)) : Three G fixedOpen →+ Sections G Torus :=
  res G (nativeTopOpen_eq_ordered fixedOpen).le

private theorem res_res_eq (G : AbSheaf (show TopCat from X)) {O P : Opens X}
    (h₁ : O ≤ P) (h₂ : P ≤ O) (s : Sections G O) : res G h₁ (res G h₂ s) = s := by
  rw [res_comp, res_self]

theorem toNative_nativeTopOrdered (G : AbSheaf (show TopCat from X))
    (s : Sections G Torus) : toNative G (nativeTopOrdered G fixedOpen s) = s :=
  res_res_eq G (nativeTopOpen_eq_ordered fixedOpen).le (nativeTopOpen_eq_ordered fixedOpen).ge s

private theorem face₀ : (Finset.univ.erase (0 : Fin 4)).inf fixedOpen =
    ((fixedOpen 1 ⊓ fixedOpen 2) ⊓ fixedOpen 3) := by
  rw [show Finset.univ.erase (0 : Fin 4) = {1,2,3} from by decide]
  simp [inf_assoc]

private theorem face₁ : (Finset.univ.erase (1 : Fin 4)).inf fixedOpen =
    ((fixedOpen 0 ⊓ fixedOpen 2) ⊓ fixedOpen 3) := by
  rw [show Finset.univ.erase (1 : Fin 4) = {0,2,3} from by decide]
  simp [inf_assoc]

private theorem face₂ : (Finset.univ.erase (2 : Fin 4)).inf fixedOpen =
    ((fixedOpen 0 ⊓ fixedOpen 1) ⊓ fixedOpen 3) := by
  rw [show Finset.univ.erase (2 : Fin 4) = {0,1,3} from by decide]
  simp [inf_assoc]

private theorem face₃ : (Finset.univ.erase (3 : Fin 4)).inf fixedOpen =
    ((fixedOpen 0 ⊓ fixedOpen 1) ⊓ fixedOpen 2) := by
  rw [show Finset.univ.erase (3 : Fin 4) = {0,1,2} from by decide]
  simp [inf_assoc]

private def nativeFaces (c : Two F fixedOpen) : NativeTopFaces (F := F) (U := fixedOpen) :=
  fun i => match i with
  | 0 => res F face₀.le c.2.2.2
  | 1 => res F face₁.le c.2.2.1
  | 2 => res F face₂.le c.2.1
  | 3 => res F face₃.le c.1

private theorem toNative_d2 (c : Two F fixedOpen) :
    toNative F (d2 F fixedOpen c) = nativeTopBoundary (nativeFaces c) := by
  change res F _
      (res F _ c.2.2.2 - res F _ c.2.2.1 + res F _ c.2.1 - res F _ c.1) =
    res F _ (res F _ c.2.2.2) - res F _ (res F _ c.2.2.1) +
      res F _ (res F _ c.2.1) - res F _ (res F _ c.1)
  simp only [map_sub, map_add, res_comp]

def sectionTrace : Three F fixedOpen →+ ℂ := canonicalSectionTrace.comp (toNative F)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem sectionTrace_cech_boundary (c : Two F fixedOpen) :
    sectionTrace (d2 F fixedOpen c) = 0 := by
  change canonicalSectionTrace (toNative F (d2 F fixedOpen c)) = 0
  rw [toNative_d2, ← canonicalTrace_connecting, nativeTopConnecting_boundary, map_zero]

theorem sectionTrace_exterior_boundary
    (η : Three CycleQ2LiteralThreefoldFirstDifferential.Two fixedOpen) :
    sectionTrace (app secondDifferential OrderedTop η) = 0 := by
  change canonicalSectionTrace (res F (nativeTopOpen_eq_ordered fixedOpen).le
    (app secondDifferential OrderedTop η)) = 0
  rw [← app_res]
  exact CycleQ2LiteralTorusOrdinaryForms.canonical_trace_secondDifferential
    (toNative CycleQ2LiteralThreefoldFirstDifferential.Two η)

/-- The trace annihilates the actual degree-five differential of the
full total complex, including both incoming components. -/
theorem sectionTrace_differentialFive
    (x : CycleQ2FourOpenDeRhamTotal.TotalFive fixedOpen
      CycleQ2LiteralThreefoldFirstDifferential.Two F) :
    sectionTrace (CycleQ2FourOpenDeRhamTotal.differentialFive fixedOpen secondDifferential x) = 0 := by
  change sectionTrace (d2 F fixedOpen x.1 - app secondDifferential OrderedTop x.2) = 0
  rw [map_sub, sectionTrace_cech_boundary, sectionTrace_exterior_boundary, sub_self]

private abbrev topShort : ShortComplex AddCommGrpCat.{0} := complex.sc' 5 6 7

private def topHomologyIso : complex.homology 6 ≅ topShort.homology :=
  complex.homologyIsoSc' 5 6 7
    ((ComplexShape.up ℕ).prev_eq' (show (ComplexShape.up ℕ).Rel 5 6 from rfl))
    ((ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel 6 7 from rfl))

private def homologyCoordinates : complex.homology 6 ≃+
    (topShort.g.hom.ker ⧸ topShort.abToCycles.range) :=
  (topHomologyIso ≪≫ topShort.abHomologyIso).addCommGroupIsoToAddEquiv

private def topCycle : Three F fixedOpen →+ topShort.g.hom.ker where
  toFun s := ⟨s, by
    change complex.d 6 7 s = 0
    rw [CycleQ2FourOpenDeRhamTotal.complex_d] <;> rfl⟩
  map_zero' := Subtype.ext rfl
  map_add' s t := Subtype.ext rfl

/-- The canonical class map into Mathlib homology of the actual finite
Čech–de Rham complex. -/
def sectionClass : Three F fixedOpen →+ complex.homology 6 :=
  homologyCoordinates.symm.toAddMonoidHom.comp
    ((QuotientAddGroup.mk' topShort.abToCycles.range).comp topCycle)

private def quotientTrace : (topShort.g.hom.ker ⧸ topShort.abToCycles.range) →+ ℂ :=
  QuotientAddGroup.lift topShort.abToCycles.range
    (sectionTrace.comp topShort.g.hom.ker.subtype) (by
      rintro _ ⟨x,rfl⟩
      change sectionTrace (complex.d 5 6 x) = 0
      rw [CycleQ2FourOpenDeRhamTotal.complex_d]
      exact sectionTrace_differentialFive x)

/-- The fixed canonical trace on genuine total degree-six homology. -/
def trace : complex.homology 6 →+ ℂ :=
  quotientTrace.comp homologyCoordinates.toAddMonoidHom

theorem trace_sectionClass (s : Three F fixedOpen) :
    trace (sectionClass s) = sectionTrace s := by
  change quotientTrace (homologyCoordinates (homologyCoordinates.symm
    (QuotientAddGroup.mk (topCycle s)))) = sectionTrace s
  rw [AddEquiv.apply_symm_apply] <;> rfl

/-- The same normalized Laurent generator used by the original fixed
canonical trace, expressed on the ordered quadruple intersection. -/
def generator (a : ℂ) : Three F fixedOpen :=
  nativeTopOrdered F fixedOpen (framedGenerator CanonicalForms globalFrame a)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem sectionTrace_generator (a : ℂ) : sectionTrace (generator a) = a := by
  change canonicalSectionTrace (toNative F (nativeTopOrdered F fixedOpen
    (framedGenerator CanonicalForms globalFrame a))) = a
  rw [toNative_nativeTopOrdered]
  exact framedSectionTrace_generator CanonicalForms globalFrame a

def normalizedClass (a : ℂ) : complex.homology 6 := sectionClass (generator a)

theorem trace_normalizedClass (a : ℂ) : trace (normalizedClass a) = a := by
  rw [normalizedClass, trace_sectionClass, sectionTrace_generator]

/-- The original residue-one generator survives every degree-five
boundary in the unfiltered finite Čech–de Rham total complex. -/
theorem normalizedClass_one_ne_zero : normalizedClass 1 ≠ 0 := by
  intro h
  have ht := congrArg trace h
  rw [trace_normalizedClass, map_zero] at ht
  exact one_ne_zero ht

end CycleQ2LiteralTopDeRhamTrace
end

#print axioms CycleQ2LiteralTopDeRhamTrace.sectionTrace_differentialFive
#print axioms CycleQ2LiteralTopDeRhamTrace.trace_normalizedClass
#print axioms CycleQ2LiteralTopDeRhamTrace.normalizedClass_one_ne_zero

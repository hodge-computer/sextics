import Proposal.GeometricCanonicalResidueScalar
import Proposal.GeometricLiteralHOne
import Proposal.GeometricSurfaceDifferentialCharts
import Proposal.GeometricCanonicalResidueNonzero
import Proposal.GeometricIncidenceFirstOrderTrace
import Proposal.GeometricLiteralCanonicalClass
import Proposal.GeometricProjectiveNormalClass
import Proposal.GeometricCartierNormalBinding
import Proposal.GeometricFirstOrderWeightedCubic

/-!
# The first-order incidence pairing in second canonical cohomology

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## The actual curve H¹ image inside the pushed canonical sheaf

The original two-quartic Mayer--Vietoris boundary on the curve and the
actual closed-pushforward boundary have the same kernel. Their scalar
actions agree by the proved complex-coefficient square of the original
immersion. The already fixed one-dimensional coordinate on curve H¹
therefore gives a linear injection into pushed H¹ which agrees with the
actual pushforward boundary on every overlap section.

Every cubic image of the original normal class lies in this concrete
image. The construction does not assert surjectivity onto all pushed H¹,
and uses neither a general direct-image cohomology comparison nor a
chosen replacement for the residue connecting morphism.

The geometric strategy is due to Ben Diamond and the cited work of Claire
Voisin. Prepared for fqlx with OpenAI ChatGPT assistance.
-/

noncomputable section

namespace CycleQ2CanonicalCurveImage

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open CycleQ2GeometricDifferentialSheaf CycleQ2GeometricSheafCohomologyScalar
  CycleQ2CanonicalResidueSheaf CycleQ2CanonicalResidueDiagram
  CycleQ2CanonicalResidueScalar CycleQ2ClosedSupportCohomology
  CycleQ2ClosedSupportBoundary CycleQ2SurfaceNormalCohomology
  CycleQ2GeometricProjectiveCurve CycleQ2GeometricProjectiveCanonicalH1
  CycleQ2GeometricProjectiveCohomologyLinear CycleQ2GeometricLiteralCanonicalClass
  CycleQ2GeometricLiteralHOne CycleQ2GeometricIncidenceCechSurjectivity
  CycleQ2GeometricProjectiveNormalClass CycleQ2SurfaceCechTwoScalar
  CycleQ2SeedTrace CycleQ2SurfaceCubicGluing

private abbrev immersion := CycleQ2CanonicalResidueSheaf.immersion

local instance curveHasExt :
    HasExt.{1} (Sheaf (Opens.grothendieckTopology Curve) AddCommGrpCat.{0}) :=
  HasExt.standard _

local instance surfaceHasExt :
    HasExt.{1} (Sheaf (Opens.grothendieckTopology Surface) AddCommGrpCat.{0}) :=
  HasExt.standard _

abbrev CurveAdditive := differentialAdditiveSheaf (57 : ℂ) 1
abbrev CurveHOne := DifferentialSheafH1 (57 : ℂ) 1
abbrev PushedHOne := canonicalResidueAdditiveComplex.X₃.H' 1 ⊤
abbrev Overlap := overlapProjectivePatch (57 : ℂ) 1
abbrev OverlapForms := CurveAdditive.obj.obj (op Overlap)

local instance overlapModule : Module Γ(Curve, Overlap) OverlapForms :=
  (CurveForms.val.obj (op Overlap)).isModule

local instance overlapScalarAction :
    SMul (Curve.sheaf.obj.obj (op Overlap)) OverlapForms :=
  (CurveForms.val.obj (op Overlap)).isModule.toSMul

local instance pushedCurveScalarAction (O : (Opens Surface)ᵒᵖ) :
    SMul (Curve.sheaf.obj.obj (op (immersion ⁻¹ᵁ O.unop)))
      ((additiveSheaf Surface.sheaf ResidueTarget).obj.obj O) :=
  (CurveForms.val.obj (op (immersion ⁻¹ᵁ O.unop))).isModule.toSMul

local instance pushedCurveSectionsModule (O : (Opens Surface)ᵒᵖ) :
    Module Γ(Curve, immersion ⁻¹ᵁ O.unop)
      ((additiveSheaf Surface.sheaf ResidueTarget).obj.obj O) :=
  (CurveForms.val.obj (op (immersion ⁻¹ᵁ O.unop))).isModule

/-- The original two-quartic square, with its original boundary sign. -/
def sourceSquare : (Opens.grothendieckTopology Curve).MayerVietorisSquare :=
  coverSquare (firstProjectivePatch 57 1) (secondProjectivePatch 57 1) Overlap
    (overlapProjectivePatch_eq 57 1) (projective_twoOpen_cover 57 1 (by norm_num))

def sourceBoundary : OverlapForms →+ CurveHOne :=
  sectionBoundary CurveAdditive sourceSquare

/-- The unchanged target-space boundary of the closed immersion. -/
def targetBoundary : OverlapForms →+ PushedHOne :=
  pushforwardBoundary immersion.base (curveClosedEmbedding 57 1) CurveAdditive
    (firstProjectivePatch 57 1) (secondProjectivePatch 57 1) Overlap
    (overlapProjectivePatch_eq 57 1) (projective_twoOpen_cover 57 1 (by norm_num))

theorem targetBoundary_zero_iff (z : OverlapForms) :
    targetBoundary z = 0 ↔ sourceBoundary z = 0 :=
  pushforwardBoundary_zero_iff immersion.base (curveClosedEmbedding 57 1) CurveAdditive
    (firstProjectivePatch 57 1) (secondProjectivePatch 57 1) Overlap
    (overlapProjectivePatch_eq 57 1) (projective_twoOpen_cover 57 1 (by norm_num)) z

/-- Actual module pushforward carries the original surface scalar to
the original curve scalar. This is a sectionwise equality of sheaf maps. -/
theorem pushed_scalarEnd (c : ℂ) :
    scalarEnd Surface.sheaf (surfaceGlobalCoefficient 57 1) ResidueTarget c =
      (TopCat.Sheaf.pushforward AddCommGrpCat.{0} immersion.base).map
        (scalarEnd Curve.sheaf (projectiveGlobalCoefficient 57 1) CurveForms c) := by
  ext O x
  change immersion.app O.unop
      (coefficientOn Surface.sheaf (surfaceGlobalCoefficient 57 1) O.unop c) • x =
    coefficientOn Curve.sheaf (projectiveGlobalCoefficient 57 1)
      (immersion ⁻¹ᵁ O.unop) c • x
  erw [CycleQ2GeometricSurfaceComplexRestriction.curveToSurface_coefficient_app]

theorem sourceBoundary_scalar (c : ℂ) (z : OverlapForms) :
    sourceBoundary
        (coefficientOn Curve.sheaf (projectiveGlobalCoefficient 57 1) Overlap c • z) =
      c • sourceBoundary z := by
  exact (sectionBoundary_map
    (scalarEnd Curve.sheaf (projectiveGlobalCoefficient 57 1) CurveForms c)
    sourceSquare z).symm

theorem targetBoundary_scalar (c : ℂ) (z : OverlapForms) :
    targetBoundary
        (coefficientOn Curve.sheaf (projectiveGlobalCoefficient 57 1) Overlap c • z) =
      c • targetBoundary z := by
  have h := pushforwardBoundary_map immersion.base (curveClosedEmbedding 57 1)
    (scalarEnd Curve.sheaf (projectiveGlobalCoefficient 57 1) CurveForms c)
    (firstProjectivePatch 57 1) (secondProjectivePatch 57 1) Overlap
    (overlapProjectivePatch_eq 57 1) (projective_twoOpen_cover 57 1 (by norm_num)) z
  rw [← pushed_scalarEnd] at h
  exact h.symm

/-- The original fixed canonical coordinate is represented by this actual
overlap differential. The older canonical isomorphism is used exactly as
in the definition of `literalCanonicalNormalization`. -/
def normalizationSection : OverlapForms :=
  literalCanonicalAdditiveIso.inv.hom.app (op Overlap)
    (overlapDegreeOneSectionsEquiv 57 1
      (degreeNineRepresentative 57 1 (mon 0 0 0 9) (mon_homogeneous 0 0 0 9)))

theorem sourceBoundary_normalization :
    sourceBoundary normalizationSection = literalCanonicalNormalization := by
  have h := sectionBoundary_map (X := (show TopCat from Curve))
    (F := degreeOneSheaf 57 1) (G := CurveAdditive)
    literalCanonicalAdditiveIso.inv sourceSquare
    (overlapDegreeOneSectionsEquiv 57 1
      (degreeNineRepresentative 57 1 (mon 0 0 0 9) (mon_homogeneous 0 0 0 9)))
  exact h.symm

def pushedNormalization : PushedHOne := targetBoundary normalizationSection

theorem pushedNormalization_ne_zero : pushedNormalization ≠ 0 := by
  intro h
  apply literalCanonicalNormalization_ne_zero
  rw [← sourceBoundary_normalization]
  exact (targetBoundary_zero_iff normalizationSection).mp h

/-- This map uses the already fixed curve coordinate. The following
factorization proves that it is the genuine closed-pushforward map on
every class presented by the original Mayer--Vietoris boundary. -/
def pushforwardFromCurve : CurveHOne →ₗ[ℂ] PushedHOne :=
  (LinearMap.toSpanSingleton ℂ PushedHOne pushedNormalization).comp
    literalCanonicalCoordinate

@[simp] theorem pushforwardFromCurve_apply (x : CurveHOne) :
    pushforwardFromCurve x = literalCanonicalCoordinate x • pushedNormalization := rfl

@[simp] theorem pushforwardFromCurve_normalization :
    pushforwardFromCurve literalCanonicalNormalization = pushedNormalization := by
  rw [pushforwardFromCurve_apply, literalCanonicalCoordinate_normalization, one_smul]

/-- Equal boundary kernels and the actual scalar square determine the
pushforward of every overlap section, without a target surjectivity premise. -/
theorem targetBoundary_factor (z : OverlapForms) :
    targetBoundary z = pushforwardFromCurve (sourceBoundary z) := by
  let c := literalCanonicalCoordinate (sourceBoundary z)
  let a := coefficientOn Curve.sheaf (projectiveGlobalCoefficient 57 1) Overlap c
  have hs : sourceBoundary (z - a • normalizationSection) = 0 := by
    apply (literalCanonicalCoordinate_eq_zero_iff _).mp
    rw [map_sub, sourceBoundary_scalar, sourceBoundary_normalization,
      map_sub, map_smul, literalCanonicalCoordinate_normalization, smul_eq_mul,
      mul_one]
    exact sub_self c
  have ht := (targetBoundary_zero_iff (z - a • normalizationSection)).mpr hs
  rw [map_sub, targetBoundary_scalar, sub_eq_zero] at ht
  exact ht

theorem pushforwardFromCurve_injective : Function.Injective pushforwardFromCurve := by
  intro x y h
  apply literalCanonicalNormalizationEquiv.symm.injective
  exact (smul_left_injective ℂ pushedNormalization_ne_zero) h

/-- The actual connecting homomorphism restricted to the concrete image
of curve H¹, with its intrinsic complex module structures. -/
def canonicalConnectingOnCurve :
    CurveHOne →ₗ[ℂ] canonicalResidueAdditiveComplex.X₁.H' 2 ⊤ :=
  (canonicalOpenConnectingLinear ⊤).comp pushforwardFromCurve

@[simp] theorem canonicalConnectingOnCurve_apply (x : CurveHOne) :
    canonicalConnectingOnCurve x =
      canonicalOpenConnecting ⊤ (pushforwardFromCurve x) := rfl

section ActualCubicImages

open CycleQ2GlobalCubicAdjunctionCohomology
  CycleQ2GeometricIntrinsicCartierCohomology

/-- Forget only the module structure of the actual cubic adjunction's
canonical isomorphism, retaining its own prescribed orientation. -/
def cubicCanonicalMap : degreeOneSheaf 57 1 ⟶ CurveAdditive :=
  (SheafOfModules.toSheaf (ringSheaf Curve.sheaf)).map literalCanonicalModuleIso.hom

def cubicOverlapSection (p : WeightedCubic) : OverlapForms :=
  cubicCanonicalMap.hom.app (op Overlap)
    ((cubicAdditiveMorphism 57 1 (by norm_num) (substitute p.val)
      (CycleQ2GeometricLiteralSurface.substitute_homogeneous p.property)).hom.app
        (op Overlap)
      (normalOverlapSection 57 1 ambientNormalNumerator ambientNormalNumerator_homogeneous))

theorem surfaceCanonicalH1Equiv_boundary
    (z : (degreeOneSheaf 57 1).obj.obj (op Overlap)) :
    surfaceCanonicalH1Equiv
        (pushforwardBoundary immersion.base (curveClosedEmbedding 57 1)
          (degreeOneSheaf 57 1) (firstProjectivePatch 57 1)
          (secondProjectivePatch 57 1) Overlap (overlapProjectivePatch_eq 57 1)
          (projective_twoOpen_cover 57 1 (by norm_num)) z) =
      targetBoundary (cubicCanonicalMap.hom.app (op Overlap) z) :=
  pushforwardBoundary_map immersion.base (curveClosedEmbedding 57 1) cubicCanonicalMap
    (firstProjectivePatch 57 1) (secondProjectivePatch 57 1) Overlap
    (overlapProjectivePatch_eq 57 1) (projective_twoOpen_cover 57 1 (by norm_num)) z

theorem cubicH1_boundary (p : WeightedCubic) :
    surfaceCanonicalH1Equiv
        (cubicH1OnSurface 57 1 (by norm_num) (substitute p.val)
          (CycleQ2GeometricLiteralSurface.substitute_homogeneous p.property)
          literalNormalClassOnSurface) =
      targetBoundary (cubicOverlapSection p) := by
  have h := pushforwardBoundary_map immersion.base (curveClosedEmbedding 57 1)
    (cubicAdditiveMorphism 57 1 (by norm_num) (substitute p.val)
      (CycleQ2GeometricLiteralSurface.substitute_homogeneous p.property))
    (firstProjectivePatch 57 1) (secondProjectivePatch 57 1) Overlap
    (overlapProjectivePatch_eq 57 1) (projective_twoOpen_cover 57 1 (by norm_num))
    (normalOverlapSection 57 1 ambientNormalNumerator ambientNormalNumerator_homogeneous)
  exact (congrArg surfaceCanonicalH1Equiv h).trans (surfaceCanonicalH1Equiv_boundary _)

/-- The source class includes the unchanged negative normalization of
the original reduced inverse-ideal class. -/
def originalCubicCurveClass (p : WeightedCubic) : CurveHOne :=
  -(sourceBoundary (cubicOverlapSection p))

/-- Every original cubic image lies in the concrete actual curve image.
No claim about arbitrary classes of pushed H¹ is needed. -/
theorem originalNormalClass_adjunction_factor (p : WeightedCubic) :
    surfaceAdjunctionH1 p literalNormalClassAtTop =
      pushforwardFromCurve (originalCubicCurveClass p) := by
  rw [originalNormalClass_adjunction_image, cubicH1_boundary, targetBoundary_factor]
  exact (map_neg pushforwardFromCurve _).symm

theorem canonicalConnectingOnCurve_cubic (p : WeightedCubic) :
    canonicalConnectingOnCurve (originalCubicCurveClass p) =
      canonicalOpenConnecting ⊤ (surfaceAdjunctionH1 p literalNormalClassAtTop) := by
  rw [canonicalConnectingOnCurve_apply, originalNormalClass_adjunction_factor]

end ActualCubicImages

/-- The old curve coordinate reconstructs every actual curve H¹ class. -/
theorem curveClass_eq_coordinate_smul (x : CurveHOne) :
    x = literalCanonicalCoordinate x • literalCanonicalNormalization :=
  (literalCanonicalNormalizationEquiv.apply_symm_apply x).symm

theorem canonicalConnectingOnCurve_formula (x : CurveHOne) :
    canonicalConnectingOnCurve x = literalCanonicalCoordinate x •
      canonicalConnectingOnCurve literalCanonicalNormalization := by
  conv_lhs => rw [curveClass_eq_coordinate_smul x]
  exact map_smul canonicalConnectingOnCurve _ _

/-- The fixed detector is in the same actual curve image, so the proved
nonzero connecting value gives nonzero on that image itself. -/
theorem canonicalConnectingOnCurve_ne_zero : canonicalConnectingOnCurve ≠ 0 := by
  intro h
  have hd := CycleQ2CanonicalResidueNonzero.canonicalResidueConnecting_value_ne_zero
  apply hd
  rw [← canonicalConnectingOnCurve_cubic, h, LinearMap.zero_apply]

theorem canonicalConnectingOnCurve_normalization_ne_zero :
    canonicalConnectingOnCurve literalCanonicalNormalization ≠ 0 := by
  intro h
  apply canonicalConnectingOnCurve_ne_zero
  ext x
  rw [canonicalConnectingOnCurve_formula, h, smul_zero, LinearMap.zero_apply]

/-- The connecting operation is injective on the actual one-dimensional
curve image. This does not claim injectivity on arbitrary pushed H¹. -/
theorem canonicalConnectingOnCurve_injective :
    Function.Injective canonicalConnectingOnCurve := by
  intro x y h
  apply literalCanonicalNormalizationEquiv.symm.injective
  apply smul_left_injective ℂ canonicalConnectingOnCurve_normalization_ne_zero
  exact (canonicalConnectingOnCurve_formula x).symm.trans
    (h.trans (canonicalConnectingOnCurve_formula y))

open CycleQ2GlobalCubicAdjunctionCohomology
  CycleQ2GeometricIntrinsicCartierCohomology

/-- The actual canonical residue boundary has exactly the expected
vanishing criterion on every original cubic image. -/
theorem canonicalOpenConnecting_original_cubic_zero_iff (p : WeightedCubic) :
    canonicalOpenConnecting ⊤ (surfaceAdjunctionH1 p literalNormalClassAtTop) = 0 ↔
      surfaceAdjunctionH1 p literalNormalClassAtTop = 0 := by
  rw [originalNormalClass_adjunction_factor]
  constructor
  · intro h
    have hx : originalCubicCurveClass p = 0 :=
      canonicalConnectingOnCurve_injective
        (h.trans canonicalConnectingOnCurve.map_zero.symm)
    rw [hx, map_zero]
  · intro h
    rw [h, map_zero]

/-- The fixed curve coordinate gives the same zero criterion, retaining
the explicit original cubic class and its negative boundary sign. -/
theorem canonicalOpenConnecting_original_cubic_coordinate_zero_iff (p : WeightedCubic) :
    canonicalOpenConnecting ⊤ (surfaceAdjunctionH1 p literalNormalClassAtTop) = 0 ↔
      literalCanonicalCoordinate (originalCubicCurveClass p) = 0 := by
  rw [canonicalOpenConnecting_original_cubic_zero_iff,
    originalNormalClass_adjunction_factor, literalCanonicalCoordinate_eq_zero_iff]
  constructor
  · intro h
    exact pushforwardFromCurve_injective (h.trans pushforwardFromCurve.map_zero.symm)
  · intro h
    rw [h, map_zero]

/-- The selected cubic and the detector are distinct. Injectivity on the
proved curve image transports the detector result to the original
selected cubic without identifying those polynomials. -/
theorem original_selected_cubic_connecting_ne_zero :
    canonicalOpenConnecting ⊤
      (surfaceAdjunctionH1 CycleQ2GluedCubicAdjunction.originalSelectedCubic
        literalNormalClassAtTop) ≠ 0 := by
  intro h
  exact originalNormalClass_selected_adjunction_ne_zero
    ((canonicalOpenConnecting_original_cubic_zero_iff _).mp h)

end CycleQ2CanonicalCurveImage

end

/-!
## The actual pointed tangent gives nonzero projective differential cohomology

The cubic part of the original seed/time-derivation dual-number path
already has a nonzero paired homogeneous Cech class. The existing
Mayer--Vietoris injection sends that exact class into genuine derived
projective H1. The existing literal canonical-sheaf isomorphism then
transports it into H1 of the projective differential sheaf on the same
literal r=57, theta=1 curve, preserving nonvanishing.

These are the existing cohomology groups and maps. No new cohomology
model or nonvanishing premise is introduced. The comparison with the
moving fixed-section curve's Abel--Jacobi class is still a separate
geometric obligation, as are support and affine residue exactness.
-/

noncomputable section

namespace CycleQ2IncidenceFirstOrderCohomology

open CycleQ2GeometricProjectiveCurve
  CycleQ2GeometricProjectiveCanonicalH1 CycleQ2GeometricLiteralCanonicalClass
  CycleQ2IncidenceFirstOrderTrace

/-- The original Mayer--Vietoris image of the actual pointed cubic
direction, on the unchanged literal projective curve. -/
def firstOrderProjectiveClass : ProjectiveSheafH1 57 1 :=
  degreeOneToProjectiveH1 57 1 (by norm_num)
    (pairedDegreeOneClass 57 1 firstOrderCubicDirection)

theorem firstOrderProjectiveClass_ne_zero : firstOrderProjectiveClass ≠ 0 := by
  intro h
  apply firstOrder_pairedClass_ne_zero
  apply degreeOneToProjectiveH1_injective 57 1 (by norm_num)
  simpa only [firstOrderProjectiveClass, map_zero] using h

/-- Transport through the actual literal canonical-sheaf isomorphism. -/
def firstOrderDifferentialClass : DifferentialSheafH1 57 1 :=
  literalCanonicalH1Equiv firstOrderProjectiveClass

theorem firstOrderDifferentialClass_ne_zero : firstOrderDifferentialClass ≠ 0 := by
  intro h
  apply firstOrderProjectiveClass_ne_zero
  apply literalCanonicalH1Equiv.injective
  simpa only [firstOrderDifferentialClass, map_zero] using h

end CycleQ2IncidenceFirstOrderCohomology
end

/-!
## The retained incidence tangent pairs with the existing normal-frame class

For every cubic coefficient vector, the existing paired projective class
is the image of the literal class in the constructed normal-frame sheaf
under the actual cubic cohomology map. The proof uses the already proved
Mayer--Vietoris naturality formula and the unchanged degree-nine numerator.
The original ambient test restricts with a minus sign, so its negative
is exactly the positive numerator of the retained normal-frame class.

Specialization uses the same firstOrderCubicDirection as the retained
seed/time-derivation path. Transport through the existing canonical-sheaf
isomorphism identifies its cubic image with firstOrderDifferentialClass
and transfers the existing nonvanishing result. The existing intrinsic
normal-sheaf comparison then proves nonvanishing of the same cubic image
of the original intrinsic class and its oppositely normalized Cartier
lift. The surface-side target remains the original pushed degree-one
sheaf cohomology, with the existing comparison to curve cohomology.
The comparison with the moving section curve's Abel--Jacobi class, and
the protected residue-exactness conclusion, remain separate obligations.
-/

noncomputable section

namespace CycleQ2IncidenceFirstOrderNormalPairing

open CycleQ2SeedTrace CycleQ2SeedCechTheta CycleQ2SeedBoundaryProjection
  CycleQ2GeometricProjectiveCurve CycleQ2GeometricProjectiveNormalClass
  CycleQ2GeometricLiteralCanonicalClass CycleQ2GeometricLiteralDirection
  CycleQ2IncidenceFirstOrderTrace CycleQ2IncidenceFirstOrderCohomology
  CycleQ2SurfaceNormalTransport CycleQ2IntrinsicNormalModel
  CycleQ2IntrinsicSurfaceNormalCohomology

/-- The original weighted test is restricted by w = -x2^2. Its negative,
not its positive restriction, is the retained normal-frame numerator. -/
theorem ambientNormalNumerator_eq_neg_derivativeRestriction :
    ambientNormalNumerator = -(substitute CycleQ2NormalConnecting.derivativeA) := by
  change ambientNormalNumerator = -(substitute ambientTest)
  simp only [ambientNormalNumerator, substitute_ambientTest, neg_neg]

/-- The paired numerator is literally multiplication of the retained
normal-frame numerator by the supplied cubic. -/
theorem pairedNumerator_eq_normalProduct (v : Fin 9 → ℂ) :
    -derivativeNumerator (cubicDeformation v) =
      ambientNormalNumerator * cubicDeformation v := by
  simp only [derivativeNumerator, ambientNormalNumerator, neg_mul, neg_neg]

/-- This is equality in the existing actual projective H1 group, for
every cubic coefficient vector; no nonvanishing premise is used. -/
theorem pairedProjectiveClass_eq_cubicNormal (v : Fin 9 → ℂ) :
    degreeOneToProjectiveH1 57 1 (by norm_num)
      (pairedDegreeOneClass 57 1 v) =
    cubicH1Map 57 1 (by norm_num)
      (cubicDeformation v) (cubicDeformation_homogeneous v)
      CycleQ2GeometricProjectiveNormalClass.literalNormalClass := by
  rw [CycleQ2GeometricProjectiveNormalClass.literalNormalClass,
    cubicH1Map_normalClass]
  change
    degreeOneConnecting 57 1 (by norm_num)
      (degreeNineRepresentative 57 1
        (-derivativeNumerator (cubicDeformation v)) _) =
    degreeOneConnecting 57 1 (by norm_num)
      (degreeNineRepresentative 57 1
        (ambientNormalNumerator * cubicDeformation v) _)
  congr 2
  exact pairedNumerator_eq_normalProduct v

/-- Specialization to the original pointed incidence tangent. -/
theorem firstOrderProjectiveClass_eq_cubicNormal :
    firstOrderProjectiveClass =
    cubicH1Map 57 1 (by norm_num)
      (cubicDeformation firstOrderCubicDirection)
      (cubicDeformation_homogeneous firstOrderCubicDirection)
      CycleQ2GeometricProjectiveNormalClass.literalNormalClass := by
  simpa only [firstOrderProjectiveClass] using
    pairedProjectiveClass_eq_cubicNormal firstOrderCubicDirection

/-- The existing canonical-sheaf comparison sends this same cubic
image to the original first-order differential-cohomology class. -/
theorem firstOrderDifferentialClass_eq_cubicNormal :
    firstOrderDifferentialClass =
    literalCanonicalH1Equiv
      (cubicH1Map 57 1 (by norm_num)
        (cubicDeformation firstOrderCubicDirection)
        (cubicDeformation_homogeneous firstOrderCubicDirection)
        CycleQ2GeometricProjectiveNormalClass.literalNormalClass) := by
  simpa only [firstOrderDifferentialClass] using
    congrArg literalCanonicalH1Equiv firstOrderProjectiveClass_eq_cubicNormal

theorem firstOrder_cubicNormal_ne_zero :
    cubicH1Map 57 1 (by norm_num)
      (cubicDeformation firstOrderCubicDirection)
      (cubicDeformation_homogeneous firstOrderCubicDirection)
      CycleQ2GeometricProjectiveNormalClass.literalNormalClass ≠ 0 := by
  rw [← firstOrderProjectiveClass_eq_cubicNormal]
  exact firstOrderProjectiveClass_ne_zero

theorem firstOrder_canonicalCubicNormal_ne_zero :
    literalCanonicalH1Equiv
      (cubicH1Map 57 1 (by norm_num)
        (cubicDeformation firstOrderCubicDirection)
        (cubicDeformation_homogeneous firstOrderCubicDirection)
        CycleQ2GeometricProjectiveNormalClass.literalNormalClass) ≠ 0 := by
  rw [← firstOrderDifferentialClass_eq_cubicNormal]
  exact firstOrderDifferentialClass_ne_zero

/-- The proved intrinsic normal-sheaf comparison and curve-to-surface
cohomology comparison preserve nonvanishing for this same actual cubic. -/
theorem firstOrder_intrinsicCubic_ne_zero :
    literalIntrinsicCubicH1Map
      (cubicDeformation firstOrderCubicDirection)
      (cubicDeformation_homogeneous firstOrderCubicDirection)
      literalIntrinsicNormalClass ≠ 0 := by
  intro h
  apply firstOrder_cubicNormal_ne_zero
  exact (intrinsicCubicH1Map_class_zero_iff
    57 1 intrinsicNormalIso (by norm_num)
    ambientNormalNumerator ambientNormalNumerator_homogeneous
    (cubicDeformation firstOrderCubicDirection)
    (cubicDeformation_homogeneous firstOrderCubicDirection)).mp h

/-- The original Cartier lift uses the opposite fixed Cech sign; its
cubic image is nonzero for the retained incidence tangent as well. -/
theorem firstOrder_CartierNormal_cubic_ne_zero :
    literalIntrinsicCubicH1Map
      (cubicDeformation firstOrderCubicDirection)
      (cubicDeformation_homogeneous firstOrderCubicDirection)
      CycleQ2GeometricIntrinsicCartierCohomology.literalNormalClassAtTop ≠ 0 := by
  rw [CycleQ2GeometricIntrinsicCartierCohomology.literalNormalClassAtTop_eq_negative_original,
    map_neg]
  exact neg_ne_zero.mpr firstOrder_intrinsicCubic_ne_zero

end CycleQ2IncidenceFirstOrderNormalPairing
end

/-!
## The retained original incidence tangent has nonzero canonical H² image

The cubic below is the cubic component of the existing firstOrderDirection,
with its original full invariant coefficient indexing. Restriction to the
literal curve gives exactly the previously retained nine-column cubic.
The existing intrinsic cubic nonvanishing and the proved injectivity of
the actual canonical residue boundary on the curve image therefore give
nonvanishing in the canonical H² of the same literal surface (57, 1).

The public endpoint keeps literalDerivedClassAtTop, the original Cartier
boundary of the original ambient-test normal class, with its existing sign.
No Serre trace, new tangent, or geometric comparison hypothesis is supplied.
This is the original tangent's canonical boundary. It does not identify
that class with the moving section curve's Chern or Abel--Jacobi class,
construct a supported correspondence, or prove protected residue exactness.

Prepared for fqlx with OpenAI ChatGPT assistance; the geometric
strategy and attribution are recorded in solution.md.
-/

noncomputable section

namespace CycleQ2IncidenceFirstOrderCanonicalH2

open CategoryTheory TopologicalSpace MvPolynomial
open CycleQ2IncidenceNormalForm CycleQ2GeometricIncidenceProj
  CycleQ2SeedTrace CycleQ2SeedCechTheta CycleQ2NormalConnecting
  CycleQ2IncidenceFirstOrderTrace CycleQ2IncidenceFirstOrderNormalPairing
  CycleQ2GeometricIntrinsicCartierCohomology
  CycleQ2GlobalCubicAdjunctionCohomology CycleQ2CanonicalResidueDiagram
  CycleQ2CanonicalCubicDiagram CycleQ2CanonicalCurveImage

local instance surfaceHasExt :
    HasExt.{1} (Sheaf
      (Opens.grothendieckTopology CycleQ2CanonicalResidueSheaf.Surface)
      AddCommGrpCat.{0}) := HasExt.standard _

/-- Restriction uses the original checked cubic-column order and exactly
the same firstOrderDirection, with no scalar renormalization. -/
theorem firstOrderWeightedCubic_substitute :
    substitute firstOrderWeightedCubic.val =
      cubicDeformation firstOrderCubicDirection := by
  change substitute (fullInvariantPolynomial 3 (fun j => firstOrderDirection (Sum.inl j))) =
    cubicDeformation (fun j => firstOrderDirection
      (Sum.inl (CycleQ2SegreModularDetectorMatrixBinding.cubicIndex j)))
  exact CycleQ2IncidenceCubicCechTrace.substitute_cubic
    (fun j => firstOrderDirection (Sum.inl j))

/-- The actual surface adjunction preserves the already proved nonzero
intrinsic cubic image of the original Cartier-normal class. -/
theorem firstOrder_surfaceAdjunction_ne_zero :
    surfaceAdjunctionH1 firstOrderWeightedCubic literalNormalClassAtTop ≠ 0 := by
  rw [surfaceAdjunctionH1_factor]
  intro hzero
  have h := surfaceCanonicalH1Equiv.injective
    (hzero.trans surfaceCanonicalH1Equiv.map_zero.symm)
  apply firstOrder_CartierNormal_cubic_ne_zero
  simpa only [firstOrderWeightedCubic_substitute] using h

/-- Injectivity on the actual curve image, already proved using the
fixed canonical residue diagram, gives nonzero surface canonical boundary.
There is no additional trace or nonvanishing premise. -/
theorem firstOrder_canonicalConnecting_ne_zero :
    canonicalOpenConnecting ⊤
      (surfaceAdjunctionH1 firstOrderWeightedCubic literalNormalClassAtTop) ≠ 0 := by
  intro hzero
  exact firstOrder_surfaceAdjunction_ne_zero
    ((canonicalOpenConnecting_original_cubic_zero_iff firstOrderWeightedCubic).mp hzero)

/-- CLOSED SOURCE-LEVEL ENDPOINT: the original retained tangent's actual
global cubic form has nonzero product with the original literal Cartier
H² class on the unchanged surface (57, 1), with the original boundary sign.
This is not an Abel--Jacobi comparison for the moving section curve. -/
theorem firstOrder_canonicalH2_ne_zero :
    cubicH2 firstOrderWeightedCubic
      CycleQ2ProjectiveCartierDerived.literalDerivedClassAtTop ≠ 0 := by
  rw [← originalClass_cubic_connecting]
  exact firstOrder_canonicalConnecting_ne_zero

end CycleQ2IncidenceFirstOrderCanonicalH2

end

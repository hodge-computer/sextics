import Proposal.GeometricLocalHomFrame
import Proposal.GeometricCubicAdjunctionFrameBinding
import Proposal.GeometricCanonicalResidueSheaf
import Proposal.GeometricGradedCechDescent
import Proposal.GeometricCartierNormalBinding

/-!
# Cubic adjunction and the canonical residue sequence

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## The regular-form inclusion on opens disjoint from the curve

On an open with empty inverse image under the original scheme morphism,
the original kernel ideal is the unit ideal. Evaluation at its section
whose image is one identifies `Hom(I, K)` with `K`, for arbitrary module
sheaves `K`. The equivalence retains the original regular inclusion and
is natural on every subopen; no local freeness of `K` is assumed.

This is the off-curve part of the canonical residue sequence. The residue
morphism and exactness near the curve are constructed separately.
-/

noncomputable section

namespace CycleQ2OffCurveResidue

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open CycleQ2GeometricDifferentialSheaf CycleQ2GeometricIntrinsicNormal
  CycleQ2GeometricModuleLocalIso CycleQ2GeometricCanonicalGluing CycleQ2LocalHomFrame

attribute [local instance] CycleQ2GeometricIntrinsicNormal.overHomCommModuleMk
  CycleQ2GeometricIntrinsicNormal.localLinearRingModule
  CycleQ2GeometricIntrinsicNormal.moduleHomObjModule

section LocalUnitIdeal

variable {T : TopCat.{0}} (R : T.Sheaf CommRingCat.{0})
  (L K : SheafOfModules.{0} (ringSheaf R))
  (ι : L ⟶ SheafOfModules.unit (ringSheaf R)) {U : Opens T}
  (e : LocalFrame R L U)
  (he : ∀ (O : Opens T) (hO : O ≤ U) (x : L.val.obj (op O)),
    frameCoordinate e O hO x = inclusionCoefficient R L ι O x)

/-- The actual section of the ideal whose original inclusion is one. -/
def idealUnit (O : Opens T) (hO : O ≤ U) : L.val.obj (op O) :=
  frameGenerator e O hO

include he in
theorem idealUnit_inclusion (O : Opens T) (hO : O ≤ U) :
    inclusionCoefficient R L ι O (idealUnit R L e O hO) = 1 := by
  rw [← he]
  exact (e.app O hO).apply_symm_apply (1 : R.obj.obj (op O))

theorem idealUnit_restrict {O P : Opens T} (hPO : P ≤ O) (hO : O ≤ U) :
    L.val.map (homOfLE hPO).op (idealUnit R L e O hO) =
      idealUnit R L e P (hPO.trans hO) := by
  exact frameGenerator_naturality e hPO hO

include he in
theorem reconstruct_ideal (O : Opens T) (hO : O ≤ U)
    (x : L.val.obj (op O)) :
    inclusionCoefficient R L ι O x • idealUnit R L e O hO = x := by
  apply (e.app O hO).injective
  rw [map_smul]
  change (inclusionCoefficient R L ι O x) *
    frameCoordinate e O hO (idealUnit R L e O hO) =
      frameCoordinate e O hO x
  have hu : frameCoordinate e O hO (idealUnit R L e O hO) = 1 :=
    (e.app O hO).apply_symm_apply (1 : R.obj.obj (op O))
  rw [hu, mul_one]
  exact (he O hO x).symm

/-- Inverse to the original regular inclusion, by evaluation at its ideal unit. -/
def regularSectionEquiv (O : Opens T) (hO : O ≤ U) :
    K.val.obj (op O) ≃ₗ[R.obj.obj (op O)] LocalLinearHom R L K O where
  toFun := regularSection R L K ι O
  invFun H := localLinearHomEvaluate R L K O H (idealUnit R L e O hO)
  left_inv s := by
    change localLinearHomEvaluate R L K O
      ((regularInclusion R L K ι).val.app (op O) s) (idealUnit R L e O hO) = s
    rw [regularInclusion_evaluate]
    change inclusionCoefficient R L ι O (idealUnit R L e O hO) • s = s
    rw [idealUnit_inclusion R L ι e he, one_smul]
  right_inv H := by
    apply localLinearHom_ext
    intro V x
    change @SMul.smul (R.obj.obj (op V.left)) (K.val.obj (op V.left)) _
      (inclusionCoefficient R L ι V.left x)
      (K.val.map V.hom.op (H.val.app (op (Over.mk (𝟙 O))) (idealUnit R L e O hO))) =
      H.val.app (op V) x
    have hn := ConcreteCategory.congr_hom
      (H.val.naturality
        (Over.homMk V.hom : V ⟶ Over.mk (𝟙 O)).op) (idealUnit R L e O hO)
    change H.val.app (op V) (L.val.map V.hom.op (idealUnit R L e O hO)) =
      K.val.map V.hom.op (H.val.app (op (Over.mk (𝟙 O))) (idealUnit R L e O hO)) at hn
    rw [← hn]
    have hu : L.val.map V.hom.op (idealUnit R L e O hO) =
        idealUnit R L e V.left (V.hom.le.trans hO) :=
      idealUnit_restrict R L e V.hom.le hO
    rw [hu]
    exact (H.property V (inclusionCoefficient R L ι V.left x)
      (idealUnit R L e V.left (V.hom.le.trans hO))).symm.trans
      (congrArg (H.val.app (op V)) (reconstruct_ideal R L ι e he V.left (V.hom.le.trans hO) x))
  map_add' s t := (regularSectionLinearMap R L K ι O).map_add s t
  map_smul' r s := (regularSectionLinearMap R L K ι O).map_smul r s

/-- The equivalences are an actual local module-sheaf isomorphism. -/
def regularPatchIso : PatchIso K (moduleHomSheaf R L K) U where
  app O hO := regularSectionEquiv R L K ι e he O hO
  naturality hPO hO s := regularSection_restrict R L K ι (homOfLE hPO) s

theorem regularPatchIso_apply (O : Opens T) (hO : O ≤ U)
    (s : K.val.obj (op O)) :
    (regularPatchIso R L K ι e he).app O hO s =
      (regularInclusion R L K ι).val.app (op O) s := rfl

theorem regularPatchIso_inverse (O : Opens T) (hO : O ≤ U)
    (H : LocalLinearHom R L K O) :
    ((regularPatchIso R L K ι e he).app O hO).symm H =
      localLinearHomEvaluate R L K O H (idealUnit R L e O hO) := rfl

end LocalUnitIdeal

section EmptyInverseImage

variable {X Y : Scheme.{0}} (j : X ⟶ Y) (U : Y.Opens) (hU : j ⁻¹ᵁ U = ⊥)

include hU in
theorem preimage_subopen_empty (O : Y.Opens) (hO : O ≤ U) :
    j ⁻¹ᵁ O = ⊥ :=
  le_bot_iff.mp ((j.preimage_mono hO).trans_eq hU)

include hU in
theorem section_mem_kernel (O : Y.Opens) (hO : O ≤ U) (a : Γ(Y, O)) :
    a ∈ RingHom.ker (j.app O).hom := by
  letI : Subsingleton Γ(X, j ⁻¹ᵁ O) :=
    CommRingCat.subsingleton_of_isTerminal
      (X.sheaf.isTerminalOfEqEmpty (preimage_subopen_empty j U hU O hO))
  exact Subsingleton.elim _ _

/-- The original ring-map kernel is the whole section ring on each subopen. -/
def emptyKernelEquiv (O : Y.Opens) (hO : O ≤ U) :
    RingHom.ker (j.app O).hom ≃ₗ[Γ(Y, O)] Γ(Y, O) where
  toFun := Subtype.val
  invFun a := ⟨a, section_mem_kernel j U hU O hO a⟩
  left_inv a := Subtype.ext rfl
  right_inv a := rfl
  map_add' a b := rfl
  map_smul' r a := rfl

/-- A frame of the actual categorical kernel, normalized by its original inclusion. -/
def kernelUnitFrame : LocalFrame Y.sheaf (kernelIdealSheaf j) U where
  app O hO := by
    change (kernelIdealSheaf j).val.obj (op O) ≃ₗ[Γ(Y, O)] Γ(Y, O)
    exact (kernelIdealSectionEquiv j O).trans (emptyKernelEquiv j U hU O hO)
  naturality hPO hO a :=
    (kernelIdealSectionEquiv_restrict j (homOfLE hPO) a).symm

theorem kernelUnitFrame_inclusion (O : Y.Opens) (hO : O ≤ U)
    (a : (kernelIdealSheaf j).val.obj (op O)) :
    frameCoordinate (kernelUnitFrame j U hU) O hO a =
      inclusionCoefficient Y.sheaf (kernelIdealSheaf j)
        (kernel.ι (schemeStructureMap j)) O a :=
  kernelIdealSectionEquiv_coe j O a

/-- Away from the actual inverse image, the original regular-form inclusion
is an isomorphism for every coefficient sheaf, without a frame of that sheaf. -/
def idealRegularPatchIso (K : Y.Modules) :
    PatchIso K (moduleHomSheaf Y.sheaf (kernelIdealSheaf j) K) U :=
  regularPatchIso Y.sheaf (kernelIdealSheaf j) K
    (kernel.ι (schemeStructureMap j)) (kernelUnitFrame j U hU)
      (kernelUnitFrame_inclusion j U hU)

theorem idealRegularPatchIso_apply (K : Y.Modules) (O : Y.Opens)
    (hO : O ≤ U) (s : K.val.obj (op O)) :
    (idealRegularPatchIso j U hU K).app O hO s =
      (idealRegularInclusion j K).val.app (op O) s := rfl

include hU in
theorem idealRegularInclusion_bijective (K : Y.Modules) (O : Y.Opens)
    (hO : O ≤ U) :
    Function.Bijective ((idealRegularInclusion j K).val.app (op O)) :=
  ((idealRegularPatchIso j U hU K).app O hO).bijective

end EmptyInverseImage

end CycleQ2OffCurveResidue

end

/-!
## The actual frame-cubic contraction is a local isomorphism

The original normal frame and the established canonical sheaf isomorphism
show that contraction by the actual local surface exterior generator is
invertible on every subopen of the original Jacobian/quartic refinement.
The resulting local isomorphism has the original contraction as its map.
-/

noncomputable section

namespace CycleQ2CubicAdjunctionLocalIso

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry MvPolynomial
open CycleQ2GeometricProjectiveCurve CycleQ2GeometricProjectiveNormalClass
  CycleQ2GeometricSurfaceAdjunction CycleQ2GeometricSurfacePrincipalCurveCharts
  CycleQ2GeometricSurfaceNormalCover CycleQ2GeometricSurfaceExteriorSections
  CycleQ2GeometricAffineChartSections CycleQ2GeometricCanonicalGluing
  CycleQ2GeometricModuleLocalIso CycleQ2GeometricDifferentialSheaf
  CycleQ2GeometricCanonicalSheaf CycleQ2GeometricProjectiveFrameRestriction
  CycleQ2GeometricIncidenceJacobianCover CycleQ2CurveCubicCoefficients
  CycleQ2ActualCubicAdjunctionBinding CycleQ2GlobalCubicAdjunction
  CycleQ2SurfaceExteriorFrameBinding

local instance normalSectionModule (W : Curve.Opens) :
    Module Γ(Curve, W) (Normal.val.obj (op W)) :=
  (Normal.val.obj (op W)).isModule

local instance differentialSectionModule (W : Curve.Opens) :
    Module Γ(Curve, W) (Differentials.val.obj (op W)) :=
  (Differentials.val.obj (op W)).isModule

def firstModelFrame :
    LocalFrame Curve.sheaf (degreeOneModuleSheaf 57 1) (firstProjectivePatch 57 1) :=
  twistedFirstFrame Curve.sheaf (firstProjectivePatch 57 1) (secondProjectivePatch 57 1)
    (overlapProjectivePatch 57 1) (overlapProjectivePatch_eq 57 1) (projectiveTransitionUnit 57 1)

def secondModelFrame :
    LocalFrame Curve.sheaf (degreeOneModuleSheaf 57 1) (secondProjectivePatch 57 1) :=
  twistedSecondFrame Curve.sheaf (firstProjectivePatch 57 1) (secondProjectivePatch 57 1)
    (overlapProjectivePatch 57 1) (overlapProjectivePatch_eq 57 1) (projectiveTransitionUnit 57 1)

def firstDifferentialEquiv (W : Curve.Opens) (hW : W ≤ firstProjectivePatch 57 1) :
    Γ(Curve, W) ≃ₗ[Γ(Curve, W)] Differentials.val.obj (op W) :=
  let e : (degreeOneModuleSheaf 57 1).val.obj (op W) ≃ₗ[Γ(Curve,W)] Γ(Curve,W) :=
    firstModelFrame.app W hW
  let k : (degreeOneModuleSheaf 57 1).val.obj (op W) ≃ₗ[Γ(Curve,W)]
      Differentials.val.obj (op W) :=
    ((SheafOfModules.evaluation (ringSheaf Curve.sheaf) (op W)).mapIso
      incidenceCanonicalSheafIso).toLinearEquiv
  e.symm.trans k

def secondDifferentialEquiv (W : Curve.Opens) (hW : W ≤ secondProjectivePatch 57 1) :
    Γ(Curve, W) ≃ₗ[Γ(Curve, W)] Differentials.val.obj (op W) :=
  let e : (degreeOneModuleSheaf 57 1).val.obj (op W) ≃ₗ[Γ(Curve,W)] Γ(Curve,W) :=
    secondModelFrame.app W hW
  let k : (degreeOneModuleSheaf 57 1).val.obj (op W) ≃ₗ[Γ(Curve,W)]
      Differentials.val.obj (op W) :=
    ((SheafOfModules.evaluation (ringSheaf Curve.sheaf) (op W)).mapIso
      incidenceCanonicalSheafIso).toLinearEquiv
  e.symm.trans k

theorem firstDifferentialEquiv_apply (W : Curve.Opens)
    (hW : W ≤ firstProjectivePatch 57 1) (a : Γ(Curve, W)) :
    firstDifferentialEquiv W hW a =
      a • (show Differentials.val.obj (op W) from Differentials.val.map (homOfLE hW).op
        (firstDenominatorFrame 57 1 first_chart_jacobianIdeal_eq_top
          second_chart_jacobianIdeal_eq_top)) := by
  change incidenceCanonicalSheafIso.hom.val.app (op W)
    ((firstModelFrame.app W hW).symm a) = _
  rw [show incidenceCanonicalSheafIso.hom =
      canonicalSheafMap 57 1 (by norm_num) first_chart_jacobianIdeal_eq_top
        second_chart_jacobianIdeal_eq_top from rfl,
    canonicalSheafMap_first_local]
  change (show Γ(Curve,W) from firstModelFrame.app W hW ((firstModelFrame.app W hW).symm a)) • (show Differentials.val.obj (op W) from _) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem secondDifferentialEquiv_apply (W : Curve.Opens)
    (hW : W ≤ secondProjectivePatch 57 1) (a : Γ(Curve, W)) :
    secondDifferentialEquiv W hW a =
      a • (show Differentials.val.obj (op W) from Differentials.val.map (homOfLE hW).op
        (secondDenominatorFrame 57 1 first_chart_jacobianIdeal_eq_top
          second_chart_jacobianIdeal_eq_top)) := by
  change incidenceCanonicalSheafIso.hom.val.app (op W)
    ((secondModelFrame.app W hW).symm a) = _
  rw [show incidenceCanonicalSheafIso.hom =
      canonicalSheafMap 57 1 (by norm_num) first_chart_jacobianIdeal_eq_top
        second_chart_jacobianIdeal_eq_top from rfl,
    canonicalSheafMap_second_local]
  change (show Γ(Curve,W) from secondModelFrame.app W hW ((secondModelFrame.app W hW).symm a)) • (show Differentials.val.obj (op W) from _) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

private def firstCanonicalGenerator :
    Differentials.val.obj (op (firstProjectivePatch 57 1)) :=
  firstDenominatorFrame 57 1 first_chart_jacobianIdeal_eq_top second_chart_jacobianIdeal_eq_top

private def secondCanonicalGenerator :
    Differentials.val.obj (op (secondProjectivePatch 57 1)) :=
  secondDenominatorFrame 57 1 first_chart_jacobianIdeal_eq_top second_chart_jacobianIdeal_eq_top

private def firstCanonicalRestriction (W : Curve.Opens) (hW : W ≤ firstProjectivePatch 57 1) :
    Differentials.val.obj (op W) :=
  Differentials.val.map (homOfLE hW).op firstCanonicalGenerator

private def secondCanonicalRestriction (W : Curve.Opens) (hW : W ≤ secondProjectivePatch 57 1) :
    Differentials.val.obj (op W) :=
  Differentials.val.map (homOfLE hW).op secondCanonicalGenerator

theorem first_patchForm_frame (i : Fin 2) (j : Fin 3) (W : Curve.Opens)
    (hW : W ≤ patchOpen (.inl (i,j))) :
    (show Differentials.val.obj (op W) from patchForm firstFrameCubic (.inl (i,j)) W hW) =
      firstCanonicalRestriction W (hW.trans inf_le_right) := by
  let V : Over (firstNormalCurveOpen (57 : ℂ) 1 i j) :=
    Over.mk (homOfLE ((hW.trans inf_le_left).trans (firstNormalOpen_preimage 57 1 i j).le))
  have hframe : firstCurveCoefficient 57 1 i j firstFrameCubic.val = 1 := by
    have hpoly : firstSurfaceDehomogenize firstFrameCubic.val = 1 := by
      simp only [firstFrameCubic, map_pow, firstSurfaceDehomogenize, aeval_X,
        Matrix.cons_val_one, Matrix.cons_val_zero, one_pow]
    change normalCoefficientMap (CycleQ2GeometricAffineCurveCharts.firstQuadric 57)
      (CycleQ2GeometricAffineCurveCharts.firstCubic 1)
      (firstSurfaceDehomogenize (CycleQ2SeedTrace.originalG1 57))
      (firstSurfaceDehomogenize CycleQ2SeedTrace.originalG2)
      (firstSurfaceDehomogenize (CycleQ2NormalConnecting.thetaK 1)) i j
      (firstSurfaceDehomogenize firstFrameCubic.val) = 1
    rw [hpoly, map_one]
  have h := firstAdjunctionSection_eq 57 1 first_chart_jacobianIdeal_eq_top
    second_chart_jacobianIdeal_eq_top i j V (hW.trans inf_le_right) firstFrameCubic.val
  let f : FirstNormalCurveRing 57 1 i j →+* Γ(Curve,W) :=
    chartSection (firstNormalCurveChart 57 1 i j) V
  have hc := (firstCurveCoefficient_section 57 1 i j V firstFrameCubic.val).symm.trans
    ((congrArg f hframe).trans f.map_one)
  exact h.trans ((congrArg
    (fun z : Γ(Curve,W) => z • firstCanonicalRestriction W (hW.trans inf_le_right)) hc).trans
      (one_smul Γ(Curve,W) (firstCanonicalRestriction W (hW.trans inf_le_right))))

theorem second_patchForm_frame (i : Fin 2) (j : Fin 3) (W : Curve.Opens)
    (hW : W ≤ patchOpen (.inr (i,j))) :
    (show Differentials.val.obj (op W) from patchForm secondFrameCubic (.inr (i,j)) W hW) =
      -secondCanonicalRestriction W (hW.trans inf_le_right) := by
  let V : Over (secondNormalCurveOpen (57 : ℂ) 1 i j) :=
    Over.mk (homOfLE ((hW.trans inf_le_left).trans (secondNormalOpen_preimage 57 1 i j).le))
  have hframe : secondCurveCoefficient 57 1 i j secondFrameCubic.val = -1 := by
    have hpoly : secondSurfaceDehomogenize secondFrameCubic.val = -1 := by
      simp only [secondFrameCubic, map_neg, map_pow, secondSurfaceDehomogenize,
        aeval_X]
      change -(1 : SurfacePoly) ^ 3 = -1
      rw [one_pow]
    change normalCoefficientMap (CycleQ2GeometricAffineCurveCharts.secondQuadric 57)
      (CycleQ2GeometricAffineCurveCharts.secondCubic 1)
      (secondSurfaceDehomogenize (CycleQ2SeedTrace.originalG1 57))
      (secondSurfaceDehomogenize CycleQ2SeedTrace.originalG2)
      (secondSurfaceDehomogenize (CycleQ2NormalConnecting.thetaK 1)) i j
      (secondSurfaceDehomogenize secondFrameCubic.val) = -1
    rw [hpoly, map_neg, map_one]
  have h := secondAdjunctionSection_eq 57 1 first_chart_jacobianIdeal_eq_top
    second_chart_jacobianIdeal_eq_top i j V (hW.trans inf_le_right) secondFrameCubic.val
  let f : SecondNormalCurveRing 57 1 i j →+* Γ(Curve,W) :=
    chartSection (secondNormalCurveChart 57 1 i j) V
  have hc := (secondCurveCoefficient_section 57 1 i j V secondFrameCubic.val).symm.trans
    ((congrArg f hframe).trans ((f.map_neg 1).trans
      (congrArg (fun z : Γ(Curve,W) => -z) f.map_one)))
  exact h.trans ((congrArg
    (fun z : Γ(Curve,W) => z • secondCanonicalRestriction W (hW.trans inf_le_right)) hc).trans
      (neg_one_smul Γ(Curve,W) (secondCanonicalRestriction W (hW.trans inf_le_right))))

def contractionEquiv (a : CycleQ2GlobalCubicAdjunction.PatchIndex)
    (W : Curve.Opens) (hW : W ≤ patchOpen a) :
    Normal.val.obj (op W) ≃ₗ[Γ(Curve, W)] Differentials.val.obj (op W) :=
  match a with
  | .inl b =>
      (show Normal.val.obj (op W) ≃ₗ[Γ(Curve,W)] Γ(Curve,W) from
        (patchFrame (.inl b)).app W hW).trans
        (firstDifferentialEquiv W (hW.trans inf_le_right))
  | .inr b =>
      (show Normal.val.obj (op W) ≃ₗ[Γ(Curve,W)] Γ(Curve,W) from
        (patchFrame (.inr b)).app W hW).trans
        ((LinearEquiv.neg Γ(Curve,W) : Γ(Curve,W) ≃ₗ[Γ(Curve,W)] Γ(Curve,W)).trans
          (secondDifferentialEquiv W (hW.trans inf_le_right)))

theorem contractionEquiv_apply (a : CycleQ2GlobalCubicAdjunction.PatchIndex)
    (W : Curve.Opens) (hW : W ≤ patchOpen a) (s : Normal.val.obj (op W)) :
    contractionEquiv a W hW s =
      (literalCubicAdjunction (frameCubic a)).val.app (op W) s := by
  rw [literalCubicAdjunction_on_patch (frameCubic a) a W hW]
  cases a with
  | inl a =>
      change firstDifferentialEquiv W (hW.trans inf_le_right)
        ((patchFrame (.inl a)).app W hW s) = _
      rw [firstDifferentialEquiv_apply]
      let c : Γ(Curve,W) := (patchFrame (.inl a)).app W hW s
      change c • firstCanonicalRestriction W (hW.trans inf_le_right) =
        c • patchForm firstFrameCubic (.inl a) W hW
      exact congrArg (fun ω : Differentials.val.obj (op W) => c • ω)
        (first_patchForm_frame a.1 a.2 W hW).symm
  | inr a =>
      change secondDifferentialEquiv W (hW.trans inf_le_right)
        (-((patchFrame (.inr a)).app W hW s)) = _
      rw [secondDifferentialEquiv_apply]
      let c : Γ(Curve,W) := (patchFrame (.inr a)).app W hW s
      change (-c) • secondCanonicalRestriction W (hW.trans inf_le_right) =
        c • patchForm secondFrameCubic (.inr a) W hW
      exact ((neg_smul c (secondCanonicalRestriction W (hW.trans inf_le_right))).trans
        (smul_neg c (secondCanonicalRestriction W (hW.trans inf_le_right))).symm).trans
          (congrArg (fun ω : Differentials.val.obj (op W) => c • ω)
            (second_patchForm_frame a.1 a.2 W hW).symm)

theorem frameCubicAdjunction_bijective (a : CycleQ2GlobalCubicAdjunction.PatchIndex)
    (W : Curve.Opens) (hW : W ≤ patchOpen a) :
    Function.Bijective ((literalCubicAdjunction (frameCubic a)).val.app (op W)) := by
  change Function.Bijective (fun s : Normal.val.obj (op W) =>
    (literalCubicAdjunction (frameCubic a)).val.app (op W) s)
  have he : (fun s => (literalCubicAdjunction (frameCubic a)).val.app (op W) s) =
      contractionEquiv a W hW := funext (fun s => (contractionEquiv_apply a W hW s).symm)
  rw [he]
  exact (contractionEquiv a W hW).bijective

/-- The actual contraction itself, with its proved inverse on every subopen. -/
def frameCubicAdjunctionIso (a : CycleQ2GlobalCubicAdjunction.PatchIndex) :
    PatchIso Normal Differentials (patchOpen a) where
  app W hW := LinearEquiv.ofBijective
    ((literalCubicAdjunction (frameCubic a)).val.app (op W)).hom
    (frameCubicAdjunction_bijective a W hW)
  naturality hVW hW s :=
    (PresheafOfModules.naturality_apply (literalCubicAdjunction (frameCubic a)).val
      (homOfLE hVW).op s).symm

@[simp] theorem frameCubicAdjunctionIso_apply (a : CycleQ2GlobalCubicAdjunction.PatchIndex)
    (W : Curve.Opens) (hW : W ≤ patchOpen a) (s : Normal.val.obj (op W)) :
    (frameCubicAdjunctionIso a).app W hW s =
      (literalCubicAdjunction (frameCubic a)).val.app (op W) s := rfl

end CycleQ2CubicAdjunctionLocalIso

end

/-!
## Short exactness of the actual canonical residue sequence

Near the original curve, actual exterior frames and the actual contraction
isomorphism identify the residue complex with the unchanged Cartier
inverse-ideal complex. Component exactness is used only on the existing
principal Cartier basis, where it has already been proved. Away from the
curve the regular inclusion is the actual internal-Hom isomorphism and the
residue target is zero. These two facts give the genuine module and
additive sheaf short exact sequences on the entire literal surface.

The geometric strategy is due to Ben Diamond and the cited work of Claire
Voisin. Prepared for fqlx with OpenAI ChatGPT assistance.
-/

noncomputable section

namespace CycleQ2CanonicalResidueSheaf

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open CycleQ2GeometricIntrinsicNormal CycleQ2GeometricIntrinsicCartierSequence
  CycleQ2GeometricDifferentialSheaf CycleQ2GeometricCanonicalGluing
  CycleQ2LocalHomFrame CycleQ2GeometricModuleLocalIso CycleQ2NormalPushforwardIso
  CycleQ2SurfaceExteriorFrameBinding CycleQ2CubicAdjunctionLocalIso
  CycleQ2GeometricSheafLocalExactness CycleQ2IntrinsicCartierPrincipalBasis

/-- The target comparison is the actual normal-first contraction, with no
local invertibility premise left over. -/
def normalContractionFrame (a : PatchIndex) (O : Surface.Opens)
    (hO : O ≤ refinedPatch a) :
    (normalDirectImageSheaf immersion).val.obj (op O) ≃ₗ[Γ(Surface, O)]
      ResidueTarget.val.obj (op O) :=
  LinearEquiv.ofBijective ((normalContraction (frameCubic a)).val.app (op O)).hom (by
    let e := ((SheafOfModules.evaluation (ringSheaf Surface.sheaf) (op O)).mapIso
      (actualNormalPushforwardIso 57 1).symm).toLinearEquiv
    have hc := frameCubicAdjunction_bijective a (immersion ⁻¹ᵁ O)
      ((immersion.preimage_mono hO).trans (preimage_refinedPatch a).le)
    exact hc.comp e.bijective)

theorem normalContractionFrame_apply (a : PatchIndex) (O : Surface.Opens)
    (hO : O ≤ refinedPatch a)
    (s : (normalDirectImageSheaf immersion).val.obj (op O)) :
    normalContractionFrame a O hO s =
      (normalContraction (frameCubic a)).val.app (op O) s := rfl

/-- The three component properties for the fixed canonical residue complex. -/
def CanonicalResidueExactOn (O : Surface.Opens) : Prop :=
  Function.Injective ((idealRegularInclusion immersion CanonicalForms).val.app (op O)) ∧
    Function.Exact ((idealRegularInclusion immersion CanonicalForms).val.app (op O))
      (canonicalResidue.val.app (op O)) ∧
    Function.Surjective (canonicalResidue.val.app (op O))

/-- Exactness transfer uses the existing original Cartier maps on this
open. The eventual application supplies all three facts from the proved
principal Cartier basis. -/
private theorem exactOn_normal (a : PatchIndex) (O : Surface.Opens)
    (hO : O ≤ refinedPatch a)
    (hi : Function.Injective ((inverseIdealScalar immersion).val.app (op O)))
    (he : Function.Exact ((inverseIdealScalar immersion).val.app (op O))
      ((inverseIdealReduction immersion).val.app (op O)))
    (hs : Function.Surjective ((inverseIdealReduction immersion).val.app (op O))) :
    CanonicalResidueExactOn O := by
  let e₀ := (exteriorFrame 57 1 a).app O (hO.trans (refinedPatch_le a))
  let e₁ := (internalHomFrame Surface.sheaf IdealSheaf (exteriorFrame 57 1 a)).app
    O (hO.trans (refinedPatch_le a))
  let e₂ := normalContractionFrame a O hO
  have hf (s : CanonicalForms.val.obj (op O)) :
      e₁ ((idealRegularInclusion immersion CanonicalForms).val.app (op O) s) =
        (inverseIdealScalar immersion).val.app (op O) (e₀ s) :=
    internalHomFrame_idealRegularInclusion immersion CanonicalForms
      (exteriorFrame 57 1 a) O (hO.trans (refinedPatch_le a)) s
  have hg (H : PoleForms.val.obj (op O)) :
      canonicalResidue.val.app (op O) H =
        e₂ ((inverseIdealReduction immersion).val.app (op O) (e₁ H)) := by
    rw [canonicalResidue_local a O hO]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro s t hst
    apply e₀.injective
    apply hi
    exact (hf s).symm.trans ((congrArg e₁ hst).trans (hf t))
  · intro H
    constructor
    · intro hH
      have hz : (inverseIdealReduction immersion).val.app (op O) (e₁ H) = 0 := by
        apply e₂.injective
        rw [← hg, hH, map_zero]
      obtain ⟨r, hr⟩ := (he (e₁ H)).mp hz
      refine ⟨e₀.symm r, ?_⟩
      apply e₁.injective
      rw [hf, LinearEquiv.apply_symm_apply, hr]
    · rintro ⟨s, rfl⟩
      exact canonicalResidue_regular_section O s
  · intro t
    obtain ⟨f, hf⟩ := hs (e₂.symm t)
    refine ⟨e₁.symm f, ?_⟩
    rw [hg, LinearEquiv.apply_symm_apply, hf, LinearEquiv.apply_symm_apply]

/-- Away from the actual curve, no exterior-frame assumption is needed. -/
private theorem exactOn_offCurve (O : Surface.Opens) (hO : O ≤ offCurve) :
    CanonicalResidueExactOn O := by
  have hi := CycleQ2OffCurveResidue.idealRegularInclusion_bijective
    immersion offCurve preimage_offCurve CanonicalForms O hO
  letI := target_empty_of_le hO
  refine ⟨hi.1, ?_, ?_⟩
  · intro H
    constructor
    · intro _
      exact hi.2 H
    · intro _
      exact Subsingleton.elim _ _
  · intro t
    exact ⟨0, Subsingleton.elim _ _⟩

/-- Every neighborhood contains one on which the three actual component
properties hold. This is the precise local lifting needed for sheaf
epimorphism, and does not claim surjectivity over arbitrary opens. -/
theorem canonicalResidue_exact_neighborhoods (U : Surface.Opens) (x : Surface)
    (hx : x ∈ U) :
    ∃ (V : Surface.Opens), V ≤ U ∧ x ∈ V ∧ CanonicalResidueExactOn V := by
  have hxc : x ∈ ⨆ a, residueCover a := by rw [residueCover_top]; trivial
  obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hxc
  obtain ⟨V, hVB, hxV, hVU⟩ :=
    Opens.isBasis_iff_nbhd.mp (cartierPrincipalBasis_isBasis 57 1 (by norm_num) one_ne_zero)
      (show x ∈ U ⊓ residueCover a from ⟨hx, ha⟩)
  refine ⟨V, hVU.trans inf_le_left, hxV, ?_⟩
  cases a with
  | none => exact exactOn_offCurve V (hVU.trans inf_le_right)
  | some a =>
      obtain ⟨i, j, z, rfl⟩ := hVB
      have hcart := refinedPrincipal_inverseIdeal_exactness (57 : ℂ) 1 i j z
      exact exactOn_normal a _ (hVU.trans inf_le_right)
        hcart.1 hcart.2.1 hcart.2.2

def canonicalResidueExactBasis : Set Surface.Opens := {O | CanonicalResidueExactOn O}

theorem canonicalResidueExactBasis_isBasis : Opens.IsBasis canonicalResidueExactBasis := by
  rw [Opens.isBasis_iff_nbhd]
  intro U x hx
  obtain ⟨V, hVU, hxV, he⟩ := canonicalResidue_exact_neighborhoods U x hx
  exact ⟨V, he, hxV, hVU⟩

/-- The genuine canonical residue short exact sequence on the whole
literal projective surface. -/
theorem canonicalResidueComplex_shortExact : canonicalResidueComplex.ShortExact := by
  exact moduleSheaf_shortExact_of_basis (ringSheaf Surface.sheaf) canonicalResidueComplex
    canonicalResidueExactBasis canonicalResidueExactBasis_isBasis
    (fun _ h => h.1) (fun _ h => h.2.1) (fun _ h => h.2.2)

/-- The actual additive complex, retaining the original regular and
residue morphisms rather than replacing them by chosen cohomology maps. -/
def canonicalResidueAdditiveComplex : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} Surface) := by
  letI : (SheafOfModules.toSheaf.{0} (ringSheaf Surface.sheaf)).PreservesZeroMorphisms :=
    moduleSheaf_toSheaf_preservesZeroMorphisms (ringSheaf Surface.sheaf)
  exact canonicalResidueComplex.map (SheafOfModules.toSheaf.{0} (ringSheaf Surface.sheaf))

/-- Additive exactness is proved directly from the same actual component
basis, without an unproved cokernel-preservation assumption. -/
theorem canonicalResidueAdditiveComplex_shortExact :
    canonicalResidueAdditiveComplex.ShortExact := by
  exact additiveSheaf_shortExact_of_basis canonicalResidueAdditiveComplex
    canonicalResidueExactBasis canonicalResidueExactBasis_isBasis
    (fun _ h => h.1) (fun _ h => h.2.1) (fun _ h => h.2.2)

end CycleQ2CanonicalResidueSheaf

end

/-!
## The actual Cartier-to-canonical residue diagram

For any actual global two-form on the literal surface, multiplication
gives a morphism from the unchanged Cartier inverse-ideal sequence to the
actual canonical residue sequence. The right vertical map is constructed
by the cokernel property of the original Cartier reduction. It is not an
arbitrarily chosen cohomology operation.

The final identities retain the original normal class, its fixed Cartier
boundary, and the original Ext convention for both connecting maps. A
specific global cubic form and nonvanishing of the canonical connecting
image remain separate geometric obligations.

The geometric strategy is due to Ben Diamond and the cited work of Claire
Voisin. Prepared for fqlx with OpenAI ChatGPT assistance.
-/

noncomputable section

namespace CycleQ2CanonicalResidueDiagram

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open CycleQ2GeometricDifferentialSheaf CycleQ2GeometricIntrinsicNormal
  CycleQ2GeometricIntrinsicHomMaps CycleQ2GeometricIntrinsicCartierSequence
  CycleQ2GeometricCanonicalGluing CycleQ2LocalHomFrame
  CycleQ2CanonicalResidueSheaf CycleQ2GeometricSheafLocalExactness
  CycleQ2SurfaceExteriorFrameBinding CycleQ2NormalPushforwardIso
  CycleQ2GeometricIntrinsicCartierCohomology CycleQ2GeometricModuleLocalIso

attribute [local instance] CycleQ2GeometricIntrinsicNormal.overHomCommModuleMk
  CycleQ2GeometricIntrinsicNormal.localLinearRingModule
  CycleQ2GeometricIntrinsicNormal.moduleHomObjModule

abbrev GlobalForm := CanonicalForms.val.obj (op (⊤ : Surface.Opens))
abbrev StructureModule := SheafOfModules.unit (ringSheaf Surface.sheaf)

local instance canonicalSectionModule (O : Surface.Opens) :
    Module Γ(Surface,O) (CanonicalForms.val.obj (op O)) :=
  (CanonicalForms.val.obj (op O)).isModule

/-- Restriction of an actual global form, in the existing exterior sheaf. -/
def formRestriction (σ : GlobalForm) (O : Surface.Opens) :
    CanonicalForms.val.obj (op O) :=
  CanonicalForms.val.map (homOfLE (show O ≤ ⊤ from le_top)).op σ

theorem formRestriction_restrict (σ : GlobalForm) {O P : Surface.Opens}
    (hPO : P ≤ O) :
    CanonicalForms.val.map (homOfLE hPO).op (formRestriction σ O) =
      formRestriction σ P := by
  unfold formRestriction
  rw [← PresheafOfModules.map_comp_apply]
  congr 2

def formSections (σ : GlobalForm) : CanonicalForms.sections :=
  PresheafOfModules.sectionsMk (fun O => formRestriction σ O.unop)
    (fun {_ _} f => formRestriction_restrict σ f.unop.le)

/-- Literal multiplication by the restrictions of the given global form. -/
def formMultiplication (σ : GlobalForm) : StructureModule ⟶ CanonicalForms :=
  (SheafOfModules.unitHomEquiv CanonicalForms).symm (formSections σ)

theorem formMultiplication_app (σ : GlobalForm) (O : Surface.Opens)
    (r : Γ(Surface, O)) :
    (formMultiplication σ).val.app (op O) r = r • formRestriction σ O := rfl

/-- Postcomposition on the actual internal-Hom sheaf of the original ideal. -/
def poleMultiplication (σ : GlobalForm) : inverseIdealSheaf immersion ⟶ PoleForms :=
  moduleHomPostcompose Surface.sheaf IdealSheaf (formMultiplication σ)

theorem poleMultiplication_app (σ : GlobalForm) (O : Surface.Opens)
    (f : (inverseIdealSheaf immersion).val.obj (op O))
    (V : Over O) (x : IdealSheaf.val.obj (op V.left)) :
    ((poleMultiplication σ).val.app (op O) f).val.app (op V) x =
      (show Γ(Surface, V.left) from f.val.app (op V) x) • formRestriction σ V.left := rfl

/-- The original scalar inclusion and the actual regular-form inclusion
commute with multiplication by the given global form. -/
theorem scalar_regular_square (σ : GlobalForm) :
    inverseIdealScalar immersion ≫ poleMultiplication σ =
      formMultiplication σ ≫ idealRegularInclusion immersion CanonicalForms := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro O
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  apply localLinearHom_ext
  intro V x
  let rV : Γ(Surface,V.left) := Surface.presheaf.map V.hom.op
    (show Γ(Surface,O.unop) from r)
  let c : Γ(Surface,V.left) := inclusionCoefficient Surface.sheaf IdealSheaf
    (kernel.ι (schemeStructureMap immersion)) V.left x
  change (rV * c) • formRestriction σ V.left =
    c • (show CanonicalForms.val.obj (op V.left) from CanonicalForms.val.map V.hom.op
      ((show Γ(Surface,O.unop) from r) • formRestriction σ O.unop))
  have hres : CanonicalForms.val.map V.hom.op
      ((show Γ(Surface,O.unop) from r) • formRestriction σ O.unop) =
      rV • formRestriction σ V.left :=
    (CanonicalForms.val.map_smul V.hom.op
      (show Γ(Surface,O.unop) from r) (formRestriction σ O.unop)).trans
      (congrArg (fun z : CanonicalForms.val.obj (op V.left) => rV • z)
        (formRestriction_restrict σ V.hom.le))
  exact (congrArg (fun z : Γ(Surface,V.left) => z • formRestriction σ V.left)
    (mul_comm rV c)).trans ((smul_smul c rV (formRestriction σ V.left)).symm.trans
      (congrArg (fun z : CanonicalForms.val.obj (op V.left) => c • z) hres.symm))

/-- The pole/residue composite kills the unchanged scalar inclusion. -/
theorem scalar_pole_residue_zero (σ : GlobalForm) :
    inverseIdealScalar immersion ≫ (poleMultiplication σ ≫ canonicalResidue) = 0 := by
  rw [← Category.assoc, scalar_regular_square, Category.assoc,
    canonicalResidue_regular, comp_zero]

local instance originalReduction_epi : Epi (inverseIdealReduction immersion) :=
  literalInverseIdealComplex_shortExact.epi_g

local instance originalComplexReduction_epi : Epi (literalInverseIdealComplex (57 : ℂ) 1).g :=
  literalInverseIdealComplex_shortExact.epi_g

/-- Contraction by the global form is uniquely induced by the original
Cartier quotient. This definition needs no new choice of normal sheaf. -/
def normalContractionOfGlobal (σ : GlobalForm) :
    normalDirectImageSheaf immersion ⟶ ResidueTarget :=
  literalInverseIdealComplex_shortExact.exact.desc
    (poleMultiplication σ ≫ canonicalResidue) (scalar_pole_residue_zero σ)

theorem reduction_contraction (σ : GlobalForm) :
    inverseIdealReduction immersion ≫ normalContractionOfGlobal σ =
      poleMultiplication σ ≫ canonicalResidue :=
  literalInverseIdealComplex_shortExact.exact.g_desc
    (poleMultiplication σ ≫ canonicalResidue) (scalar_pole_residue_zero σ)

theorem normalContractionOfGlobal_unique (σ : GlobalForm)
    (c : normalDirectImageSheaf immersion ⟶ ResidueTarget)
    (hc : inverseIdealReduction immersion ≫ c =
      poleMultiplication σ ≫ canonicalResidue) :
    normalContractionOfGlobal σ = c := by
  apply (cancel_epi (inverseIdealReduction immersion)).mp
  exact (reduction_contraction σ).trans hc.symm

/-- In the original exterior frame, postcomposition by the global form is
multiplication by its actual local frame coordinate. -/
theorem internalHomFrame_poleMultiplication (σ : GlobalForm)
    (a : PatchIndex) (O : Surface.Opens) (hO : O ≤ surfacePatch a)
    (f : (inverseIdealSheaf immersion).val.obj (op O)) :
    (internalHomFrame Surface.sheaf IdealSheaf (exteriorFrame 57 1 a)).app O hO
        ((poleMultiplication σ).val.app (op O) f) =
      frameCoordinate (exteriorFrame 57 1 a) O hO (formRestriction σ O) • f := by
  apply localLinearHom_ext
  intro V x
  let e : CanonicalForms.val.obj (op V.left) ≃ₗ[Γ(Surface,V.left)] Γ(Surface,V.left) :=
    (exteriorFrame 57 1 a).app V.left (V.hom.le.trans hO)
  let c : Γ(Surface,V.left) := f.val.app (op V) x
  let q : Γ(Surface,V.left) := Surface.presheaf.map V.hom.op
    (frameCoordinate (exteriorFrame 57 1 a) O hO (formRestriction σ O))
  change e (c • formRestriction σ V.left) = q * c
  have he := (exteriorFrame 57 1 a).naturality V.hom.le hO (formRestriction σ O)
  change q = e (CanonicalForms.val.map V.hom.op (formRestriction σ O)) at he
  have hcoord : q = e (formRestriction σ V.left) :=
    he.trans (congrArg e (formRestriction_restrict σ V.hom.le))
  exact (e.map_smul c (formRestriction σ V.left)).trans
    ((congrArg (fun z : Γ(Surface,V.left) => c * z) hcoord.symm).trans (mul_comm c q))

/-- The residue of a multiplied inverse-ideal section is computed in the
same actual frame and by the unchanged Cartier reduction. -/
theorem pole_residue_local (σ : GlobalForm) (a : PatchIndex)
    (O : Surface.Opens) (hO : O ≤ refinedPatch a)
    (f : (inverseIdealSheaf immersion).val.obj (op O)) :
    canonicalResidue.val.app (op O) ((poleMultiplication σ).val.app (op O) f) =
      frameCoordinate (exteriorFrame 57 1 a) O
          (hO.trans (refinedPatch_le a)) (formRestriction σ O) •
        (reducedContraction (frameCubic a)).val.app (op O) f := by
  rw [canonicalResidue_local a O hO]
  change (reducedContraction (frameCubic a)).val.app (op O)
      ((internalHomFrame Surface.sheaf IdealSheaf (exteriorFrame 57 1 a)).app
        O (hO.trans (refinedPatch_le a))
        ((poleMultiplication σ).val.app (op O) f)) = _
  rw [internalHomFrame_poleMultiplication, map_smul]

section CubicIdentification

variable (σ : GlobalForm) (p : CycleQ2SurfaceCubicGluing.WeightedCubic)
  (hσ : ∀ (a : PatchIndex) (O : Surface.Opens) (hO : O ≤ refinedPatch a),
    formRestriction σ O = CycleQ2SurfaceCubicGluing.localSectionOn 57 1 p.val a O
      (hO.trans (refinedPatch_le a)))

include hσ

/-- A global form with the indicated actual cubic restrictions has exactly
the original cubic contraction. Only a neighborhood of the curve is used
in this identification; existence of the global form is not asserted. -/
theorem pole_residue_eq_cubic :
    poleMultiplication σ ≫ canonicalResidue =
      inverseIdealReduction immersion ≫ normalContraction p := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro O
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  apply (addSheaf ResidueTarget).eq_of_locally_eq'
    (fun a => O.unop ⊓ residueCover a) O.unop (fun _ => homOfLE inf_le_left)
    (by rw [← inf_iSup_eq, residueCover_top, inf_top_eq])
  intro a
  change ResidueTarget.val.map
      (homOfLE (show O.unop ⊓ residueCover a ≤ O.unop from inf_le_left)).op
      (canonicalResidue.val.app O ((poleMultiplication σ).val.app O f)) =
    ResidueTarget.val.map
      (homOfLE (show O.unop ⊓ residueCover a ≤ O.unop from inf_le_left)).op
      ((normalContraction p).val.app O ((inverseIdealReduction immersion).val.app O f))
  let g := (homOfLE (show O.unop ⊓ residueCover a ≤ O.unop from inf_le_left)).op
  refine (PresheafOfModules.naturality_apply
    (poleMultiplication σ ≫ canonicalResidue).val g f).symm.trans ?_
  refine Eq.trans ?_ (PresheafOfModules.naturality_apply
    (inverseIdealReduction immersion ≫ normalContraction p).val g f)
  cases a with
  | none =>
      haveI := target_empty_of_le
        (show O.unop ⊓ residueCover none ≤ offCurve from inf_le_right)
      exact Subsingleton.elim _ _
  | some a =>
      let P : Surface.Opens := O.unop ⊓ refinedPatch a
      let fP := (inverseIdealSheaf immersion).val.map
        (homOfLE (show P ≤ O.unop from inf_le_left)).op f
      change canonicalResidue.val.app (op P)
          ((poleMultiplication σ).val.app (op P) fP) =
        (normalContraction p).val.app (op P)
          ((inverseIdealReduction immersion).val.app (op P) fP)
      rw [pole_residue_local σ a P inf_le_right, hσ a P inf_le_right]
      let n := (actualNormalPushforwardIso 57 1).inv.val.app (op P)
        ((inverseIdealReduction immersion).val.app (op P) fP)
      change immersion.app P
          (frameCoordinate (exteriorFrame 57 1 a) P
            (inf_le_right.trans (refinedPatch_le a))
            (CycleQ2SurfaceCubicGluing.localSectionOn 57 1 p.val a P
              (inf_le_right.trans (refinedPatch_le a)))) •
          (CycleQ2GlobalCubicAdjunction.literalCubicAdjunction (frameCubic a)).val.app
            (op (immersion ⁻¹ᵁ P)) n =
        (CycleQ2GlobalCubicAdjunction.literalCubicAdjunction p).val.app
          (op (immersion ⁻¹ᵁ P)) n
      have hc := CycleQ2CubicAdjunctionFrameBinding.contraction_formula p a P
        (inf_le_right.trans (refinedPatch_le a)) (immersion ⁻¹ᵁ P)
        ((immersion.preimage_mono (show P ≤ refinedPatch a from inf_le_right)).trans
          (preimage_refinedPatch a).le) le_rfl n
      rw [Scheme.Hom.appLE_eq_app] at hc
      exact hc.symm

theorem normalContractionOfGlobal_eq_cubic :
    normalContractionOfGlobal σ = normalContraction p :=
  normalContractionOfGlobal_unique σ (normalContraction p)
    (pole_residue_eq_cubic σ p hσ).symm

end CubicIdentification

/-- The concrete commutative diagram of the two actual module sequences. -/
def globalFormDiagram (σ : GlobalForm) :
    literalInverseIdealComplex (57 : ℂ) 1 ⟶ canonicalResidueComplex where
  τ₁ := (show (literalInverseIdealComplex (57 : ℂ) 1).X₁ ⟶ canonicalResidueComplex.X₁ from
    formMultiplication σ)
  τ₂ := (show (literalInverseIdealComplex (57 : ℂ) 1).X₂ ⟶ canonicalResidueComplex.X₂ from
    poleMultiplication σ)
  τ₃ := (show (literalInverseIdealComplex (57 : ℂ) 1).X₃ ⟶ canonicalResidueComplex.X₃ from
    normalContractionOfGlobal σ)
  comm₁₂ := (scalar_regular_square σ).symm
  comm₂₃ := (reduction_contraction σ).symm

local instance forgetPreservesZero :
    (SheafOfModules.toSheaf.{0} (ringSheaf Surface.sheaf)).PreservesZeroMorphisms :=
  moduleSheaf_toSheaf_preservesZeroMorphisms (ringSheaf Surface.sheaf)

/-- Forget only the module structure in the actual diagram. -/
def globalFormAdditiveDiagram (σ : GlobalForm) :
    literalInverseIdealAdditiveComplex (57 : ℂ) 1 ⟶ canonicalResidueAdditiveComplex :=
  (SheafOfModules.toSheaf.{0} (ringSheaf Surface.sheaf)).mapShortComplex.map
    (globalFormDiagram σ)

local instance sheafHasExt {T : Type} [TopologicalSpace T] :
    HasExt.{1} (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}) := HasExt.standard _

/-- The connecting map of the constructed canonical residue sequence. -/
def canonicalOpenConnecting (U : Surface.Opens) :
    canonicalResidueAdditiveComplex.X₃.H' 1 U →+
      canonicalResidueAdditiveComplex.X₁.H' 2 U :=
  openConnecting canonicalResidueAdditiveComplex_shortExact 1 U

def formContractionH1 (σ : GlobalForm) (U : Surface.Opens) :
    (literalInverseIdealAdditiveComplex (57 : ℂ) 1).X₃.H' 1 U →+
      canonicalResidueAdditiveComplex.X₃.H' 1 U :=
  (((Sheaf.cohomologyPresheafFunctor (Opens.grothendieckTopology Surface) 1).map
    (globalFormAdditiveDiagram σ).τ₃).app (op U)).hom

def formMultiplicationH2 (σ : GlobalForm) (U : Surface.Opens) :
    (literalInverseIdealAdditiveComplex (57 : ℂ) 1).X₁.H' 2 U →+
      canonicalResidueAdditiveComplex.X₁.H' 2 U :=
  (((Sheaf.cohomologyPresheafFunctor (Opens.grothendieckTopology Surface) 2).map
    (globalFormAdditiveDiagram σ).τ₁).app (op U)).hom

/-- The connecting identity has the fixed original Ext sign convention. -/
theorem connecting_multiplication (σ : GlobalForm) (U : Surface.Opens)
    (x : (literalInverseIdealAdditiveComplex (57 : ℂ) 1).X₃.H' 1 U) :
    canonicalOpenConnecting U (formContractionH1 σ U x) =
      formMultiplicationH2 σ U (literalOpenConnecting U x) :=
  openConnecting_naturality literalInverseIdealAdditiveComplex_shortExact
    canonicalResidueAdditiveComplex_shortExact (globalFormAdditiveDiagram σ) 1 U x

/-- Specialization to the original reduced inverse-ideal class and its
already fixed Cartier boundary. No comparison class is substituted. -/
theorem originalClass_connecting (σ : GlobalForm) :
    canonicalOpenConnecting ⊤ (formContractionH1 σ ⊤ literalNormalClassAtTop) =
      formMultiplicationH2 σ ⊤
        CycleQ2ProjectiveCartierDerived.literalDerivedClassAtTop := by
  rw [connecting_multiplication, literalOpenConnecting_normalClass]

/-- Nonvanishing on the two sides of the actual connecting identity is
equivalent; this does not assert injectivity of the residue connecting map. -/
theorem originalClass_connecting_ne_zero_iff (σ : GlobalForm) :
    canonicalOpenConnecting ⊤ (formContractionH1 σ ⊤ literalNormalClassAtTop) ≠ 0 ↔
      formMultiplicationH2 σ ⊤
        CycleQ2ProjectiveCartierDerived.literalDerivedClassAtTop ≠ 0 := by
  rw [originalClass_connecting]

section CubicCohomology

variable (σ : GlobalForm) (p : CycleQ2SurfaceCubicGluing.WeightedCubic)
  (hσ : ∀ (a : PatchIndex) (O : Surface.Opens) (hO : O ≤ refinedPatch a),
    formRestriction σ O = CycleQ2SurfaceCubicGluing.localSectionOn 57 1 p.val a O
      (hO.trans (refinedPatch_le a)))

include hσ

theorem formContractionH1_eq_cubic
    (x : (literalInverseIdealAdditiveComplex (57 : ℂ) 1).X₃.H' 1 ⊤) :
    formContractionH1 σ ⊤ x =
      CycleQ2GlobalCubicAdjunctionCohomology.surfaceAdjunctionH1 p x := by
  change (((Sheaf.cohomologyPresheafFunctor (Opens.grothendieckTopology Surface) 1).map
      ((SheafOfModules.toSheaf (ringSheaf Surface.sheaf)).map
        (normalContractionOfGlobal σ))).app (op ⊤)) x =
    (((Sheaf.cohomologyPresheafFunctor (Opens.grothendieckTopology Surface) 1).map
      ((SheafOfModules.toSheaf (ringSheaf Surface.sheaf)).map
        (normalContraction p))).app (op ⊤)) x
  rw [normalContractionOfGlobal_eq_cubic σ p hσ]

/-- Whenever the cubic has been extended as the indicated actual global
form, the original cubic image and Cartier boundary satisfy the canonical
residue connecting identity with no new sign convention. -/
theorem cubic_originalClass_connecting :
    canonicalOpenConnecting ⊤
        (CycleQ2GlobalCubicAdjunctionCohomology.surfaceAdjunctionH1 p
          literalNormalClassAtTop) =
      formMultiplicationH2 σ ⊤
        CycleQ2ProjectiveCartierDerived.literalDerivedClassAtTop := by
  rw [← formContractionH1_eq_cubic σ p hσ]
  exact originalClass_connecting σ

end CubicCohomology

end CycleQ2CanonicalResidueDiagram

end

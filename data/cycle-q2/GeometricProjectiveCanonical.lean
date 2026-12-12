import Proposal.GeometricSheafKaehlerMap
import Proposal.GeometricCanonicalOverlap
import Proposal.GeometricProjectiveTransition
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import Proposal.GeometricModuleLocalIso
import Proposal.GeometricAffineChartSections
import Proposal.GeometricProjectiveAffineCoefficients
import Proposal.GeometricCanonicalGluing
import Proposal.GeometricDifferentialChartTransport
import Proposal.GeometricTwistedModule

/-!
# Canonical differential forms on the projective curve

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## The cofactor forms in actual projective sheaf sections

The affine whole-chart forms map into every sheaf-valued derivation on the
actual projective curve. Their restrictions satisfy the proved cofactor
transition in the actual sheaf of modules, first on the coordinate overlap
and then on the original quartic denominator overlap. The latter coefficient
is exactly the transition unit of the existing degree-one twisted sheaf.

Specializing to the universal differential gives actual sections of the
projective differential sheaf, with no extra comparison-map hypothesis.
-/

noncomputable section
namespace CycleQ2GeometricProjectiveDifferentialForms.At

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
  CycleQ2GeometricDifferentialSheaf CycleQ2GeometricSheafKaehlerMap
  CycleQ2GeometricProjectiveCurve CycleQ2GeometricProjectiveAffine
  CycleQ2GeometricProjectiveAffineCoefficients CycleQ2GeometricProjectiveOverlap
  CycleQ2GeometricProjectiveTransition CycleQ2GeometricAffineCurveCharts
  CycleQ2GeometricAffineOverlap CycleQ2GeometricCanonicalOverlap.At
open CycleQ2GeometricChartKaehler (ChartJacobianCover)

local instance additiveSectionsModule {X : TopCat.{0}} (R : X.Sheaf CommRingCat.{0})
    (M : SheafOfModules.{0} (ringSheaf R)) (O : Opens X) :
    Module (R.obj.obj (op O)) (M.val.presheaf.obj (op O)) :=
  (M.val.obj (op O)).isModule

section Naturality

variable {X : TopCat.{0}} (R : X.Sheaf CommRingCat.{0})
  (c : ℂ →+* R.obj.obj (op ⊤)) (M : SheafOfModules.{0} (ringSheaf R))
  (d : PresheafOfModulesOfCommRing.Derivation' M.val (coefficientMap R c))
  {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

private theorem restriction_lift (O P : Opens X) (hPO : P ≤ O)
    (f : A →+* R.obj.obj (op O))
    (hf : ∀ z : ℂ, f (algebraMap ℂ A z) = coefficientOn R c O z)
    (g : B →+* R.obj.obj (op P))
    (hg : ∀ z : ℂ, g (algebraMap ℂ B z) = coefficientOn R c P z)
    (φ : A →ₐ[ℂ] B)
    (hfg : ∀ a, R.obj.map (homOfLE hPO).op (f a) = g (φ a))
    (ω : KaehlerDifferential ℂ A) :
    M.val.presheaf.map (homOfLE hPO).op (sectionLift R c M d O f hf ω) =
      sectionLift R c M d P g hg (differentialMap φ ω) := by
  have hcomp : ∀ z : ℂ, (g.comp φ.toRingHom) (algebraMap ℂ A z) =
      coefficientOn R c P z := fun z => (congrArg g (φ.commutes z)).trans (hg z)
  exact (sectionLift_restriction R c M d O f hf P hPO
    (g.comp φ.toRingHom) hcomp hfg ω).trans
      (sectionLift_differentialMap R c M d P (g.comp φ.toRingHom) hcomp
        g hg φ (fun _ => rfl) ω).symm

private theorem restriction_smul {O P : Opens X} (hPO : P ≤ O)
    (a : R.obj.obj (op O)) (s : M.val.obj (op O)) :
    M.val.presheaf.map (homOfLE hPO).op (a • s) =
      R.obj.map (homOfLE hPO).op a • M.val.presheaf.map (homOfLE hPO).op s :=
  M.val.map_smul (homOfLE hPO).op a s

private theorem restriction_path (F : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{0})
    {O P Q W : Opens X} (i : P ⟶ O) (j : W ⟶ P)
    (i' : Q ⟶ O) (j' : W ⟶ Q) (s : F.obj (op O)) :
    F.map j.op (F.map i.op s) = F.map j'.op (F.map i'.op s) := by
  change (F.map i.op ≫ F.map j.op) s = (F.map i'.op ≫ F.map j'.op) s
  rw [← F.map_comp, ← F.map_comp]
  exact congrArg (fun f => F.map f s) (Subsingleton.elim _ _)

end Naturality

def firstSectionMap (r θ : ℂ) :
    FirstChartRing r θ →+* Γ(projectiveCurve r θ, coordinateProjectivePatch r θ 1) :=
  (firstCoordinateSectionsEquiv r θ).symm.toRingHom

def secondSectionMap (r θ : ℂ) :
    SecondChartRing r θ →+* Γ(projectiveCurve r θ, coordinateProjectivePatch r θ 2) :=
  (secondCoordinateSectionsEquiv r θ).symm.toRingHom

def overlapSectionMap (r θ : ℂ) :
    FirstOverlap r θ →+* Γ(projectiveCurve r θ, coordinateOverlapPatch r θ) :=
  (firstOverlapSectionsEquiv r θ).symm.toRingHom

theorem firstSectionMap_coefficient (r θ z : ℂ) :
    firstSectionMap r θ (algebraMap ℂ (FirstChartRing r θ) z) =
      coefficientOn (projectiveCurve r θ).sheaf (projectiveGlobalCoefficient r θ)
        (coordinateProjectivePatch r θ 1) z := by
  apply (firstCoordinateSectionsEquiv r θ).injective
  exact (RingEquiv.apply_symm_apply _ _).trans
    (firstCoordinateSectionsEquiv_coefficient r θ z).symm

theorem secondSectionMap_coefficient (r θ z : ℂ) :
    secondSectionMap r θ (algebraMap ℂ (SecondChartRing r θ) z) =
      coefficientOn (projectiveCurve r θ).sheaf (projectiveGlobalCoefficient r θ)
        (coordinateProjectivePatch r θ 2) z := by
  apply (secondCoordinateSectionsEquiv r θ).injective
  exact (RingEquiv.apply_symm_apply _ _).trans
    (secondCoordinateSectionsEquiv_coefficient r θ z).symm

theorem overlapSectionMap_coefficient (r θ z : ℂ) :
    overlapSectionMap r θ (algebraMap ℂ (FirstOverlap r θ) z) =
      coefficientOn (projectiveCurve r θ).sheaf (projectiveGlobalCoefficient r θ)
        (coordinateOverlapPatch r θ) z := by
  apply (firstOverlapSectionsEquiv r θ).injective
  exact (RingEquiv.apply_symm_apply _ _).trans
    (firstOverlapSectionsEquiv_coefficient r θ z).symm

theorem firstSectionMap_restriction (r θ : ℂ) (a : FirstChartRing r θ) :
    (projectiveCurve r θ).presheaf.map (homOfLE (coordinateOverlap_le_first r θ)).op
        (firstSectionMap r θ a) = overlapSectionMap r θ (CycleQ2GeometricCanonicalOverlap.At.firstChartMap r θ a) := by
  apply (firstOverlapSectionsEquiv r θ).injective
  rw [firstOverlapSectionsEquiv_restriction]
  change algebraMap (FirstChartRing r θ) (FirstOverlap r θ)
      (firstCoordinateSectionsEquiv r θ ((firstCoordinateSectionsEquiv r θ).symm a)) =
    firstOverlapSectionsEquiv r θ ((firstOverlapSectionsEquiv r θ).symm (CycleQ2GeometricCanonicalOverlap.At.firstChartMap r θ a))
  rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  rfl

theorem secondSectionMap_restriction (r θ : ℂ) (a : SecondChartRing r θ) :
    (projectiveCurve r θ).presheaf.map (homOfLE (coordinateOverlap_le_second r θ)).op
        (secondSectionMap r θ a) = overlapSectionMap r θ (CycleQ2GeometricCanonicalOverlap.At.secondChartMap r θ a) := by
  apply (firstOverlapSectionsEquiv r θ).injective
  rw [overlapSectionsEquiv_compatibility, secondOverlapSectionsEquiv_restriction]
  change overlapEquiv r θ (algebraMap (SecondChartRing r θ) (SecondOverlap r θ)
      (secondCoordinateSectionsEquiv r θ ((secondCoordinateSectionsEquiv r θ).symm a))) =
    firstOverlapSectionsEquiv r θ ((firstOverlapSectionsEquiv r θ).symm (CycleQ2GeometricCanonicalOverlap.At.secondChartMap r θ a))
  rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  rfl

theorem overlapSectionMap_middle (r θ : ℂ) :
    overlapSectionMap r θ (coordinate (firstEquations r θ) 1) =
      (coordinateMiddleUnit r θ : Γ(projectiveCurve r θ, coordinateOverlapPatch r θ)) := by
  change (firstOverlapSectionsEquiv r θ).symm (coordinate (firstEquations r θ) 1) =
    (firstOverlapSectionsEquiv r θ).symm (middleUnit (firstEquations r θ) : FirstOverlap r θ)
  rw [middleUnit_val]

variable (r θ : ℂ) (h : ChartJacobianCover r θ)
  (M : SheafOfModules.{0} (ringSheaf (projectiveCurve r θ).sheaf))
  (d : PresheafOfModulesOfCommRing.Derivation' M.val (coefficientMap (projectiveCurve r θ).sheaf
    (projectiveGlobalCoefficient r θ)))

local instance projectiveAdditiveSectionsModule (O : (projectiveCurve r θ).Opens) :
    Module Γ(projectiveCurve r θ, O) (M.val.presheaf.obj (op O)) :=
  (M.val.obj (op O)).isModule

/-- The projectively oriented first affine form, in actual sheaf sections. -/
def firstFormSection : M.val.obj (op (coordinateProjectivePatch r θ 1)) :=
  sectionLift (projectiveCurve r θ).sheaf (projectiveGlobalCoefficient r θ)
    M d (coordinateProjectivePatch r θ 1) (firstSectionMap r θ) (firstSectionMap_coefficient r θ)
      (-CycleQ2GeometricChartKaehler.At.firstChartForm r θ h)

/-- The second affine form, in actual sheaf sections. -/
def secondFormSection : M.val.obj (op (coordinateProjectivePatch r θ 2)) :=
  sectionLift (projectiveCurve r θ).sheaf (projectiveGlobalCoefficient r θ)
    M d (coordinateProjectivePatch r θ 2) (secondSectionMap r θ) (secondSectionMap_coefficient r θ)
      (CycleQ2GeometricChartKaehler.At.secondChartForm r θ h)

/-- The entire coordinate-overlap identity now holds in the actual module
sheaf, not only in the affine Kähler module. -/
theorem coordinate_form_transition :
    M.val.presheaf.map (homOfLE (coordinateOverlap_le_second r θ)).op (secondFormSection r θ h M d) =
      (coordinateMiddleUnit r θ : Γ(projectiveCurve r θ, coordinateOverlapPatch r θ)) •
        M.val.presheaf.map (homOfLE (coordinateOverlap_le_first r θ)).op (firstFormSection r θ h M d) := by
  have hfirst := restriction_lift (projectiveCurve r θ).sheaf
    (projectiveGlobalCoefficient r θ) M d _ _ (coordinateOverlap_le_first r θ)
    (firstSectionMap r θ) (firstSectionMap_coefficient r θ)
    (overlapSectionMap r θ) (overlapSectionMap_coefficient r θ) (CycleQ2GeometricCanonicalOverlap.At.firstChartMap r θ)
    (firstSectionMap_restriction r θ) (-CycleQ2GeometricChartKaehler.At.firstChartForm r θ h)
  have hsecond := restriction_lift (projectiveCurve r θ).sheaf
    (projectiveGlobalCoefficient r θ) M d _ _ (coordinateOverlap_le_second r θ)
    (secondSectionMap r θ) (secondSectionMap_coefficient r θ)
    (overlapSectionMap r θ) (overlapSectionMap_coefficient r θ) (CycleQ2GeometricCanonicalOverlap.At.secondChartMap r θ)
    (secondSectionMap_restriction r θ) (CycleQ2GeometricChartKaehler.At.secondChartForm r θ h)
  unfold firstFormSection secondFormSection
  rw [hfirst, hsecond, actual_chart_form_transition, sectionLift_smul]
  exact congrArg (fun a => a •
    sectionLift (projectiveCurve r θ).sheaf (projectiveGlobalCoefficient r θ)
      M d (coordinateOverlapPatch r θ) (overlapSectionMap r θ) (overlapSectionMap_coefficient r θ)
        (differentialMap (CycleQ2GeometricCanonicalOverlap.At.firstChartMap r θ) (-CycleQ2GeometricChartKaehler.At.firstChartForm r θ h)))
    (overlapSectionMap_middle r θ)

def denominatorFirstInclusion : overlapProjectivePatch r θ ⟶ firstProjectivePatch r θ :=
  homOfLE ((overlapProjectivePatch_eq r θ).le.trans inf_le_left)

def denominatorSecondInclusion : overlapProjectivePatch r θ ⟶ secondProjectivePatch r θ :=
  homOfLE ((overlapProjectivePatch_eq r θ).le.trans inf_le_right)

/-- The original transition unit, viewed in the actual acting ring. -/
def denominatorTransitionScalar :
    (ringSheaf (projectiveCurve r θ).sheaf).obj.obj (op (overlapProjectivePatch r θ)) :=
  (projectiveTransitionUnit r θ : Γ(projectiveCurve r θ, overlapProjectivePatch r θ))

/-- The two forms restricted to the original first denominator chart. -/
def firstDenominatorForm : M.val.obj (op (firstProjectivePatch r θ)) :=
  M.val.presheaf.map (homOfLE (firstProjectivePatch_le_firstCoordinate r θ)).op
    (firstFormSection r θ h M d)

/-- The second form on the original second denominator chart. -/
def secondDenominatorForm : M.val.obj (op (secondProjectivePatch r θ)) :=
  M.val.presheaf.map (homOfLE (secondProjectivePatch_le_secondCoordinate r θ)).op
    (secondFormSection r θ h M d)

theorem denominator_form_transition :
    M.val.presheaf.map (denominatorSecondInclusion r θ).op
        (secondDenominatorForm r θ h M d) =
      denominatorTransitionScalar r θ •
        M.val.presheaf.map (denominatorFirstInclusion r θ).op
          (firstDenominatorForm r θ h M d) := by
  have hu := congrArg Units.val (coordinateMiddleUnit_restriction r θ)
  change (projectiveCurve r θ).presheaf.map
      (homOfLE (denominatorOverlap_le_coordinateOverlap r θ)).op
      (coordinateMiddleUnit r θ : Γ(projectiveCurve r θ, coordinateOverlapPatch r θ)) =
    (projectiveTransitionUnit r θ : Γ(projectiveCurve r θ, overlapProjectivePatch r θ)) at hu
  have hsecond := restriction_path M.val.presheaf
    (homOfLE (secondProjectivePatch_le_secondCoordinate r θ)) (denominatorSecondInclusion r θ)
    (homOfLE (coordinateOverlap_le_second r θ))
    (homOfLE (denominatorOverlap_le_coordinateOverlap r θ)) (secondFormSection r θ h M d)
  have hfirst := restriction_path M.val.presheaf
    (homOfLE (firstProjectivePatch_le_firstCoordinate r θ)) (denominatorFirstInclusion r θ)
    (homOfLE (coordinateOverlap_le_first r θ))
    (homOfLE (denominatorOverlap_le_coordinateOverlap r θ)) (firstFormSection r θ h M d)
  apply hsecond.trans
  apply (congrArg
    (M.val.presheaf.map (homOfLE (denominatorOverlap_le_coordinateOverlap r θ)).op)
    (coordinate_form_transition r θ h M d)).trans
  apply (restriction_smul (projectiveCurve r θ).sheaf M
    (denominatorOverlap_le_coordinateOverlap r θ)
    (coordinateMiddleUnit r θ : Γ(projectiveCurve r θ, coordinateOverlapPatch r θ))
    (M.val.presheaf.map (homOfLE (coordinateOverlap_le_first r θ)).op
      (firstFormSection r θ h M d))).trans
  exact (congrArg (fun a => a •
    M.val.presheaf.map (homOfLE (denominatorOverlap_le_coordinateOverlap r θ)).op
      (M.val.presheaf.map (homOfLE (coordinateOverlap_le_first r θ)).op
        (firstFormSection r θ h M d))) hu).trans
    (congrArg (fun s => denominatorTransitionScalar r θ • s) hfirst.symm)

/-- Closed specialization to the actual projective universal differential. -/
theorem projective_differential_transition :
    (projectiveDifferentialSheaf r θ).val.presheaf.map (denominatorSecondInclusion r θ).op
        (secondDenominatorForm r θ h (projectiveDifferentialSheaf r θ)
          (projectiveUniversalDifferential r θ)) =
      denominatorTransitionScalar r θ •
        (projectiveDifferentialSheaf r θ).val.presheaf.map (denominatorFirstInclusion r θ).op
          (firstDenominatorForm r θ h (projectiveDifferentialSheaf r θ)
            (projectiveUniversalDifferential r θ)) :=
  denominator_form_transition r θ h (projectiveDifferentialSheaf r θ)
    (projectiveUniversalDifferential r θ)

end CycleQ2GeometricProjectiveDifferentialForms.At

/-! Sparse specializations retain the original public endpoints. -/
namespace CycleQ2GeometricProjectiveDifferentialForms
open CycleQ2GeometricChartKaehler

abbrev firstSectionMap (r : ℂ) := At.firstSectionMap r 0

abbrev secondSectionMap (r : ℂ) := At.secondSectionMap r 0

abbrev overlapSectionMap (r : ℂ) := At.overlapSectionMap r 0

abbrev firstSectionMap_coefficient (r : ℂ) := At.firstSectionMap_coefficient r 0

abbrev secondSectionMap_coefficient (r : ℂ) := At.secondSectionMap_coefficient r 0

abbrev overlapSectionMap_coefficient (r : ℂ) := At.overlapSectionMap_coefficient r 0

abbrev firstSectionMap_restriction (r : ℂ) := At.firstSectionMap_restriction r 0

abbrev secondSectionMap_restriction (r : ℂ) := At.secondSectionMap_restriction r 0

abbrev overlapSectionMap_middle (r : ℂ) := At.overlapSectionMap_middle r 0

abbrev denominatorFirstInclusion (r : ℂ) := At.denominatorFirstInclusion r 0

abbrev denominatorSecondInclusion (r : ℂ) := At.denominatorSecondInclusion r 0

abbrev denominatorTransitionScalar (r : ℂ) := At.denominatorTransitionScalar r 0

abbrev firstFormSection (r : ℂ) (hr : r ^ 3 = 2) :=
  At.firstFormSection r 0 (sparseChartJacobianCover r hr)

abbrev secondFormSection (r : ℂ) (hr : r ^ 3 = 2) :=
  At.secondFormSection r 0 (sparseChartJacobianCover r hr)

abbrev coordinate_form_transition (r : ℂ) (hr : r ^ 3 = 2) :=
  At.coordinate_form_transition r 0 (sparseChartJacobianCover r hr)

abbrev firstDenominatorForm (r : ℂ) (hr : r ^ 3 = 2) :=
  At.firstDenominatorForm r 0 (sparseChartJacobianCover r hr)

abbrev secondDenominatorForm (r : ℂ) (hr : r ^ 3 = 2) :=
  At.secondDenominatorForm r 0 (sparseChartJacobianCover r hr)

abbrev denominator_form_transition (r : ℂ) (hr : r ^ 3 = 2) :=
  At.denominator_form_transition r 0 (sparseChartJacobianCover r hr)

abbrev projective_differential_transition (r : ℂ) (hr : r ^ 3 = 2) :=
  At.projective_differential_transition r 0 (sparseChartJacobianCover r hr)

end CycleQ2GeometricProjectiveDifferentialForms
end

section

section ConsolidatedGeometricModuleOverFrame

/-!
## Evaluating an actual over-site frame on every subopen

An isomorphism from the restriction of a module sheaf to the unit module
on an open's over-site supplies the natural family of linear equivalences
used by the actual two-open module gluing theorem. The component and
inverse-generator formulas use the original isomorphism maps directly.
-/

noncomputable section
universe u

namespace CycleQ2GeometricModuleOverFrame

open CategoryTheory Opposite TopologicalSpace
open CycleQ2GeometricModuleLocalIso

variable {X : TopCat.{u}} {R : X.Sheaf RingCat.{u}}
variable {M : SheafOfModules.{u} R} {U : Opens X}

/-- Evaluate the genuine over-site isomorphism at each subopen. -/
def patchIsoOfOverFrame
    (e : M.over U ≅ SheafOfModules.unit (R.over U)) :
    PatchIso M (SheafOfModules.unit R) U where
  app O hO := ((SheafOfModules.evaluation (R.over U)
    (op (Over.mk (homOfLE hO)))).mapIso e).toLinearEquiv
  naturality {O P} hPO hO s := by
    let f : Over.mk (homOfLE (hPO.trans hO)) ⟶ Over.mk (homOfLE hO) :=
      Over.homMk (homOfLE hPO) (Subsingleton.elim _ _)
    exact (PresheafOfModules.naturality_apply e.hom.val f.op s).symm

@[simp] theorem patchIsoOfOverFrame_app
    (e : M.over U ≅ SheafOfModules.unit (R.over U))
    (O : Opens X) (hO : O ≤ U) (s : M.val.obj (op O)) :
    (patchIsoOfOverFrame e).app O hO s =
      e.hom.val.app (op (Over.mk (homOfLE hO))) s := rfl

@[simp] theorem patchIsoOfOverFrame_symm_app
    (e : M.over U ≅ SheafOfModules.unit (R.over U))
    (O : Opens X) (hO : O ≤ U) (a : R.obj.obj (op O)) :
    ((patchIsoOfOverFrame e).app O hO).symm a =
      e.inv.val.app (op (Over.mk (homOfLE hO))) a := rfl

/-- The local generator is exactly the image of one under the original
inverse over-site isomorphism, with no intervening comparison map. -/
theorem patchIsoOfOverFrame_inverse_one
    (e : M.over U ≅ SheafOfModules.unit (R.over U))
    (O : Opens X) (hO : O ≤ U) :
    ((patchIsoOfOverFrame e).app O hO).symm (1 : R.obj.obj (op O)) =
      e.inv.val.app (op (Over.mk (homOfLE hO))) (1 : R.obj.obj (op O)) := rfl

end CycleQ2GeometricModuleOverFrame
end

end ConsolidatedGeometricModuleOverFrame

section ConsolidatedGeometricProjectiveChartSections

/-!
## The literal coordinate sections of the actual projective affine charts

The coordinate maps obtained by transporting the actual structure sheaf
through the affine chart schemes agree with the existing literal quotient
coordinate maps. These identities bind the affine differential frames to
the explicit projective residue forms.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace CycleQ2GeometricProjectiveChartSections

open CategoryTheory AlgebraicGeometry CycleQ2GeometricProjectiveCurve
  CycleQ2GeometricProjectiveAffine CycleQ2GeometricProjectiveAffineCoefficients
  CycleQ2GeometricAffineChartSections

private theorem basicOpen_sectionMap (r θ : ℂ) (j : Fin 4)
    {B : Type} [CommRing B] (q : ProjectiveCoordinateRing r θ j ≃+* B) :
    (Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫
        (Proj.basicOpenToSpec (curveGrade r θ) (coordinateDen r θ j) ≫
          Spec.map (CommRingCat.ofHom q.symm.toRingHom)).appTop ≫
        (Proj.basicOpen (curveGrade r θ) (coordinateDen r θ j)).topIso.hom =
      CommRingCat.ofHom q.symm.toRingHom ≫
        (Proj.basicOpenIsoAway (curveGrade r θ) (coordinateDen r θ j)
          (coordinate_mem_grade r θ j) (by decide)).hom := by
  rw [Scheme.Hom.comp_appTop, Category.assoc,
    ← Scheme.ΓSpecIso_inv_naturality_assoc]
  dsimp only [Scheme.Hom.appTop]
  rw [Proj.basicOpenToSpec_app_top]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id,
    Proj.basicOpenIsoAway_hom]

/-- The first actual affine chart coordinate map is exactly the inverse of
the literal first coordinate-section equivalence. -/
theorem first_chartSection_top (r θ : ℂ) :
    chartSection (firstCoordinateChartIso r θ)
        (Over.mk (𝟙 (coordinateProjectivePatch r θ 1))) =
      (firstCoordinateSectionsEquiv r θ).symm.toRingHom := by
  have hcat : CommRingCat.ofHom (chartSection (firstCoordinateChartIso r θ)
        (Over.mk (𝟙 (coordinateProjectivePatch r θ 1)))) =
      CommRingCat.ofHom (firstCoordinateSectionsEquiv r θ).symm.toRingHom := by
    rw [chartSection_top]
    exact basicOpen_sectionMap r θ 1 (firstCoordinateEquiv r θ).toRingEquiv
  exact congrArg CommRingCat.Hom.hom hcat

/-- The second actual affine chart coordinate map is exactly the inverse
of the literal second coordinate-section equivalence. -/
theorem second_chartSection_top (r θ : ℂ) :
    chartSection (secondCoordinateChartIso r θ)
        (Over.mk (𝟙 (coordinateProjectivePatch r θ 2))) =
      (secondCoordinateSectionsEquiv r θ).symm.toRingHom := by
  have hcat : CommRingCat.ofHom (chartSection (secondCoordinateChartIso r θ)
        (Over.mk (𝟙 (coordinateProjectivePatch r θ 2)))) =
      CommRingCat.ofHom (secondCoordinateSectionsEquiv r θ).symm.toRingHom := by
    rw [chartSection_top]
    exact basicOpen_sectionMap r θ 2 (secondCoordinateEquiv r θ).toRingEquiv
  exact congrArg CommRingCat.Hom.hom hcat

end CycleQ2GeometricProjectiveChartSections

end

end ConsolidatedGeometricProjectiveChartSections

section ConsolidatedGeometricProjectiveCanonical

/-!
## The actual canonical comparison on the projective curve

The actual sheaf of complex differentials is isomorphic, as a sheaf of
structure-ring modules, to the existing degree-one twisted sheaf whenever
both actual affine Jacobian ideals are the unit ideal and r is nonzero.
The common proof uses full affine Kähler frames, the actual affine scheme
charts, and their computed residue transition on the quartic denominator cover.

Two closed specializations are supplied: the sparse seed theta = 0, r^3 = 2,
and the literal complex incidence seed (r, theta) = (57, 1). Each uses its
own proved Jacobian certificates. No smoothness, local freeness, comparison
map, or geometric existence premise is left in either specialization.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace CycleQ2GeometricProjectiveCanonical.At

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
  CycleQ2GeometricProjectiveCurve CycleQ2GeometricProjectiveAffine
  CycleQ2GeometricProjectiveAffineCoefficients CycleQ2GeometricChartKaehler.At
  CycleQ2GeometricDifferentialSheaf CycleQ2GeometricAffineChartSections
  CycleQ2GeometricDifferentialChartTransport CycleQ2GeometricSheafKaehlerMap
  CycleQ2GeometricProjectiveChartSections CycleQ2GeometricProjectiveDifferentialForms.At
  CycleQ2GeometricModuleLocalIso CycleQ2GeometricModuleOverFrame
  CycleQ2GeometricCanonicalGluing
open CycleQ2GeometricChartKaehler (ChartJacobianCover)

/-- Equal actual section-ring maps give the same universal Kähler lift. -/
private theorem sectionLift_congr {X : TopCat.{0}}
    {R : X.Sheaf CommRingCat.{0}} {c : ℂ →+* R.obj.obj (op ⊤)}
    {M : SheafOfModules.{0} (ringSheaf R)}
    {d : PresheafOfModulesOfCommRing.Derivation' M.val (coefficientMap R c)} {O : Opens X}
    {A : Type} [CommRing A] [Algebra ℂ A]
    {f g : A →+* R.obj.obj (op O)}
    {hf : ∀ z : ℂ, f (algebraMap ℂ A z) = coefficientOn R c O z}
    {hg : ∀ z : ℂ, g (algebraMap ℂ A z) = coefficientOn R c O z}
    (hfg : f = g) (ω : KaehlerDifferential ℂ A) :
    sectionLift R c M d O f hf ω = sectionLift R c M d O g hg ω := by
  subst g
  rfl

/-- The oriented coefficient equivalence has inverse generator equal to
minus the first actual affine cofactor form. -/
def orientedFirstKaehlerEquiv (r θ : ℂ) (h : ChartJacobianCover r θ) :
    KaehlerDifferential ℂ (FirstChartRing r θ) ≃ₗ[FirstChartRing r θ] FirstChartRing r θ :=
  (firstChartKaehlerEquiv r θ h).trans (LinearEquiv.neg (FirstChartRing r θ))

theorem orientedFirstKaehlerEquiv_symm_one (r θ : ℂ) (h : ChartJacobianCover r θ) :
    (orientedFirstKaehlerEquiv r θ h).symm 1 = -firstChartForm r θ h := by
  apply (orientedFirstKaehlerEquiv r θ h).injective
  rw [LinearEquiv.apply_symm_apply]
  change 1 = -firstChartKaehlerEquiv r θ h (-firstChartForm r θ h)
  rw [map_neg, firstChartKaehlerEquiv_firstChartForm, neg_neg]

theorem secondKaehlerEquiv_symm_one (r θ : ℂ) (h : ChartJacobianCover r θ) :
    (secondChartKaehlerEquiv r θ h).symm 1 = secondChartForm r θ h := by
  apply (secondChartKaehlerEquiv r θ h).injective
  rw [LinearEquiv.apply_symm_apply, secondChartKaehlerEquiv_secondChartForm]

/-- Restriction retains the actual linear maps on every smaller subopen. -/
private def restrictFrame {X : TopCat.{0}} {R : X.Sheaf CommRingCat.{0}}
    {M : SheafOfModules.{0} (TwistedModule.ringSheaf R)} {U V : Opens X}
    (e : LocalFrame R M U) (hVU : V ≤ U) : LocalFrame R M V where
  app O hO := e.app O (hO.trans hVU)
  naturality hPO hO s := e.naturality hPO (hO.trans hVU) s

variable (r θ : ℂ) (h : ChartJacobianCover r θ)

/-- The actual differential sheaf frame on the entire first coordinate chart. -/
def firstCoordinateFrame :
    LocalFrame (projectiveCurve r θ).sheaf (projectiveDifferentialSheaf r θ)
      (coordinateProjectivePatch r θ 1) :=
  patchIsoOfOverFrame
    (chartFrameIso (firstCoordinateChartIso r θ) (projectiveToComplex r θ)
      (firstCoordinateChartIso_overComplex r θ) (orientedFirstKaehlerEquiv r θ h))

/-- The actual differential sheaf frame on the entire second coordinate chart. -/
def secondCoordinateFrame :
    LocalFrame (projectiveCurve r θ).sheaf (projectiveDifferentialSheaf r θ)
      (coordinateProjectivePatch r θ 2) :=
  patchIsoOfOverFrame
    (chartFrameIso (secondCoordinateChartIso r θ) (projectiveToComplex r θ)
      (secondCoordinateChartIso_overComplex r θ) (secondChartKaehlerEquiv r θ h))

/-- The inverse first coordinate frame is the previously constructed,
projectively oriented section of the actual differential sheaf. -/
theorem firstCoordinateFrame_generator :
    frameGenerator (firstCoordinateFrame r θ h) (coordinateProjectivePatch r θ 1) le_rfl =
      firstFormSection r θ h (projectiveDifferentialSheaf r θ)
        (projectiveUniversalDifferential r θ) := by
  change (chartFrameIso (firstCoordinateChartIso r θ) (projectiveToComplex r θ)
      (firstCoordinateChartIso_overComplex r θ) (orientedFirstKaehlerEquiv r θ h)).inv.val.app
      (op (chartTop (coordinateProjectivePatch r θ 1)))
      (1 : Γ(projectiveCurve r θ, coordinateProjectivePatch r θ 1)) = _
  rw [chartFrameIso_inv_one]
  unfold chartFrameSection firstFormSection
  rw [orientedFirstKaehlerEquiv_symm_one]
  exact sectionLift_congr (first_chartSection_top r θ) (-firstChartForm r θ h)

/-- The inverse second coordinate frame is the actual second cofactor form
in projective sheaf sections. -/
theorem secondCoordinateFrame_generator :
    frameGenerator (secondCoordinateFrame r θ h) (coordinateProjectivePatch r θ 2) le_rfl =
      secondFormSection r θ h (projectiveDifferentialSheaf r θ)
        (projectiveUniversalDifferential r θ) := by
  change (chartFrameIso (secondCoordinateChartIso r θ) (projectiveToComplex r θ)
      (secondCoordinateChartIso_overComplex r θ) (secondChartKaehlerEquiv r θ h)).inv.val.app
      (op (chartTop (coordinateProjectivePatch r θ 2)))
      (1 : Γ(projectiveCurve r θ, coordinateProjectivePatch r θ 2)) = _
  rw [chartFrameIso_inv_one]
  unfold chartFrameSection secondFormSection
  rw [secondKaehlerEquiv_symm_one]
  exact sectionLift_congr (second_chartSection_top r θ) (secondChartForm r θ h)

/-- The first frame on the original quartic denominator patch. -/
def firstDenominatorFrame :
    LocalFrame (projectiveCurve r θ).sheaf (projectiveDifferentialSheaf r θ)
      (firstProjectivePatch r θ) :=
  restrictFrame (firstCoordinateFrame r θ h) (firstProjectivePatch_le_firstCoordinate r θ)

/-- The second frame on the original quartic denominator patch. -/
def secondDenominatorFrame :
    LocalFrame (projectiveCurve r θ).sheaf (projectiveDifferentialSheaf r θ)
      (secondProjectivePatch r θ) :=
  restrictFrame (secondCoordinateFrame r θ h) (secondProjectivePatch_le_secondCoordinate r θ)

theorem firstDenominatorFrame_generator :
    frameGenerator (firstDenominatorFrame r θ h) (firstProjectivePatch r θ) le_rfl =
      firstDenominatorForm r θ h (projectiveDifferentialSheaf r θ)
        (projectiveUniversalDifferential r θ) := by
  change frameGenerator (firstCoordinateFrame r θ h) (firstProjectivePatch r θ)
      (firstProjectivePatch_le_firstCoordinate r θ) = _
  rw [← frameGenerator_naturality (firstCoordinateFrame r θ h)
    (firstProjectivePatch_le_firstCoordinate r θ) le_rfl,
    firstCoordinateFrame_generator]
  rfl

theorem secondDenominatorFrame_generator :
    frameGenerator (secondDenominatorFrame r θ h) (secondProjectivePatch r θ) le_rfl =
      secondDenominatorForm r θ h (projectiveDifferentialSheaf r θ)
        (projectiveUniversalDifferential r θ) := by
  change frameGenerator (secondCoordinateFrame r θ h) (secondProjectivePatch r θ)
      (secondProjectivePatch_le_secondCoordinate r θ) = _
  rw [← frameGenerator_naturality (secondCoordinateFrame r θ h)
    (secondProjectivePatch_le_secondCoordinate r θ) le_rfl,
    secondCoordinateFrame_generator]
  rfl

/-- On the actual denominator overlap, the inverse generators satisfy the
transition unit of the existing degree-one sheaf. -/
theorem denominatorFrame_transition :
    frameGenerator (secondDenominatorFrame r θ h) (overlapProjectivePatch r θ)
        ((overlapProjectivePatch_eq r θ).le.trans inf_le_right) =
      (projectiveTransitionUnit r θ : Γ(projectiveCurve r θ, overlapProjectivePatch r θ)) •
        frameGenerator (firstDenominatorFrame r θ h) (overlapProjectivePatch r θ)
          ((overlapProjectivePatch_eq r θ).le.trans inf_le_left) := by
  rw [← frameGenerator_naturality (secondDenominatorFrame r θ h)
      ((overlapProjectivePatch_eq r θ).le.trans inf_le_right) le_rfl,
    ← frameGenerator_naturality (firstDenominatorFrame r θ h)
      ((overlapProjectivePatch_eq r θ).le.trans inf_le_left) le_rfl,
    secondDenominatorFrame_generator, firstDenominatorFrame_generator]
  exact projective_differential_transition r θ h

/-- The actual differential sheaf and degree-one module sheaf are identified
using the two proved chart Jacobian ideals and the actual quartic open cover. -/
def projectiveCanonicalIso (hr : r ≠ 0) : projectiveDifferentialSheaf r θ ≅ degreeOneModuleSheaf r θ :=
  canonicalIsoOfOverlap (projectiveCurve r θ).sheaf
    (firstProjectivePatch r θ) (secondProjectivePatch r θ) (overlapProjectivePatch r θ)
    (overlapProjectivePatch_eq r θ) (projectiveTransitionUnit r θ)
    (projectiveDifferentialSheaf r θ) (firstDenominatorFrame r θ h) (secondDenominatorFrame r θ h)
    (projective_twoOpen_cover r θ hr)
    (denominatorFrame_transition r θ h)

end CycleQ2GeometricProjectiveCanonical.At

namespace CycleQ2GeometricProjectiveCanonical
open CycleQ2GeometricChartKaehler CycleQ2GeometricProjectiveCurve
  CycleQ2GeometricDifferentialSheaf CategoryTheory

/-! The original sparse comparison and the literal-incidence comparison use
exactly the same constructions, with their separately proved Jacobian covers. -/

abbrev orientedFirstKaehlerEquiv (r : ℂ) (hr : r ^ 3 = 2) :=
  At.orientedFirstKaehlerEquiv r 0 (sparseChartJacobianCover r hr)

abbrev orientedFirstKaehlerEquiv_symm_one (r : ℂ) (hr : r ^ 3 = 2) :=
  At.orientedFirstKaehlerEquiv_symm_one r 0 (sparseChartJacobianCover r hr)

abbrev secondKaehlerEquiv_symm_one (r : ℂ) (hr : r ^ 3 = 2) :=
  At.secondKaehlerEquiv_symm_one r 0 (sparseChartJacobianCover r hr)

abbrev firstCoordinateFrame (r : ℂ) (hr : r ^ 3 = 2) :=
  At.firstCoordinateFrame r 0 (sparseChartJacobianCover r hr)

abbrev secondCoordinateFrame (r : ℂ) (hr : r ^ 3 = 2) :=
  At.secondCoordinateFrame r 0 (sparseChartJacobianCover r hr)

abbrev firstCoordinateFrame_generator (r : ℂ) (hr : r ^ 3 = 2) :=
  At.firstCoordinateFrame_generator r 0 (sparseChartJacobianCover r hr)

abbrev secondCoordinateFrame_generator (r : ℂ) (hr : r ^ 3 = 2) :=
  At.secondCoordinateFrame_generator r 0 (sparseChartJacobianCover r hr)

abbrev firstDenominatorFrame (r : ℂ) (hr : r ^ 3 = 2) :=
  At.firstDenominatorFrame r 0 (sparseChartJacobianCover r hr)

abbrev secondDenominatorFrame (r : ℂ) (hr : r ^ 3 = 2) :=
  At.secondDenominatorFrame r 0 (sparseChartJacobianCover r hr)

abbrev firstDenominatorFrame_generator (r : ℂ) (hr : r ^ 3 = 2) :=
  At.firstDenominatorFrame_generator r 0 (sparseChartJacobianCover r hr)

abbrev secondDenominatorFrame_generator (r : ℂ) (hr : r ^ 3 = 2) :=
  At.secondDenominatorFrame_generator r 0 (sparseChartJacobianCover r hr)

abbrev denominatorFrame_transition (r : ℂ) (hr : r ^ 3 = 2) :=
  At.denominatorFrame_transition r 0 (sparseChartJacobianCover r hr)

/-- The sparse canonical comparison, preserving its original statement. -/
def projectiveCanonicalIso (r : ℂ) (hr : r ^ 3 = 2) :
    projectiveDifferentialSheaf r 0 ≅ degreeOneModuleSheaf r 0 :=
  At.projectiveCanonicalIso r 0 (sparseChartJacobianCover r hr) (by
    intro hz
    simp [hz] at hr)

/-- The actual canonical comparison at the literal complex incidence seed.
Both affine Jacobian covers are supplied by their exact arithmetic certificates. -/
def literalProjectiveCanonicalIso :
    projectiveDifferentialSheaf 57 1 ≅ degreeOneModuleSheaf 57 1 :=
  At.projectiveCanonicalIso 57 1 literalChartJacobianCover (by norm_num)

end CycleQ2GeometricProjectiveCanonical
end

end ConsolidatedGeometricProjectiveCanonical

end

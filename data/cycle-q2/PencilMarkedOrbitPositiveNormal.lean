import Proposal.PencilMarkedOrbitOriginalNormal
import Proposal.PencilMarkedOrbitCurveFrames

/-! The degree-seven residue onto the original curve is its degree-five
hyperplane twist. The comparison uses the true inverse-square normal line
and intertwines all ambient projective-coordinate changes. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2PencilMarkedOrbitPositiveNormal
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
  CycleQ2PencilMarkedOrbitCurveKernel CycleQ2PencilMarkedOrbitDivisorCharts
  CycleQ2PencilMarkedOrbitDivisorSummands CycleQ2SeedProjectiveImageCocycle
  CycleQ2PencilMarkedOrbitAffineModels CycleQ2PencilMarkedOrbitCurveTwists
  CycleQ2PencilMarkedOrbitCurveFrames CycleQ2HodgeAtlasLine CycleQ2GeometricIntrinsicNormal
  CycleQ2GeometricProjectiveCurve

abbrev pre (A : Chart) := original ⁻¹ᵁ A.V
abbrev within (A : Chart) : pre A ≤ U A.i := original.preimage_mono A.within
abbrev frameOf (d : ℤ) (A : Chart) := frameAt d A.i (pre A) (within A)
abbrev curvePush (d : ℤ) := (CycleQ2ClosedEmbeddingSheafExact.push original.base).obj (lineSheaf d)
abbrev twistRes (d : ℤ) {A B : Chart} (h : B.V ≤ A.V) :=
  CycleQ2SeedSectionSheafLocal.moduleRes (line (twist d)) (original.preimage_mono h)

variable {A B : Chart}
abbrev factor (h : B.V ≤ A.V) := unit A.i B.i (pre B) ((original.preimage_mono h).trans (within A)) (within B)
abbrev cres (h : B.V ≤ A.V) := C₀.presheaf.map (homOfLE (original.preimage_mono h)).op

theorem coeff_pull (d : ℕ) (h : B.V ≤ A.V) : original.app B.V (coefficient d h) = ((factor h ^ d).val) := by
  have H := unit_on A.i B.i B.V (h.trans A.within) B.within (pre B) le_rfl
  change original.app B.V ((transitionUnit A.i B.i B.V _ _).val ^ d) = (factor h).val ^ d
  rw [map_pow]
  apply congrArg (· ^ d)
  exact congrArg Units.val H.symm

theorem frame_restrict (d : ℤ) (h : B.V ≤ A.V) (s : (lineSheaf d).obj.obj (op (pre A))) :
    frameOf d B (twistRes d h s) = (factor h ^ d).val * cres h (frameOf d A s) := by
  have e := coordinate_transition (twist d) B.i A.i (pre B) (within B)
    ((original.preimage_mono h).trans (within A)) (twistRes d h s)
  exact e.trans (congrArg (fun z : Γ(C₀,pre B) => (factor h ^ d).val * z)
    (coordinate_restrict (twist d) A.i (within A) (original.preimage_mono h) s))

def convert (A : Chart) : (lineSheaf 5).obj.obj (op (pre A)) ≃+ (lineSheaf (-2)).obj.obj (op (pre A)) :=
  (frameOf 5 A).toAddEquiv.trans (frameOf (-2) A).symm.toAddEquiv

theorem convert_res (h : B.V ≤ A.V) (s : (lineSheaf 5).obj.obj (op (pre A))) :
    convert B (twistRes 5 h s) = original.app B.V (coefficient 7 h) • twistRes (-2) h (convert A s) := by
  apply (frameOf (-2) B).injective
  let u := factor h
  let C := original.app B.V (coefficient 7 h)
  have ex : u ^ (7 : ℕ) * u ^ (-2 : ℤ) = u ^ (5 : ℤ) := by
    rw [←zpow_natCast,←zpow_add]
    rfl
  have ev : frameOf (-2) A (convert A s) = frameOf 5 A s := (frameOf (-2) A).apply_symm_apply _
  calc
    _ = frameOf 5 B (twistRes 5 h s) := (frameOf (-2) B).apply_symm_apply _
    _ = _ := frame_restrict 5 h s
    _ = u.val ^ 7 * ((u ^ (-2 : ℤ)).val * cres h (frameOf 5 A s)) := by
      rw [←mul_assoc,←Units.val_pow_eq_pow_val,←Units.val_mul,ex]
    _ = C * frameOf (-2) B (twistRes (-2) h (convert A s)) := by
      rw [frame_restrict (-2) h (convert A s),ev]
      exact congrArg (· * _) (coeff_pull 7 h).symm
    _ = _ := ((frameOf (-2) B).map_smul C _).symm

def negativeNormal : (Scheme.Modules.pushforward original).obj (line (twist (-2))) ≅
    (show Surface.Modules from normalDirectImageSheaf original) :=
  (Scheme.Modules.pushforward original).mapIso (negativeIso ≪≫ CycleQ2IntrinsicNormalModel.intrinsicNormalIso.symm) ≪≫
    CycleQ2NormalPushforwardIso.actualNormalPushforwardIso 57 1

abbrev negativeAt (A : Chart) :=
  ((SheafOfModules.evaluation Surface.ringCatSheaf (op A.V)).mapIso negativeNormal).toLinearEquiv

def oldFrame (A : Chart) (a : IsAffineOpen A.V) : (lineSheaf (-2)).obj.obj (op (pre A)) ≃+ N A 0 :=
  (negativeAt A).toAddEquiv.trans (CycleQ2PencilMarkedOrbitOriginalNormal.coord A a)

local instance lineModule (d : ℤ) (A : Chart) : Module Γ(C₀,pre A) ((lineSheaf d).obj.obj (op (pre A))) :=
  ((line (twist d)).val.obj (op (pre A))).isModule

theorem oldFrame_smul (A : Chart) (a : IsAffineOpen A.V) (r : scalar A)
    (s : (lineSheaf (-2)).obj.obj (op (pre A))) : oldFrame A a (original.app A.V r • s) = r • oldFrame A a s := by
  let K := (LinearEquiv.ofBijective (normalSectionEvaluationLinearMap original A.V)
    (CycleQ2PencilMarkedOrbitIntrinsicSections.evaluation_bijective original A.V a)).trans
    ((CycleQ2PencilMarkedOrbitOriginalNormal.idealEquiv A a).symm.arrowCongr
      (CycleQ2PencilMarkedOrbitOriginalNormal.valueEquiv A a).symm)
  exact (congrArg K ((negativeAt A).map_smul r s)).trans (K.map_smul r (negativeAt A s))

theorem oldFrame_res (a : IsAffineOpen A.V) (b : IsAffineOpen B.V) (h : B.V ≤ A.V)
    (s : (lineSheaf (-2)).obj.obj (op (pre A))) :
    oldFrame B b (twistRes (-2) h s) = partRes 0 h 0 (oldFrame A a s) := by
  have e := ConcreteCategory.congr_hom (negativeNormal.hom.val.naturality (homOfLE h).op) s
  exact (congrArg (CycleQ2PencilMarkedOrbitOriginalNormal.coord B b) e).trans
    (CycleQ2PencilMarkedOrbitOriginalNormal.coord_natural a b h (negativeAt A s))

theorem partRes_scale (d : ℕ) (h : B.V ≤ A.V) (j : Fin 3) (v : N A j) :
    coefficient d h • partRes 0 h j v = partRes d h j v := by
  apply CycleQ2PencilMarkedOrbitPoleRestriction.ext_on_image _ _ _ (Jmap h j)
  intro x
  change coefficient d h • partRes 0 h j v (movePart h j x) = partRes d h j v (movePart h j x)
  rw [CycleQ2PencilMarkedOrbitOriginalNormal.partRes_image,CycleQ2PencilMarkedOrbitOriginalNormal.partRes_image]
  change _ • ((↑(transitionUnit A.i B.i B.V _ _ ^ 0) : scalar B) • _) = _
  rw [pow_zero,Units.val_one,one_smul]

def model : AffineModel (component 7 0) (curvePush 5) where
  coord A a := (convert A).trans (oldFrame A a)
  natural {A B} a b h s := by
    change oldFrame B b (convert B (twistRes 5 h s)) = partRes 7 h 0 (oldFrame A a (convert A s))
    rw [convert_res,oldFrame_smul,oldFrame_res,partRes_scale]

def positiveIso : term 7 0 ≅ (CycleQ2ClosedEmbeddingSheafExact.push original.base).obj (CycleQ2PencilMarkedOrbitLine.F 5) :=
  CycleQ2PencilMarkedOrbitAffineModels.modelIso model ≪≫
    (CycleQ2ClosedEmbeddingSheafExact.push original.base).mapIso (pencilIso 5)

local instance : HasExt.{1} (CycleQ2GeometricSheafLocalIso.AddSheaf Surface) := HasExt.standard _
theorem hOne : Subsingleton ((term 7 0).H' 1 ⊤) := by
  let e := (CategoryTheory.Abelian.extFunctorObj (CycleQ2InjectiveCech.freeOpen (⊤ : Surface.Opens)) 1).mapIso positiveIso
  have h := CycleQ2PencilMarkedDivisorCohomology.orbit_hOne (Iso.refl Surface)
  have he : CycleQ2PencilMarkedDivisorCohomology.inclusion (Iso.refl Surface) = original :=
    Category.comp_id _
  rw [CycleQ2PencilMarkedDivisorCohomology.orbitTerm, he] at h
  exact ⟨fun _ _ => e.addCommGroupIsoToAddEquiv.injective (h.elim _ _)⟩

end CycleQ2PencilMarkedOrbitPositiveNormal
#print axioms CycleQ2PencilMarkedOrbitPositiveNormal.hOne

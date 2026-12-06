import Proposal.PencilMarkedOrbitIntrinsicSections
import Proposal.PencilMarkedOrbitAffineModels

/-! The unshifted residue summand is the intrinsic normal of the original
closed immersion. Its affine comparison uses evaluation on the curve ideal. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2PencilMarkedOrbitOriginalNormal
open CategoryTheory Opposite AlgebraicGeometry CycleQ2GeometricIntrinsicNormal
  CycleQ2PencilMarkedOrbitCurveKernel CycleQ2PencilMarkedOrbitDivisorCharts
  CycleQ2PencilMarkedOrbitDivisorSummands CycleQ2SeedProjectiveImageCocycle
  CycleQ2PencilMarkedOrbitIntrinsicSections CycleQ2PencilMarkedOrbitAffineModels
  CycleQ2PencilMarkedOrbitOverlapNormal CycleQ2GeometricProjectiveCurve

private instance : IsClosedImmersion original := CycleQ2ProjectiveClosedImmersion.curveToSurface_isClosedImmersion 57 1

abbrev actual := CycleQ2GeometricModuleLocalIso.addSheaf (show Surface.Modules from normalDirectImageSheaf original)
abbrev image (A : Chart) := (imageStructureModule original).val.obj (op A.V)

def valueEquiv (A : Chart) (a : IsAffineOpen A.V) : (scalar A ⧸ part A 0) ≃ₗ[scalar A] image A where
  __ := (curveSections A a).toAddEquiv
  map_smul' r q := by
    obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective q
    exact (original.app A.V).hom.map_mul r s

def idealEquiv (A : Chart) (a : IsAffineOpen A.V) : part A 0 ≃ₗ[scalar A] RingHom.ker (original.app A.V).hom :=
  LinearEquiv.ofEq _ _ (affine_kernel A a)

def coord (A : Chart) (a : IsAffineOpen A.V) : actual.obj.obj (op A.V) ≃+ N A 0 :=
  ((LinearEquiv.ofBijective (normalSectionEvaluationLinearMap original A.V) (evaluation_bijective original A.V a)).trans
    ((idealEquiv A a).symm.arrowCongr (valueEquiv A a).symm)).toAddEquiv

theorem coord_eval (A : Chart) (a : IsAffineOpen A.V) (s : actual.obj.obj (op A.V)) (x : part A 0) :
    valueEquiv A a (coord A a s x) = normalSectionEvaluate original A.V s (idealEquiv A a x) :=
  (valueEquiv A a).apply_symm_apply _

variable {A B : Chart} (a : IsAffineOpen A.V) (b : IsAffineOpen B.V) (h : B.V ≤ A.V)

theorem value_natural (q : scalar A ⧸ part A 0) :
    valueEquiv B b (quotientRes h 0 q) = (imageStructureModule original).val.map (homOfLE h).op (valueEquiv A a q) := by
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ConcreteCategory.congr_hom (original.naturality (homOfLE h).op) r

theorem ideal_natural (x : part A 0) : idealEquiv B b (movePart h 0 x) =
    kernelSectionRestrict original (homOfLE h) (idealEquiv A a x) :=
  Subtype.ext (kernelSectionRestrict_coe original (homOfLE h) (idealEquiv A a x)).symm

/-- Weighted restriction on an individual normal is multiplication by the
projective transition followed by the ordinary restriction of its value. -/
theorem partRes_image (d : ℕ) (j : Fin 3) (v : N A j) (x : part A j) :
    partRes d h j v (movePart h j x) = coefficient d h • quotientRes h j (v x) :=
  (normalRes_image d h (single A j v) j x).trans (congrArg
    (fun f : N A j => coefficient d h • quotientRes h j (f x)) (single_same A j v))

theorem coord_natural (s : actual.obj.obj (op A.V)) :
    coord B b (CycleQ2GeometricSheafLocalIso.res actual h s) = partRes 0 h 0 (coord A a s) := by
  apply CycleQ2PencilMarkedOrbitPoleRestriction.ext_on_image (resMap A.V h) _ _ (Jmap h 0)
  intro x
  apply (valueEquiv B b).injective
  have H := normalSectionEvaluate_restrict original (homOfLE h) s (idealEquiv A a x)
  calc
    _ = normalSectionEvaluate original B.V ((normalDirectImageSheaf original).val.map (homOfLE h).op s)
        (idealEquiv B b (movePart h 0 x)) := coord_eval B b _ _
    _ = _ := (congrArg (normalSectionEvaluate original B.V _) (ideal_natural a b h x)).trans H
    _ = _ := congrArg ((imageStructureModule original).val.map (homOfLE h).op) (coord_eval A a s x).symm
    _ = _ := (value_natural a b h _).symm
    _ = _ := congrArg (valueEquiv B b) (by
      rw [partRes_image]
      change _ = (↑(transitionUnit A.i B.i B.V _ _ ^ 0) : scalar B) • _
      rw [pow_zero,Units.val_one,one_smul])

def model : AffineModel (component 0 0) actual where
  coord := coord
  natural := coord_natural

def originalIso : term 0 0 ≅ actual := CycleQ2PencilMarkedOrbitAffineModels.modelIso model

end CycleQ2PencilMarkedOrbitOriginalNormal
#print axioms CycleQ2PencilMarkedOrbitOriginalNormal.originalIso

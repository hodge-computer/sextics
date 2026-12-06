import Proposal.PencilMarkedOrbitCyclicIdeals
import Proposal.PencilMarkedOrbitNormalTransport
import Proposal.PencilMarkedOrbitPositiveNormal

/-! The twisted normal of each orbit component is the direct image of the
degree-five line on the original curve under its translated immersion. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2PencilMarkedOrbitTranslatedNormal
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
  CycleQ2SeedProjectiveImageCocycle CycleQ2PencilMarkedOrbitDivisorCharts
  CycleQ2PencilMarkedOrbitDivisorSummands CycleQ2PencilMarkedOrbitCyclicIdeals
  CycleQ2PencilMarkedOrbitNormalTransport CycleQ2PencilMarkedOrbitAffineModels
  CycleQ2PencilMarkedOrbitOriginalNormal CycleQ2PencilMarkedOrbitOverlapNormal
  CycleQ2PencilMarkedDivisorCohomology CycleQ2PencilMarkedOrbitCurveTwists
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

abbrev idealChange (j : Fin 3) (A : Chart) := onIdeal (ringEquiv j A) _ _ (component_image A j)
abbrev valChange (j : Fin 3) (A : Chart) := onValue (ringEquiv j A) _ _ (component_image A j)
abbrev raw (j : Fin 3) (A : Chart) := normal (ringEquiv j A) _ _ (component_image A j)

def changeNormal (d : ℕ) (j : Fin 3) (A : Chart) : N A j ≃+ N (pre j A) 0 :=
  (raw j A).toAddEquiv.trans ((gauge j A d • LinearEquiv.refl (scalar (pre j A)) (N (pre j A) 0)).toAddEquiv)

theorem change_eval (d : ℕ) (j : Fin 3) (A : Chart) (v : N A j) (x : part A j) :
    changeNormal d j A v (idealChange j A x) = (gauge j A d).val • valChange j A (v x) := by
  change (gauge j A d).val • raw j A v (idealChange j A x) = _
  exact congrArg ((gauge j A d).val • ·) (evaluate _ _ _ _ v x)

variable {A B : Chart}
theorem res_comm (j : Fin 3) (h : B.V ≤ A.V) (r : scalar A) :
    ringEquiv j B (resMap A.V h r) = resMap (pre j A).V (lifted j h) (ringEquiv j A r) :=
  ConcreteCategory.congr_hom ((action j).hom.naturality (homOfLE h).op) r

theorem ideal_comm (j : Fin 3) (h : B.V ≤ A.V) (x : part A j) :
    idealChange j B (movePart h j x) = movePart (lifted j h) 0 (idealChange j A x) :=
  Subtype.ext (res_comm j h x)
theorem value_comm (j : Fin 3) (h : B.V ≤ A.V) (q : scalar A ⧸ part A j) :
    valChange j B (quotientRes h j q) = quotientRes (lifted j h) 0 (valChange j A q) := by
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective q
  exact congrArg (Ideal.Quotient.mk _) (res_comm j h r)

private theorem quotient_smul (h : B.V ≤ A.V) (j : Fin 3) (r : scalar A) (q : scalar A ⧸ part A j) :
    quotientRes h j (r • q) = resMap A.V h r • quotientRes h j q := by
  obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective q
  exact congrArg (Ideal.Quotient.mk _) ((resMap A.V h).map_mul r s)

theorem change_res (d : ℕ) (j : Fin 3) (h : B.V ≤ A.V) (v : N A j) :
    changeNormal d j B (partRes d h j v) = partRes d (lifted j h) 0 (changeNormal d j A v) := by
  apply CycleQ2PencilMarkedOrbitPoleRestriction.ext_on_image _ _ _ (Jmap (lifted j h) 0)
  intro y
  obtain ⟨x,rfl⟩ := (idealChange j A).surjective y
  calc
    _ = (gauge j B d).val • valChange j B (partRes d h j v (movePart h j x)) :=
      (congrArg (changeNormal d j B (partRes d h j v)) (ideal_comm j h x).symm).trans
        (change_eval d j B _ _)
    _ = _ := congrArg (fun q : scalar B ⧸ part B j => (gauge j B d).val • valChange j B q) (partRes_image h d j v x)
    _ = _ := by
      rw [LinearEquiv.map_smulₛₗ,value_comm,smul_smul]
      change ((gauge j B d).val * ringEquiv j B (coefficient d h)) • _ =
        partRes d (lifted j h) 0 _ (movePart (lifted j h) 0 (idealChange j A x))
      rw [corrected_transition d j h,mul_smul,partRes_image,change_eval,quotient_smul]

abbrev target (j : Fin 3) := (CycleQ2ClosedEmbeddingSheafExact.push (inclusion (action j)).base).obj (lineSheaf 5)

def model (j : Fin 3) : AffineModel (component 7 j) (target j) where
  coord A a := (CycleQ2PencilMarkedOrbitPositiveNormal.model.coord (pre j A) (a.preimage (action j).hom)).trans
    (changeNormal 7 j A).symm
  natural {A B} a b h s := by
    apply (changeNormal 7 j B).injective
    refine ((changeNormal 7 j B).apply_symm_apply _).trans ?_
    have eq := CycleQ2PencilMarkedOrbitPositiveNormal.model.natural (A := pre j A) (B := pre j B)
      (a.preimage (action j).hom) (b.preimage (action j).hom) (lifted j h) s
    refine eq.trans ((congrArg (partRes 7 (lifted j h) 0) ((changeNormal 7 j A).apply_symm_apply _).symm).trans ?_)
    exact (change_res 7 j h _).symm

def translatedIso (j : Fin 3) : term 7 j ≅ orbitTerm (action j) :=
  CycleQ2PencilMarkedOrbitAffineModels.modelIso (model j) ≪≫
    (CycleQ2ClosedEmbeddingSheafExact.push (inclusion (action j)).base).mapIso (CycleQ2PencilMarkedOrbitCurveFrames.pencilIso 5)

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
local instance : HasExt.{1} (CycleQ2GeometricSheafLocalIso.AddSheaf Surface) := HasExt.standard _

theorem hOne : Subsingleton ((CycleQ2PencilMarkedOrbitDivisorSequence.sequence 7).X₂.H' 1 ⊤) :=
  middle_hOne action _ (CycleQ2PencilMarkedOrbitDivisorSequence.shortExact 7)
    (CycleQ2PencilMarkedOrbitDivisorLine.leftIso 7)
    (quotientIso 7 ≪≫ biproduct.mapIso translatedIso)

end CycleQ2PencilMarkedOrbitTranslatedNormal
#print axioms CycleQ2PencilMarkedOrbitTranslatedNormal.hOne

import Proposal.QcrGysinBTMonicProjectiveTrace

/-!
# Closed seven-open bridge cochains

The factorial-normalized alternating cochain has four prescribed ordered faces.
Its sole full-overlap Čech relation is `A - B - U - V = 0`, with the exact
replacement permutation sign. Restriction to any covering six-open face gives
its normalized top cochain and the same canonical de Rham class.

This module supplies the bridge mechanism for given affine opens and closed
face forms. It does not construct the homogeneous monic opens on `ambientP5L`
or the fraction forms on their intersections. The concrete stage classes,
four-step comparison, and monic fraction evaluation remain unproved here.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped BigOperators
open HodgeComputer.CechDeRham
open QcrSymbols QcrGysinBT QcrGysinBTFinal QcrGysinBTTheorem
open QcrGysinBTFinalGlue QcrGysinBTClosing QcrGysinBTNormalCup
open QcrGysinBTStdResidue QcrGysinBTStdData QcrGysinBTStdSeal
open QcrGysinClass hiding sX hX iX
open QcrHypersurfaceResidue (sP5 hP5 traceP5)
open QcrHypersurfaceBridge (sX hX)

attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] H_dR_cup H_dR_support_cup_right
attribute [local irreducible] kunnethPushforward H_dR_kunnethMap H_dR_kunnethEquiv
attribute [local irreducible] traceP5 projectiveCurveSupportExcision projectiveExcisionTrace
attribute [local irreducible] supportedDivisorGysin projectiveDivisorRestrictionHom
attribute [local irreducible] projectiveHypersurfaceDivisorData projectiveRestrictedDivisorData
attribute [local irreducible] QcrGysinClassClosing.gammaSupported
attribute [local irreducible] correspondenceTrace restrictedCurveTrace
attribute [local irreducible] ambientToProjective sAmbientP5L sAmbientXL
attribute [local irreducible] projectiveHypersurfaceComplement projectiveCurveComplement
attribute [local irreducible] projectiveComplementInCurveComplement ambientCurveComplementMap

open QcrGysinBinding QcrGysinBindingFinal QcrTraceForm QcrTraceFormInstance
open QcrPfaffianFamily (PfaffianField)
open QcrGysinClassFinal QcrGysinClassClosing QcrCurveIncidence

attribute [local irreducible] incidenceSupportedCup curveTrace_dR ratFuncResidueClass
attribute [local irreducible] QcrGysinBTFourNormal.curveClass QcrGysinBTFourNormal.finiteCurveTrace

namespace QcrGysinBTMonicProjectiveTraceClose

open QcrGysinBTMonicProjectiveTrace

section BridgeFaces

universe u
variable {K : Type u} [Field K] [CharZero K] {X : Scheme.{u}}
variable (s : X ⟶ Spec (CommRingCat.of K)) (V : Fin 7 → X.Opens) (p : ℕ)

/-- Ordered six-fold intersection omitting the indicated bridge chart. -/
abbrev bridgeFace (j : Fin 7) : Fin 6 → Fin 7 := j.succAbove

/-- The old generator replaced at the `k`th elementary swap. -/
abbrev bridgeSwapFace (k : Fin 4) : Fin 7 := (Fin.natAdd 2 k).castSucc

/-- Move the appended chart back to the old generator's ordered position. -/
def bridgeReplacementPermutation (k : Fin 4) : Equiv.Perm (Fin 6) :=
  ![Equiv.swap 4 5 * Equiv.swap 3 4 * Equiv.swap 2 3,
    Equiv.swap 4 5 * Equiv.swap 3 4, Equiv.swap 4 5, 1] k

/-- The new stage index preserves all old positions except the replaced generator. -/
def bridgeReplacementIndex (k : Fin 4) (i : Fin 6) : Fin 7 :=
  if i = Fin.natAdd 2 k then 6 else i.castSucc

/-- The order-preserving face and the explicit permutation give the new stage order. -/
theorem bridgeReplacementPermutation_index (k : Fin 4) :
    bridgeFace (bridgeSwapFace k) ∘ bridgeReplacementPermutation k =
      bridgeReplacementIndex k := by
  funext i
  fin_cases k <;> fin_cases i <;> decide

/-- The exact permutation units for the four swaps are `-1, +1, -1, +1`. -/
theorem bridgeReplacementPermutation_sign (k : Fin 4) :
    (Equiv.Perm.sign (bridgeReplacementPermutation k) : ℤ) = (-1 : ℤ) ^ (k.val + 3) := by
  fin_cases k <;> norm_num [bridgeReplacementPermutation, map_mul, Equiv.Perm.sign_swap]

/-- The Čech face sign times the new stage permutation sign is always `-1`. -/
theorem bridgeReplacement_cech_sign (k : Fin 4) :
    (-1 : ℤ) ^ (bridgeSwapFace k).val *
      (Equiv.Perm.sign (bridgeReplacementPermutation k) : ℤ) = -1 := by
  rw [bridgeReplacementPermutation_sign]
  fin_cases k <;> norm_num

/-- The seven independent ordered faces, with the frozen factorial normalization. -/
def bridgeFaces (η : ∀ j : Fin 7, deRhamSec s (opensInter V (bridgeFace j)) p) :
    cechAltSubmodule s V p 5 :=
  ∑ j, alternatingTop s p V (bridgeFace j) (η j)

private theorem alternatingTop_other_face (i j : Fin 7) (hij : i ≠ j)
    (η : deRhamSec s (opensInter V (bridgeFace i)) p) :
    (alternatingTop s p V (bridgeFace i) η).val (bridgeFace j) = 0 := by
  change ((Nat.factorial 6 : K)⁻¹) •
    (∑ σ : Equiv.Perm (Fin 6), (Equiv.Perm.sign σ : ℤ) •
      deRhamSecRes s (le_of_eq (opensInter_comp_perm V (bridgeFace j) σ).symm) p
        (orderedTop s p V (bridgeFace i) η (bridgeFace j ∘ σ))) = 0
  have hne (σ : Equiv.Perm (Fin 6)) : bridgeFace j ∘ σ ≠ bridgeFace i := by
    intro he
    have hr := congrArg Set.range he
    simp only [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, bridgeFace,
      Fin.range_succAbove] at hr
    have hi : i ∈ ({j}ᶜ : Set (Fin 7)) := hij
    rw [hr] at hi
    exact hi rfl
  simp only [orderedTop, dite_eq_right (hne _), map_zero, smul_zero, Finset.sum_const_zero]

/-- Each face has exactly its prescribed ordered value. -/
theorem bridgeFaces_eval
    (η : ∀ j : Fin 7, deRhamSec s (opensInter V (bridgeFace j)) p) (j : Fin 7) :
    (bridgeFaces s V p η).val (bridgeFace j) = η j := by
  change (∑ i, alternatingTop s p V (bridgeFace i) (η i)).val (bridgeFace j) = _
  simp only [Submodule.coe_sum]
  change (∑ i, (alternatingTop s p V (bridgeFace i) (η i)).val (bridgeFace j)) = _
  rw [Finset.sum_eq_single j]
  · exact alternatingTop_eval s p V (bridgeFace j) (η j) Fin.succAbove_right_injective
  · intro i _ hij
    exact alternatingTop_other_face s V p i j hij (η i)
  · simp

/-- The de Rham differential vanishes when all seven face forms are closed. -/
theorem bridgeFaces_deRham_closed
    (η : ∀ j : Fin 7, deRhamSec s (opensInter V (bridgeFace j)) p)
    (hη : ∀ j, deRhamDiff K _ p (η j) = 0) (α : Fin 6 → Fin 7) :
    deRhamDiff K _ p ((bridgeFaces s V p η).val α) = 0 := by
  change deRhamDiff K _ p
    (∑ j, (alternatingTop s p V (bridgeFace j) (η j)).val α) = 0
  rw [map_sum]
  exact Finset.sum_eq_zero fun j _ ↦ alternatingTop_closed s p V (bridgeFace j) (η j) (hη j) α

/-- Restriction of a face form to the full seven-fold overlap. -/
def bridgeFaceRes (j : Fin 7) :
    deRhamSec s (opensInter V (bridgeFace j)) p →ₗ[K]
      deRhamSec s (opensInter V (id : Fin 7 → Fin 7)) p :=
  deRhamSecRes s (opensInter_le_face V id j) p

/-- Closedness requires only the signed identity on the unique full overlap. -/
theorem bridgeFaces_cech_closed
    (η : ∀ j : Fin 7, deRhamSec s (opensInter V (bridgeFace j)) p)
    (hη : ∑ j, (-1 : ℤ) ^ j.val • bridgeFaceRes s V p j (η j) = 0) :
    cechDiff s V p 5 (bridgeFaces s V p η).val = 0 := by
  have hAlt : IsAltCech s V (cechDiff s V p 5 (bridgeFaces s V p η).val) := by
    have he := LinearMap.congr_fun (cechAltProj_comm_cechDiff s V p 5)
      (bridgeFaces s V p η).val
    simp only [LinearMap.comp_apply,
      cechAltProj_of_isAlt s V p 5 _ (bridgeFaces s V p η).property] at he
    exact he ▸ cechAltProj_isAlt s V p 6 _
  apply IsAltCech.ext_top s V hAlt (cechAltSubmodule s V p 6).zero_mem
  change (∑ j : Fin 7, (-1 : ℤ) ^ j.val •
    deRhamSecRes s (opensInter_le_face V id j) p
      ((bridgeFaces s V p η).val (bridgeFace j))) = 0
  simpa only [bridgeFaces_eval, bridgeFaceRes] using hη

private theorem fourFace_sum {M : Fin 7 → Type*} [∀ j, AddCommGroup (M j)]
    {T : Type*} [AddCommGroup T] (f : ∀ j, M j →+ T) (k : Fin 4)
    (A : M 6) (B : M (bridgeSwapFace k)) (U : M 0) (W : M 1) :
    (∑ j : Fin 7, (-1 : ℤ) ^ j.val • f j
      (Function.update (Function.update (Function.update
        (Function.update (fun j ↦ (0 : M j)) 6 A) (bridgeSwapFace k)
          ((Equiv.Perm.sign (bridgeReplacementPermutation k) : ℤ) • B)) 0 (-U)) 1 W j)) =
      f 6 A - f (bridgeSwapFace k) B - f 0 U - f 1 W := by
  fin_cases k <;>
    simp [Function.update, bridgeReplacementPermutation_sign, Fin.sum_univ_succ] <;> abel

/-- Four-face bridge data. The omitted `x` face is negative, and the omitted `z`
face is positive; the new stage face carries its exact permutation unit. -/
def fourFaceForms (k : Fin 4)
    (A : deRhamSec s (opensInter V (bridgeFace 6)) p)
    (B : deRhamSec s (opensInter V (bridgeFace (bridgeSwapFace k))) p)
    (U : deRhamSec s (opensInter V (bridgeFace 0)) p)
    (W : deRhamSec s (opensInter V (bridgeFace 1)) p) :
    ∀ j : Fin 7, deRhamSec s (opensInter V (bridgeFace j)) p :=
  Function.update (Function.update (Function.update
    (Function.update (fun j ↦ (0 : deRhamSec s (opensInter V (bridgeFace j)) p)) 6 A)
      (bridgeSwapFace k) ((Equiv.Perm.sign (bridgeReplacementPermutation k) : ℤ) • B))
        0 (-U)) 1 W

section FourFaceValues

variable (k : Fin 4)
variable (A : deRhamSec s (opensInter V (bridgeFace 6)) p)
variable (B : deRhamSec s (opensInter V (bridgeFace (bridgeSwapFace k))) p)
variable (U : deRhamSec s (opensInter V (bridgeFace 0)) p)
variable (W : deRhamSec s (opensInter V (bridgeFace 1)) p)

omit [CharZero K] in
/-- The face omitting the appended chart is the old stage form. -/
theorem fourFaceForms_old : fourFaceForms s V p k A B U W 6 = A := by
  fin_cases k <;> rfl

omit [CharZero K] in
/-- The face omitting the old generator has the exact replacement permutation unit. -/
theorem fourFaceForms_new :
    fourFaceForms s V p k A B U W (bridgeSwapFace k) =
      (Equiv.Perm.sign (bridgeReplacementPermutation k) : ℤ) • B := by
  fin_cases k <;> rfl

omit [CharZero K] in
/-- The omitted first coordinate face is negative. -/
theorem fourFaceForms_x : fourFaceForms s V p k A B U W 0 = -U := rfl

omit [CharZero K] in
/-- The omitted second coordinate face is positive. -/
theorem fourFaceForms_z : fourFaceForms s V p k A B U W 1 = W := rfl

end FourFaceValues

omit [CharZero K] in
/-- No other ordered face occurs in the four-face bridge data. -/
theorem fourFaceForms_support (k : Fin 4)
    (A : deRhamSec s (opensInter V (bridgeFace 6)) p)
    (B : deRhamSec s (opensInter V (bridgeFace (bridgeSwapFace k))) p)
    (U : deRhamSec s (opensInter V (bridgeFace 0)) p)
    (W : deRhamSec s (opensInter V (bridgeFace 1)) p)
    (j : Fin 7) (h6 : j ≠ 6) (hk : j ≠ bridgeSwapFace k) (h0 : j ≠ 0) (h1 : j ≠ 1) :
    fourFaceForms s V p k A B U W j = 0 := by
  simp only [fourFaceForms, Function.update_of_ne h1, Function.update_of_ne h0,
    Function.update_of_ne hk, Function.update_of_ne h6]

omit [CharZero K] in
/-- The bridge's full-overlap differential is literally `A - B - U - V`. -/
theorem fourFaceForms_cech_identity (k : Fin 4)
    (A : deRhamSec s (opensInter V (bridgeFace 6)) p)
    (B : deRhamSec s (opensInter V (bridgeFace (bridgeSwapFace k))) p)
    (U : deRhamSec s (opensInter V (bridgeFace 0)) p)
    (W : deRhamSec s (opensInter V (bridgeFace 1)) p) :
    (∑ j : Fin 7, (-1 : ℤ) ^ j.val •
      bridgeFaceRes s V p j (fourFaceForms s V p k A B U W j)) =
    bridgeFaceRes s V p 6 A - bridgeFaceRes s V p (bridgeSwapFace k) B -
      bridgeFaceRes s V p 0 U - bridgeFaceRes s V p 1 W := by
  exact fourFace_sum (fun j ↦ (bridgeFaceRes s V p j).toAddMonoidHom) k A B U W

private theorem face_update_closed {M N : Fin 7 → Type*} [∀ j, Zero (N j)]
    (f : ∀ j, M j → N j) (a : ∀ j, M j) (ha : ∀ j, f j (a j) = 0)
    (i : Fin 7) (v : M i) (hv : f i v = 0) :
    ∀ j, f j (Function.update a i v j) = 0 := by
  intro j
  by_cases hji : j = i
  · subst j
    simpa only [Function.update_self] using hv
  · simpa only [Function.update_of_ne hji] using ha j

omit [CharZero K] in
/-- Closedness of the four forms suffices for de Rham closedness of all face data. -/
theorem fourFaceForms_deRham_closed (k : Fin 4)
    (A : deRhamSec s (opensInter V (bridgeFace 6)) p)
    (B : deRhamSec s (opensInter V (bridgeFace (bridgeSwapFace k))) p)
    (U : deRhamSec s (opensInter V (bridgeFace 0)) p)
    (W : deRhamSec s (opensInter V (bridgeFace 1)) p)
    (hA : deRhamDiff K _ p A = 0) (hB : deRhamDiff K _ p B = 0)
    (hU : deRhamDiff K _ p U = 0) (hW : deRhamDiff K _ p W = 0) :
    ∀ j, deRhamDiff K _ p (fourFaceForms s V p k A B U W j) = 0 := by
  have hnu : deRhamDiff K _ p (-U) = 0 := by rw [map_neg, hU, neg_zero]
  have hsb : deRhamDiff K _ p
      ((Equiv.Perm.sign (bridgeReplacementPermutation k) : ℤ) • B) = 0 := by
    rw [map_zsmul, hB, smul_zero]
  let δ : ∀ j : Fin 7, deRhamSec s (opensInter V (bridgeFace j)) p →
      deRhamSec s (opensInter V (bridgeFace j)) (p + 1) :=
    fun _ ω ↦ deRhamDiff K _ p ω
  unfold fourFaceForms
  refine face_update_closed δ _ ?_ 1 W hW
  refine face_update_closed δ _ ?_ 0 (-U) hnu
  refine face_update_closed δ _ ?_ (bridgeSwapFace k) _ hsb
  refine face_update_closed δ _ ?_ 6 A hA
  exact fun _ ↦ map_zero _

/-- The affine seven-open family on which the bridge cochain lives. -/
abbrev sevenCover (hAffine : ∀ j, IsAffineOpen (V j)) (hCover : ⨆ j, V j = ⊤) :
    FinAffineCover X := ⟨7, V, hAffine, hCover⟩

/-- One total cochain, concentrated in bidegree `(p,5)`. -/
def bridgeCocycle (hAffine : ∀ j, IsAffineOpen (V j)) (hCover : ⨆ j, V j = ⊤)
    (η : ∀ j : Fin 7, deRhamSec s (opensInter V (bridgeFace j)) p) :
    (cechAltComplex s (sevenCover V hAffine hCover)).obj (Int.ofNat (p + 5)) :=
  (cechAltBicomplex s (sevenCover V hAffine hCover)).totSingle rfl (bridgeFaces s V p η)

/-- The face identity and de Rham closedness make the single bridge cochain closed. -/
theorem bridgeCocycle_closed
    (hAffine : ∀ j, IsAffineOpen (V j)) (hCover : ⨆ j, V j = ⊤)
    (η : ∀ j : Fin 7, deRhamSec s (opensInter V (bridgeFace j)) p)
    (hdR : ∀ j, deRhamDiff K _ p (η j) = 0)
    (hCech : ∑ j, (-1 : ℤ) ^ j.val • bridgeFaceRes s V p j (η j) = 0) :
    (cechAltComplex s (sevenCover V hAffine hCover)).d (Int.ofNat (p + 5))
      (bridgeCocycle s V p hAffine hCover η) = 0 := by
  apply (cechAltBicomplex s (sevenCover V hAffine hCover)).totSingle_closed rfl
  · exact Subtype.ext (funext (bridgeFaces_deRham_closed s V p η hdR))
  · exact Subtype.ext (bridgeFaces_cech_closed s V p η hCech)

/-- The total bridge cochain retains its prescribed ordered face values. -/
theorem bridgeCocycle_eval
    (hAffine : ∀ j, IsAffineOpen (V j)) (hCover : ⨆ j, V j = ⊤)
    (η : ∀ j : Fin 7, deRhamSec s (opensInter V (bridgeFace j)) p) (j : Fin 7) :
    altComponent s (sevenCover V hAffine hCover) p 5 (bridgeFace j)
      (bridgeCocycle s V p hAffine hCover η) = η j := by
  change (((cechAltBicomplex s (sevenCover V hAffine hCover)).totSingle rfl
    (bridgeFaces s V p η)) p 5 ⟨rfl⟩).val (bridgeFace j) = η j
  exact (congrArg (fun c : cechAltSubmodule s V p 5 ↦ c.val (bridgeFace j))
    ((cechAltBicomplex s (sevenCover V hAffine hCover)).totSingle_self rfl
      (bridgeFaces s V p η))).trans (bridgeFaces_eval s V p η j)

/-- The four-face specialization is one closed total cocycle, using precisely
`A - B - U - V = 0` on the full overlap. -/
theorem fourFaceBridge_closed
    (hAffine : ∀ j, IsAffineOpen (V j)) (hCover : ⨆ j, V j = ⊤) (k : Fin 4)
    (A : deRhamSec s (opensInter V (bridgeFace 6)) p)
    (B : deRhamSec s (opensInter V (bridgeFace (bridgeSwapFace k))) p)
    (U : deRhamSec s (opensInter V (bridgeFace 0)) p)
    (W : deRhamSec s (opensInter V (bridgeFace 1)) p)
    (hA : deRhamDiff K _ p A = 0) (hB : deRhamDiff K _ p B = 0)
    (hU : deRhamDiff K _ p U = 0) (hW : deRhamDiff K _ p W = 0)
    (hCancel : bridgeFaceRes s V p 6 A - bridgeFaceRes s V p (bridgeSwapFace k) B -
      bridgeFaceRes s V p 0 U - bridgeFaceRes s V p 1 W = 0) :
    (cechAltComplex s (sevenCover V hAffine hCover)).d (Int.ofNat (p + 5))
      (bridgeCocycle s V p hAffine hCover (fourFaceForms s V p k A B U W)) = 0 :=
  bridgeCocycle_closed s V p hAffine hCover _
    (fourFaceForms_deRham_closed s V p k A B U W hA hB hU hW)
    ((fourFaceForms_cech_identity s V p k A B U W).trans hCancel)

/-- Reindexing by a face inclusion gives precisely the normalized six-open cochain. -/
theorem bridgeFaces_reindex
    (η : ∀ j : Fin 7, deRhamSec s (opensInter V (bridgeFace j)) p) (j : Fin 7) :
    (fun α : Fin 6 → Fin 6 ↦ (bridgeFaces s V p η).val (bridgeFace j ∘ α)) =
      (alternatingTop s p (V ∘ bridgeFace j) id (η j)).val := by
  apply IsAltCech.ext_top s (V ∘ bridgeFace j)
  · refine ⟨?_, ?_⟩
    · intro α hα
      exact (bridgeFaces s V p η).property.1 (bridgeFace j ∘ α)
        (fun h ↦ hα (fun a b hab ↦ h (congrArg (bridgeFace j) hab)))
    · intro α σ
      exact (bridgeFaces s V p η).property.2 (bridgeFace j ∘ α) σ
  · exact (alternatingTop s p (V ∘ bridgeFace j) id (η j)).property
  · exact (bridgeFaces_eval s V p η j).trans
      (alternatingTop_eval s p (V ∘ bridgeFace j) id (η j) Function.injective_id).symm

/-- A face subfamily is a six-open affine cover whenever it covers the scheme. -/
abbrev sixFaceCover (hAffine : ∀ j, IsAffineOpen (V j)) (j : Fin 7)
    (hCover : ⨆ i, V (bridgeFace j i) = ⊤) : FinAffineCover X :=
  ⟨6, V ∘ bridgeFace j, fun i ↦ hAffine (bridgeFace j i), hCover⟩

/-- Restriction of the single bridge cochain to a face cover, at chain level. -/
theorem bridgeCocycle_restrict
    (hAffine : ∀ j, IsAffineOpen (V j)) (hCover : ⨆ j, V j = ⊤)
    (η : ∀ j : Fin 7, deRhamSec s (opensInter V (bridgeFace j)) p)
    (j : Fin 7) (hFace : ⨆ i, V (bridgeFace j i) = ⊤) :
    (refinementMap s (sevenCover V hAffine hCover) (sixFaceCover V hAffine j hFace)
      (bridgeFace j) (fun _ ↦ le_rfl)).f (Int.ofNat (p + 5))
      ((cechAltIncl s (sevenCover V hAffine hCover)).f (Int.ofNat (p + 5))
        (bridgeCocycle s V p hAffine hCover η)) =
    (cechAltIncl s (sixFaceCover V hAffine j hFace)).f (Int.ofNat (p + 5))
      (topCochain s p (sixFaceCover V hAffine j hFace) id (η j)) := by
  funext r q h α
  erw [refinementMap_apply]
  change deRhamSecRes s (le_refl (opensInter V (bridgeFace j ∘ α))) r
      ((((cechAltBicomplex s (sevenCover V hAffine hCover)).totSingle rfl
        (bridgeFaces s V p η)) r q h).val (bridgeFace j ∘ α)) =
    (((cechAltBicomplex s (sixFaceCover V hAffine j hFace)).totSingle rfl
      (alternatingTop s p (V ∘ bridgeFace j) id (η j))) r q h).val α
  by_cases hr : r = p
  · subst r
    have hq : q = 5 := by have := h.down; omega
    subst q
    erw [KBicomplex.totSingle_self, KBicomplex.totSingle_self]
    change deRhamSecRes s (le_refl _) p
      ((bridgeFaces s V p η).val (bridgeFace j ∘ α)) = _
    rw [deRhamSecRes_id, LinearMap.id_apply]
    exact congrFun (bridgeFaces_reindex s V p η j) α
  · erw [KBicomplex.totSingle_ne_p _ _ _ _ hr,
      KBicomplex.totSingle_ne_p _ _ _ _ hr]
    exact map_zero _

attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] KChainMap.mapH KComplex.fibMap KComplex.fibProj
attribute [local irreducible] H_dR_support_equiv H_dR_equiv pullbackChainMap

omit [CharZero K] in
/-- Cover refinement does not change the canonical de Rham class. -/
theorem canonicalClass_refinement [X.IsSeparated] (hX : Nonempty (FinAffineCover X))
    (U W : FinAffineCover X) (ρ : Fin W.m → Fin U.m)
    (hρ : ∀ i, W.open_ i ≤ U.open_ (ρ i)) (n : ℤ)
    (z : (cechDeRhamComplex s U).H n) :
    H_dR_equiv s hX W n ((refinementMap s U W ρ hρ).mapH n z) =
      H_dR_equiv s hX U n z := by
  rw [refinementMap_mapH_eq_coverIso]
  exact congrArg (fun e : (cechDeRhamComplex s U).H n ≃ₗ[K] H_dR s hX n ↦ e z)
    (H_dR_equiv_comp_coverIso s hX U W n)

/-- The class of the single closed bridge cochain in canonical de Rham cohomology. -/
def bridgeClass [X.IsSeparated] (hX : Nonempty (FinAffineCover X))
    (hAffine : ∀ j, IsAffineOpen (V j)) (hCover : ⨆ j, V j = ⊤)
    (η : ∀ j : Fin 7, deRhamSec s (opensInter V (bridgeFace j)) p)
    (hdR : ∀ j, deRhamDiff K _ p (η j) = 0)
    (hCech : ∑ j, (-1 : ℤ) ^ j.val • bridgeFaceRes s V p j (η j) = 0) :
    H_dR s hX (Int.ofNat (p + 5)) :=
  H_dR_equiv s hX (sevenCover V hAffine hCover) (Int.ofNat (p + 5))
    ((cechAltIncl s (sevenCover V hAffine hCover)).mapH (Int.ofNat (p + 5))
      ((cechAltComplex s (sevenCover V hAffine hCover)).mkH (Int.ofNat (p + 5))
        (bridgeCocycle s V p hAffine hCover η)
        (bridgeCocycle_closed s V p hAffine hCover η hdR hCech)))

/-- The normalized top class represented by one six-open face subcover. -/
def sixFaceClass [X.IsSeparated] (hX : Nonempty (FinAffineCover X))
    (hAffine : ∀ j, IsAffineOpen (V j)) (j : Fin 7)
    (hFace : ⨆ i, V (bridgeFace j i) = ⊤)
    (η : deRhamSec s (opensInter V (bridgeFace j)) p)
    (hη : deRhamDiff K _ p η = 0) : H_dR s hX (Int.ofNat (p + 5)) :=
  H_dR_equiv s hX (sixFaceCover V hAffine j hFace) (Int.ofNat (p + 5))
    ((cechAltIncl s (sixFaceCover V hAffine j hFace)).mapH (Int.ofNat (p + 5))
      ((cechAltComplex s (sixFaceCover V hAffine j hFace)).mkH (Int.ofNat (p + 5))
        (topCochain s p (sixFaceCover V hAffine j hFace) id η)
        (topCochain_closed s p (sixFaceCover V hAffine j hFace) id η hη (Nat.le_refl 6))))

/-- Restriction to a face subcover identifies its top class with the bridge class. -/
theorem bridgeClass_eq_sixFaceClass [X.IsSeparated] (hX : Nonempty (FinAffineCover X))
    (hAffine : ∀ j, IsAffineOpen (V j)) (hCover : ⨆ j, V j = ⊤)
    (η : ∀ j : Fin 7, deRhamSec s (opensInter V (bridgeFace j)) p)
    (hdR : ∀ j, deRhamDiff K _ p (η j) = 0)
    (hCech : ∑ j, (-1 : ℤ) ^ j.val • bridgeFaceRes s V p j (η j) = 0)
    (j : Fin 7) (hFace : ⨆ i, V (bridgeFace j i) = ⊤) :
    bridgeClass s V p hX hAffine hCover η hdR hCech =
      sixFaceClass s V p hX hAffine j hFace (η j) (hdR j) := by
  have hn := canonicalClass_refinement s hX (sevenCover V hAffine hCover)
    (sixFaceCover V hAffine j hFace) (bridgeFace j) (fun _ ↦ le_rfl) (Int.ofNat (p + 5))
    ((cechAltIncl s (sevenCover V hAffine hCover)).mapH (Int.ofNat (p + 5))
      ((cechAltComplex s (sevenCover V hAffine hCover)).mkH (Int.ofNat (p + 5))
        (bridgeCocycle s V p hAffine hCover η)
        (bridgeCocycle_closed s V p hAffine hCover η hdR hCech)))
  simp only [KChainMap.mapH_mkH, bridgeCocycle_restrict] at hn
  simpa only [bridgeClass, sixFaceClass, KChainMap.mapH_mkH] using hn.symm

/-- Two six-open face subcovers of one closed bridge represent the same
canonical de Rham class. -/
theorem sixFaceClasses_eq_of_bridge [X.IsSeparated] (hX : Nonempty (FinAffineCover X))
    (hAffine : ∀ j, IsAffineOpen (V j)) (hCover : ⨆ j, V j = ⊤)
    (η : ∀ j : Fin 7, deRhamSec s (opensInter V (bridgeFace j)) p)
    (hdR : ∀ j, deRhamDiff K _ p (η j) = 0)
    (hCech : ∑ j, (-1 : ℤ) ^ j.val • bridgeFaceRes s V p j (η j) = 0)
    (i j : Fin 7) (hi : ⨆ a, V (bridgeFace i a) = ⊤)
    (hj : ⨆ a, V (bridgeFace j a) = ⊤) :
    sixFaceClass s V p hX hAffine i hi (η i) (hdR i) =
      sixFaceClass s V p hX hAffine j hj (η j) (hdR j) :=
  (bridgeClass_eq_sixFaceClass s V p hX hAffine hCover η hdR hCech i hi).symm.trans
    (bridgeClass_eq_sixFaceClass s V p hX hAffine hCover η hdR hCech j hj)

end BridgeFaces

end QcrGysinBTMonicProjectiveTraceClose

import Proposal.TopTraceInjective
import Proposal.SharedNativeTraceLinear

/-!
# The kernel of the ordered trace on the monic threefold

The Laurent description gives primitives on the four unordered triple
intersections. Transport them to ordinary forms on the corresponding
ordered faces. This uses the affine comparison on the triple intersections
and its compatibility with restriction to all four opens.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2MonicTopTrace

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2GeometricSheafLocalIso (res res_comp res_self)
open CycleQ2HodgeTwistCoordinates (NativeTopFaces nativeTopBoundary)
open CycleQ2NativeCarrierTransport (sectionMap sectionMap_bijective sectionMap_restrict)
open CycleQ2IntrinsicDeRhamSheaves (sheafForms)
open CycleQ2MarkedTopClass (top_le_ordered)
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase coordinateOpen vertexCoefficient)
open CycleQ2HodgeNormalFirstChart (polynomial)
open CycleQ2HodgeEulerContractionCharts (gradientEntry)
open CycleQ2HodgeMonicCanonicalTrace (sectionTrace sectionTrace_eq_zero_iff)
open CycleQ2SharedNativeTraceLinear (V I orderedSectionTrace orderedSectionTrace_native)

variable {k : Type} [Field k] [CharZero k]

section Faces

variable {Y : Scheme.{0}} [Y.IsSeparated] (s : Y ⟶ Spec (CommRingCat.of k))
  [SmoothOfRelativeDimension 3 s] (W : FinAffineCover Y) (β : Fin 4 → Fin W.m)

omit [Y.IsSeparated] in
private theorem ordered_le_face (i : Fin 4) :
    W.inter (β ∘ i.succAbove) ≤ (Finset.univ.erase i).inf (W.open_ ∘ β) := by
  refine Finset.le_inf fun j hj => ?_
  obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hj).1
  exact opensInter_le W.open_ (β ∘ i.succAbove) a

local notation "SheafF" => sheafForms s 3 3
local notation "A" => W.open_ ∘ β

omit [Y.IsSeparated] in
private theorem boundary_sum (c : NativeTopFaces (F := SheafF) (U := A)) :
    (∑ j : Fin 4, (-1 : ℤ) ^ j.val • res SheafF (show Finset.univ.inf (A) ≤
      (Finset.univ.erase j).inf (A) from
        Finset.le_inf fun a _ => Finset.inf_le (Finset.mem_univ a)) (c j)) =
      nativeTopBoundary c := by
  rw [Fin.sum_univ_four]
  simp [nativeTopBoundary, sub_eq_add_neg]

private theorem lift_boundary (ν : deRhamSec s (W.inter β) 3)
    (c : NativeTopFaces (F := SheafF) (U := A))
    (hc : nativeTopBoundary c =
      res (SheafF) (top_le_ordered W.open_ β) (sectionMap s 3 3 (W.inter β) ν)) :
    ∃ t : ∀ j : Fin 4, deRhamSec s (W.inter (β ∘ j.succAbove)) 3,
      (∑ j : Fin 4, (-1 : ℤ) ^ j.val •
        deRhamSecRes s (opensInter_le_face W.open_ β j) 3 (t j)) = ν := by
  choose t ht using fun j : Fin 4 =>
    (sectionMap_bijective s 3 3 (W.inter_isAffine (β ∘ j.succAbove))).surjective
      (res (SheafF) (ordered_le_face W β j) (c j))
  refine ⟨t, (sectionMap_bijective s 3 3 (W.inter_isAffine β)).injective ?_⟩
  have h : W.inter β ≤ Finset.univ.inf (A) :=
    Finset.le_inf fun j _ => opensInter_le W.open_ β j
  have he := congrArg (res (SheafF) h) hc
  rw [res_comp, res_self, ← boundary_sum] at he
  rw [map_sum] at he ⊢
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) he
  rw [map_zsmul, map_zsmul, ← sectionMap_restrict, ht]
  exact congrArg (fun z => (-1 : ℤ) ^ j.val • z)
    ((res_comp (SheafF) (ordered_le_face W β j) (opensInter_le_face W.open_ β j) (c j)).trans
      (res_comp (SheafF) _ h (c j)).symm)

end Faces

variable (φ : CoeffRing →+* k) (hm : φ vertexCoefficient = 1)
  (hg : ∀ i : Fin 4, Ideal.span (Set.range (gradientEntry (polynomial φ i))) = ⊤)
  [SmoothOfRelativeDimension 3 (toBase φ)]

attribute [local instance] CycleQ2SharedNativeTraceLinear.separated

/-- The kernel of the ordered trace consists of sums of the four signed face restrictions. -/
theorem ordered_faces (ν : deRhamSec (toBase φ) ((V φ hm).inter (I φ hm)) 3)
    (hν : orderedSectionTrace φ hg hm ν = 0) :
    ∃ t : ∀ j : Fin 4, deRhamSec (toBase φ) ((V φ hm).inter ((I φ hm) ∘ j.succAbove)) 3,
      (∑ j : Fin 4, (-1 : ℤ) ^ j.val •
        deRhamSecRes (toBase φ) (opensInter_le_face (V φ hm).open_ (I φ hm) j) 3 (t j)) = ν := by
  rw [orderedSectionTrace_native] at hν
  change sectionTrace φ hm hg
    (res (sheafForms (toBase φ) 3 3) (top_le_ordered (V φ hm).open_ (I φ hm))
      (sectionMap (toBase φ) 3 3 _ ν)) = 0 at hν
  obtain ⟨c, hc⟩ := (sectionTrace_eq_zero_iff φ hm hg _).mp hν
  exact lift_boundary (toBase φ) (V φ hm) (I φ hm) ν c hc

open CycleQ2SharedNativeTraceLinear
  (deRhamTrace orderedSectionTrace_differential orderedSectionTrace_face)

/-- The canonical spatial trace detects every degree-six class. -/
theorem injective (cov : Nonempty (FinAffineCover (threefold φ))) :
    Function.Injective (deRhamTrace φ hg hm cov) := by
  let τ : CornerFunctional (toBase φ) (V φ hm) 2 2 k :=
    ⟨I φ hm, orderedSectionTrace φ hg hm, orderedSectionTrace_differential φ hg hm,
      orderedSectionTrace_face φ hg hm⟩
  exact CycleQ2TopTraceInjective.injective (V φ hm) τ Function.bijective_id
    (ordered_faces φ hm hg) cov

omit [CharZero k] in
private theorem injective_iso {X Y : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of k)} {sY : Y ⟶ Spec (CommRingCat.of k)}
    (e : X ≅ Y) (he : e.hom ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (t : H_dR sX hX 6 →ₗ[k] k) (ht : Function.Injective t) :
    Function.Injective (t.comp (H_dR_pullback he hX hY 6)) := by
  have hi : e.inv ≫ sX = sY := by rw [← he, e.inv_hom_id_assoc]
  refine ht.comp (Function.LeftInverse.injective
    (g := H_dR_pullback hi hY hX 6) fun x => ?_)
  rw [← LinearMap.comp_apply, ← H_dR_pullback_comp]
  have aux {f : Y ⟶ Y} (h : f = 𝟙 Y) (hf : f ≫ sY = sY) :
      H_dR_pullback hf hY hY 6 x = x := by
    subst f
    rw [H_dR_pullback_id]
    rfl
  exact aux e.inv_hom_id _

open CycleQ2MonicGenericAmbientChart (genericCoeff_vertex)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2GenericHodgeCanonicalTrace (normalGradient_span)
open CycleQ2GenericSharedCanonicalTrace (hasCoordinateCover modelTrace originalTrace)
open CycleQ2GenericHodgeModel (genericHodgeIso genericHodgeIso_over)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient)

local instance : SmoothOfRelativeDimension 3 (toBase coeff) :=
  CycleQ2MonicGenericSmooth.explicit_projective_smooth

local instance : genericAmbient.IsSeparated := CycleQ2NativeWeightedCover.ambient_separated

theorem modelTrace_injective : Function.Injective modelTrace :=
  injective coeff genericCoeff_vertex normalGradient_span hasCoordinateCover

theorem originalTrace_injective (cov : Nonempty (FinAffineCover genericAmbient)) :
    Function.Injective (originalTrace cov) :=
  injective_iso genericHodgeIso genericHodgeIso_over hasCoordinateCover cov modelTrace
    modelTrace_injective

end CycleQ2MonicTopTrace

#print axioms CycleQ2MonicTopTrace.originalTrace_injective

import Proposal.GeometricHodgeTwistCech
import Proposal.GenericAdditiveCechSections

/-! Original Laurent coordinates, actual section primitives, and native top trace; no derived comparison. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2HodgeTwistCoordinates

open CategoryTheory TopologicalSpace
open CycleQ2HodgeTwistCech CycleQ2InjectiveCech CycleQ2GeometricSheafLocalIso
open CycleQ2FiniteInjectiveCech
open CycleQ2FiniteCechDescent (Zero)

variable {X : TopCat.{0}} {A : Type} [AddCommGroup A] {t : ℤ}
variable {F : AbSheaf X} {U : Vertex → Opens X}

/-- Expansion on a common intersection of the four opens. -/
structure Chart (F : AbSheaf X) (U : Vertex → Opens X) (A : Type) [AddCommGroup A] where
  common : Opens X
  le : ∀ i, common ≤ U i
  coordinates : Sections F common →+ NormalForm A

variable (C : Chart F U A)

def read {W : Opens X} (h : C.common ≤ W) : Sections F W →+ NormalForm A :=
  C.coordinates.comp (res F h)

theorem read_res {V W : Opens X} (hV : C.common ≤ V) (h : V ≤ W) (p : Sections F W) :
    read C hV (res F h p) = read C (hV.trans h) p := by
  simp only [read, AddMonoidHom.comp_apply, res_comp]

private theorem common_le (S : Finset Vertex) : C.common ≤ S.inf U :=
  Finset.le_inf fun i _ => C.le i

/-- Each nonempty standard intersection embeds, with image exactly its twisted Laurent sections. -/
structure HasLaurentSections (t : ℤ) : Prop where
  injective (S : Finset Vertex) (hS : S.Nonempty) : Function.Injective (read C (common_le C S))
  range_eq (S : Finset Vertex) (hS : S.Nonempty) : (read C (common_le C S)).range = sections A t S

variable {C} (M : HasLaurentSections C t)
include M

private theorem range_eq {S : Finset Vertex} (hs : S.Nonempty) {W : Opens X} (h : W = S.inf U)
    (hw : C.common ≤ W) : (read C hw).range = sections A t S := by
  subst W
  exact M.range_eq S hs

private theorem injective {S : Finset Vertex} (hs : S.Nonempty) {W : Opens X} (h : W = S.inf U)
    (hw : C.common ≤ W) : Function.Injective (read C hw) := by
  subst W
  exact M.injective S hs

private theorem in_sections {S : Finset Vertex} (hs : S.Nonempty) {W : Opens X} (h : W = S.inf U)
    (hw : C.common ≤ W) (p : Sections F W) : read C hw p ∈ sections A t S := by
  rw [← range_eq M hs h hw]
  exact ⟨p,rfl⟩

private theorem lift {S : Finset Vertex} (hs : S.Nonempty) {W : Opens X} (h : W = S.inf U)
    (hw : C.common ≤ W) (v : sections A t S) : ∃ p : Sections F W, read C hw p = v.val := by
  exact Eq.mpr (congrArg (fun G : AddSubgroup (NormalForm A) => v.val ∈ G) (range_eq M hs h hw)) v.property

private def coordOne (c : One F U) : C1 A t := fun i j =>
  ⟨read C (le_inf (C.le i) (C.le j)) (c i j),
    in_sections M (by simp) (by simp) _ _⟩

private def coordTwo (c : Two F U) : C2 A t := fun i j k =>
  ⟨read C (le_inf (le_inf (C.le i) (C.le j)) (C.le k)) (c i j k),
    in_sections M (by simp) (by simp [inf_assoc]) _ _⟩

private theorem coordOne_closed (c : One F U) (hc : IsOneCocycle F U c) : d1 (coordOne M c) = 0 := by
  funext i j k
  apply Subtype.ext
  have h := congrArg C.coordinates (hc i j k C.common (C.le i) (C.le j) (C.le k))
  rw [map_add] at h
  change (coordOne M c j k).val - (coordOne M c i k).val + (coordOne M c i j).val = 0
  change (coordOne M c i k).val = (coordOne M c i j).val + (coordOne M c j k).val at h
  rw [h]
  abel

private theorem coordTwo_closed (c : Two F U) (hc : IsTwoCocycle F U c) : d2 (coordTwo M c) = 0 := by
  funext i j k l
  apply Subtype.ext
  have h := congrArg C.coordinates (hc i j k l C.common (C.le i) (C.le j) (C.le k) (C.le l))
  simp only [map_sub, map_add, map_zero] at h
  exact h

theorem one_primitive (c : One F U) (hc : IsOneCocycle F U c) : ∃ p : Zero F U,
    ∀ i j W hi hj, res F hj (p j) - res F hi (p i) = edgeValue F U c i j W hi hj := by
  let v := h1 (coordOne M c)
  choose p hp using fun i => lift M (by simp) (show U i = ({i} : Finset Vertex).inf U by simp) (C.le i) (v i)
  refine ⟨p, ?_⟩
  intro i j W hi hj
  have e : res F (inf_le_right : U i ⊓ U j ≤ U j) (p j) - res F inf_le_left (p i) = c i j := by
    apply injective M (S := {i,j}) (by simp) (by simp) (le_inf (C.le i) (C.le j))
    rw [map_sub, read_res, read_res, hp, hp]
    exact congrArg (fun z : C1 A t => (z i j).val) (exact_one _ (coordOne_closed M c hc))
  simpa only [map_sub, res_comp, edgeValue] using congrArg (res F (le_inf hi hj)) e

theorem two_primitive (c : Two F U) (hc : IsTwoCocycle F U c) : ∃ b : One F U,
    ∀ i j k W hi hj hk, boundaryValue F U b i j k W hi hj hk = faceValue F U c i j k W hi hj hk := by
  let v := h2 (coordTwo M c)
  choose b hb using fun i j => lift M (by simp) (show U i ⊓ U j = ({i,j} : Finset Vertex).inf U by simp)
    (le_inf (C.le i) (C.le j)) (v i j)
  refine ⟨b, ?_⟩
  intro i j k W hi hj hk
  let V := (U i ⊓ U j) ⊓ U k
  have vi : V ≤ U i := inf_le_left.trans inf_le_left
  have vj : V ≤ U j := inf_le_left.trans inf_le_right
  have vk : V ≤ U k := inf_le_right
  have e : boundaryValue F U b i j k V vi vj vk = c i j k := by
    apply injective M (S := {i,j,k}) (by simp) (by simp [V,inf_assoc]) (le_inf (le_inf (C.le i) (C.le j)) (C.le k))
    let hv : C.common ≤ V := le_inf (le_inf (C.le i) (C.le j)) (C.le k)
    have hread (m n : Vertex) (hm : V ≤ U m) (hn : V ≤ U n) :
        read C hv (edgeValue F U b m n V hm hn) = (v m n).val :=
      (read_res C hv (le_inf hm hn) (b m n)).trans (hb m n)
    rw [boundaryValue, map_add, map_sub, hread, hread, hread]
    exact congrArg (fun z : C2 A t => (z i j k).val) (exact_two _ (coordTwo_closed M c hc))
  let hWV : W ≤ V := le_inf (le_inf hi hj) hk
  have hres (m n : Vertex) (hm : V ≤ U m) (hn : V ≤ U n) :
      res F hWV (edgeValue F U b m n V hm hn) = edgeValue F U b m n W (hWV.trans hm) (hWV.trans hn) :=
    res_comp F (le_inf hm hn) hWV _
  have he := congrArg (res F hWV) e
  rw [boundaryValue, map_add, map_sub, hres, hres, hres] at he
  exact he

/-! ## The top trace on actual sheaf sections

All quotients below are formed from sections of `F` on its actual standard
intersections. The Laurent model is used only to compute the restriction
map and its kernel.
-/

/-- Native sections of a nonempty intersection, in the common Laurent coordinates. -/
def faceCoordinates (S : Finset Vertex) (hS : S.Nonempty) :
    Sections F (S.inf U) ≃+ sections A t S := by
  let f : Sections F (S.inf U) →+ sections A t S :=
    (read C (common_le C S)).codRestrict _ (fun s =>
      (M.range_eq S hS) ▸ (show read C (common_le C S) s ∈
        (read C (common_le C S)).range from ⟨s, rfl⟩))
  refine AddEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    exact M.injective S hS (congrArg Subtype.val h)
  · intro p
    obtain ⟨s, hs⟩ := lift M hS rfl (common_le C S) p
    exact ⟨s, Subtype.ext hs⟩

@[simp] theorem faceCoordinates_val (S : Finset Vertex) (hS : S.Nonempty)
    (s : Sections F (S.inf U)) :
    (faceCoordinates M S hS s).val = read C (common_le C S) s := rfl

omit M in
private theorem topFace_nonempty (i : Vertex) : (Finset.univ.erase i).Nonempty := by
  obtain ⟨j, hj⟩ := exists_ne i
  exact ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩

omit M in
private theorem top_le_face (i : Vertex) :
    Finset.univ.inf U ≤ (Finset.univ.erase i).inf U :=
  Finset.le_inf (fun j _ => Finset.inf_le (Finset.mem_univ j))

abbrev NativeTopFaces := (i : Vertex) → Sections F ((Finset.univ.erase i).inf U)

/-- The actual increasing four-open Čech restriction in degree two. -/
def nativeTopBoundary : NativeTopFaces (F := F) (U := U) →+
    Sections F (Finset.univ.inf U) where
  toFun c := res F (top_le_face 0) (c 0) - res F (top_le_face 1) (c 1) +
    res F (top_le_face 2) (c 2) - res F (top_le_face 3) (c 3)
  map_zero' := by simp
  map_add' c d := by
    simp only [Pi.add_apply, map_add]
    abel

def nativeFaceCoordinates (c : NativeTopFaces (F := F) (U := U)) : TopFaces A t :=
  fun i => faceCoordinates M (Finset.univ.erase i) (topFace_nonempty i) (c i)

def nativeTopCoordinates : Sections F (Finset.univ.inf U) ≃+ Top A t :=
  faceCoordinates M Finset.univ (by simp)

theorem nativeTopCoordinates_boundary (c : NativeTopFaces (F := F) (U := U)) :
    nativeTopCoordinates M (nativeTopBoundary c) = topBoundary (nativeFaceCoordinates M c) := by
  apply Subtype.ext
  change read C (common_le C Finset.univ)
      (res F (top_le_face 0) (c 0) - res F (top_le_face 1) (c 1) +
        res F (top_le_face 2) (c 2) - res F (top_le_face 3) (c 3)) = _
  rw [map_sub, map_add, map_sub, read_res, read_res, read_res, read_res]
  rfl

theorem nativeFaceCoordinates_surjective :
    Function.Surjective (nativeFaceCoordinates M) := by
  intro c
  refine ⟨fun i => (faceCoordinates M (Finset.univ.erase i)
    (topFace_nonempty i)).symm (c i), ?_⟩
  funext i
  exact (faceCoordinates M (Finset.univ.erase i) (topFace_nonempty i)).apply_symm_apply (c i)

/-- The top section extends from alternating triple sections exactly when its
Laurent normal form has no strictly negative part. -/
theorem native_top_mem_boundary_iff (s : Sections F (Finset.univ.inf U)) :
    s ∈ (nativeTopBoundary (F := F) (U := U)).range ↔
      negativePart (nativeTopCoordinates M s) = 0 := by
  rw [← top_mem_boundary_iff]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨nativeFaceCoordinates M c, (nativeTopCoordinates_boundary M c).symm⟩
  · rintro ⟨c, hc⟩
    obtain ⟨b, rfl⟩ := nativeFaceCoordinates_surjective M c
    refine ⟨b, (nativeTopCoordinates M).injective ?_⟩
    exact (nativeTopCoordinates_boundary M b).trans hc

/-- The degree-three section quotient, formed before choosing Laurent coordinates. -/
abbrev NativeTopQuotient := Sections F (Finset.univ.inf U) ⧸
  (nativeTopBoundary (F := F) (U := U)).range

omit M in
def nativeTopSectionTrace (H : HasLaurentSections C 0) :
    Sections F (Finset.univ.inf U) →+ A :=
  topCoefficient.comp (nativeTopCoordinates H).toAddMonoidHom

omit M in
theorem native_top_mem_boundary_iff_trace_zero (H : HasLaurentSections C 0)
    (s : Sections F (Finset.univ.inf U)) :
    s ∈ (nativeTopBoundary (F := F) (U := U)).range ↔ nativeTopSectionTrace H s = 0 :=
  (native_top_mem_boundary_iff H s).trans (negativePart_eq_zero_iff _)

omit M in
/-- The distinguished Laurent residue on the actual degree-three section quotient. -/
def nativeTopTrace (H : HasLaurentSections C 0) :
    NativeTopQuotient (F := F) (U := U) →+ A :=
  QuotientAddGroup.lift _ (nativeTopSectionTrace H) (fun s hs =>
    (native_top_mem_boundary_iff_trace_zero H s).mp hs)

omit M in
theorem nativeTopTrace_bijective (H : HasLaurentSections C 0) :
    Function.Bijective (nativeTopTrace H) := by
  refine ⟨(QuotientAddGroup.injective_lift_iff _ _ _).2 ?_, ?_⟩
  · ext s
    exact native_top_mem_boundary_iff_trace_zero H s
  · intro a
    let s := (nativeTopCoordinates H).symm (topGenerator a)
    refine ⟨QuotientAddGroup.mk s, ?_⟩
    change topCoefficient (nativeTopCoordinates H s) = a
    rw [show nativeTopCoordinates H s = topGenerator a from
      (nativeTopCoordinates H).apply_symm_apply (topGenerator a), topCoefficient_topGenerator]

omit M in
def nativeTopTraceEquiv (H : HasLaurentSections C 0) :
    NativeTopQuotient (F := F) (U := U) ≃+ A :=
  AddEquiv.ofBijective (nativeTopTrace H) (nativeTopTrace_bijective H)

theorem nativeTopBoundary_surjective_of_positive (ht : 0 < t) :
    Function.Surjective (nativeTopBoundary (F := F) (U := U)) := by
  intro s
  obtain ⟨c, hc⟩ := topBoundary_surjective_of_positive ht (nativeTopCoordinates M s)
  obtain ⟨b, rfl⟩ := nativeFaceCoordinates_surjective M c
  exact ⟨b, (nativeTopCoordinates M).injective ((nativeTopCoordinates_boundary M b).trans hc)⟩

end CycleQ2HodgeTwistCoordinates
end

#print axioms CycleQ2HodgeTwistCoordinates.one_primitive
#print axioms CycleQ2HodgeTwistCoordinates.two_primitive
#print axioms CycleQ2HodgeTwistCoordinates.nativeTopTraceEquiv

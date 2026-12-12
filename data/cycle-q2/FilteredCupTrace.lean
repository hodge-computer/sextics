import Proposal.GeometricDoublePoleCech
import HodgeComputer.Constructions.CechDeRham.TraceGluing
import HodgeComputer.Constructions.CechDeRham.CechRefinement
import Proposal.CurveCupRow

/-!
# Descent of the filtered cup trace to the coordinate cover

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

/-! Comparing the actual double-pole cocycles by a single Čech family of two-forms.
-/
noncomputable section
namespace CycleQ2DoublePoleCech
open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}}
    (s : X ⟶ Spec (CommRingCat.of K)) (V : FinAffineCover X)

theorem gauge_boundary (G : cechObj s V.open_ 2 0) :
    (cechDeRhamBicomplex s V).totD 2 ((cechDeRhamBicomplex s V).totSingle (rfl : 2+0=2) G) =
      cochain s V (cechDeRhamDH s V 2 0 G) (cechDiff s V.open_ 2 0 G) := by
  funext p k h
  have hh : p+k=3 := h.down
  have cases : (p=0 ∧ k=3) ∨ (p=1 ∧ k=2) ∨ (p=2 ∧ k=1) ∨ (p=3 ∧ k=0) := by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [KBicomplex.totD_zero_succ]; change cechDiff s V.open_ 0 2 0 = 0+0; simp
  · rw [KBicomplex.totD_succ_succ]
    change cechDeRhamDH s V 0 2 0 + (-1 : ℤ)^1 • cechDiff s V.open_ 1 1 0 = 0+0
    simp
  · rw [KBicomplex.totD_succ_succ]
    change cechDeRhamDH s V 1 1 0 + (-1 : ℤ)^2 • cechDiff s V.open_ 2 0 G = 0+cechDiff s V.open_ 2 0 G
    simp
  · rw [KBicomplex.totD_succ_zero]; change cechDeRhamDH s V 2 0 G = cechDeRhamDH s V 2 0 G + 0; simp

theorem classes_eq_of_gauge [X.IsSeparated] (cov : Nonempty (FinAffineCover X))
    (r r' : cechObj s V.open_ 3 0) (q q' : cechObj s V.open_ 2 1)
    (G : cechObj s V.open_ 2 0)
    (hr : r - r' = cechDeRhamDH s V 2 0 G) (hq : q - q' = cechDiff s V.open_ 2 0 G)
    (hr₁ hr₂ hr₃ hs₁ hs₂ hs₃) :
    globalClass s V cov r q hr₁ hr₂ hr₃ = globalClass s V cov r' q' hs₁ hs₂ hs₃ := by
  apply congrArg (H_dR_equiv s cov V 3)
  apply ((cechDeRhamComplex s V).mkH_eq_mkH_iff 3 _ _ _ _).mpr
  refine ⟨(cechDeRhamBicomplex s V).totSingle (rfl : 2+0=2) G, ?_⟩
  change (cechDeRhamBicomplex s V).totD 2 _ = _
  rw [gauge_boundary,←hr,←hq]
  funext p k h
  have hh : p+k=3 := h.down
  have cases : (p=0 ∧ k=3) ∨ (p=1 ∧ k=2) ∨ (p=2 ∧ k=1) ∨ (p=3 ∧ k=0) := by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · change (0 : cechObj s V.open_ 0 3)+0 = (0+0) - (0+0); simp
  · change (0 : cechObj s V.open_ 1 2)+0 = (0+0) - (0+0); simp
  · change 0+(q-q') = (0+q) - (0+q'); simp
  · change (r-r')+0 = (r+0) - (r'+0); simp

end CycleQ2DoublePoleCech

end

/-!
## Descent of the filtered cup to the four coordinate charts

On the smooth fourfold the filtered cup has only a Čech three-cocycle of top
forms. Descending this one row from a refinement is sufficient. All choices
of descent have exactly the same trace as a one-form on the base.
-/

section

set_option autoImplicit false
noncomputable section

namespace CycleQ2FilteredCupTrace

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2FilteredCup CycleQ2CurveCupRow CycleQ2MarkedFilteredPullback

variable {k : Type} [Field k] {X Y P : Scheme.{0}}
  {sX : X ⟶ Spec (CommRingCat.of k)} {sY : Y ⟶ Spec (CommRingCat.of k)}
  {sP : P ⟶ Spec (CommRingCat.of k)}

section Column

open CycleQ2DoublePoleCech

variable [Y.IsSeparated] {V G : FinAffineCover Y} (ρ : Refinement V G)

/-- If the difference on every edge descends, the vertex cochain itself descends.
The first cohomology test gives a primitive and degree zero fixes the ambiguity. -/
private theorem descend_vertices (b : cechObj sY V.open_ 3 1)
    (hb : cechDiff sY V.open_ 3 1 b = 0)
    (r : cechObj sY G.open_ 3 0) (hr : ρ.cochainMap 3 1 b = cechDiff sY G.open_ 3 0 r) :
    ∃ a : cechObj sY V.open_ 3 0, cechDiff sY V.open_ 3 0 a = b ∧ ρ.cochainMap 3 0 a = r := by
  let M := cechFormComplex sY V 3
  let N := cechFormComplex sY G 3
  have h₁ : M.mkH 1 b hb = 0 := by
    apply (ρ.formEquiv sY 3 1).injective
    rw [map_zero]
    apply (N.mkH_eq_zero_iff _ _ _).mpr
    exact (N.mem_boundaries_succ_iff 0 _).mpr ⟨r, hr.symm⟩
  obtain ⟨a, ha⟩ := (M.mem_boundaries_succ_iff 0 _).mp ((M.mkH_eq_zero_iff _ _ _).mp h₁)
  change cechObj sY V.open_ 3 0 at a
  change cechDiff sY V.open_ 3 0 a = b at ha
  let d := r - ρ.cochainMap 3 0 a
  have hd : cechDiff sY G.open_ 3 0 d = 0 := by
    rw [show d = _ from rfl, map_sub, ρ.cochainMap_diff, ha, hr, sub_self]
  obtain ⟨y, hy⟩ := (ρ.formEquiv sY 3 0).surjective (N.mkH 0 d hd)
  induction y using Submodule.Quotient.induction_on with | H y => ?_
  obtain ⟨y, hy'⟩ := y
  change cechObj sY V.open_ 3 0 at y
  change cechDiff sY V.open_ 3 0 y = 0 at hy'
  have e : N.mkH 0 (ρ.cochainMap 3 0 y) (by
      change cechDiff sY G.open_ 3 0 _ = 0
      rw [ρ.cochainMap_diff, hy', map_zero]) = N.mkH 0 d hd := hy
  have hmem := (N.mkH_eq_mkH_iff _ _ _ _ _).mp e
  obtain ⟨x, hx⟩ := hmem
  have hx' : x = PUnit.unit := Subsingleton.elim (α := PUnit) _ _
  subst x
  change 0 = ρ.cochainMap 3 0 y - d at hx
  refine ⟨y + a, by rw [map_add, hy', ha]; exact zero_add b, ?_⟩
  rw [map_add, sub_eq_zero.mp hx.symm]
  exact sub_add_cancel _ _

omit [Y.IsSeparated] in
private theorem refine_column (r : cechObj sY V.open_ 3 0) (q : cechObj sY V.open_ 2 1) :
    (refinementMap sY V G ρ.index ρ.le_open).f 3 (cochain sY V r q) =
      cochain sY G (ρ.cochainMap 3 0 r) (ρ.cochainMap 2 1 q) := by
  funext p k h α
  erw [refinementMap_apply sY V G ρ.index ρ.le_open 3 p k h]
  have hh : p+k=3 := h.down
  have cases : (p=0 ∧ k=3) ∨ (p=1 ∧ k=2) ∨ (p=2 ∧ k=1) ∨ (p=3 ∧ k=0) := by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · change deRhamSecRes sY _ 0 (0 + 0) = 0 + 0
    simp
  · change deRhamSecRes sY _ 1 (0 + 0) = 0 + 0
    simp
  · change deRhamSecRes sY _ 2 (0 + q _) = 0 + deRhamSecRes sY _ 2 (q _)
    rw [zero_add, zero_add]
  · change deRhamSecRes sY _ 3 (r _ + 0) = deRhamSecRes sY _ 3 (r _) + 0
    rw [add_zero, add_zero]

/-- Descend a double-pole column without introducing any components of form
degree zero or one. Both changes on the gradient cover use the same gauge. -/
theorem descend_column [SmoothOfRelativeDimension 3 sY] (hY : Nonempty (FinAffineCover Y))
    (R : ResidueSections sY G) :
    ∃ (r : cechObj sY V.open_ 3 0) (q : cechObj sY V.open_ 2 1)
      (e : cechObj sY G.open_ 2 0) (hdr : cechDeRhamDH sY V 3 0 r = 0)
      (hrq : cechDeRhamDH sY V 2 1 q = cechDiff sY V.open_ 3 0 r)
      (hq : cechDiff sY V.open_ 2 1 q = 0),
      ρ.cochainMap 3 0 r - R.vertices = cechDeRhamDH sY G 2 0 e ∧
      ρ.cochainMap 2 1 q - R.edges = cechDiff sY G.open_ 2 0 e ∧
      globalClass sY V hY r q hdr hrq hq = R.cohomologyClass hY := by
  obtain ⟨q, hq, e, he⟩ := ρ.exists_descent sY 2 0 R.edges R.δ_edges
  have hd : cechDiff sY V.open_ 3 1 (cechDeRhamDH sY V 2 1 q) = 0 := by
    exact (LinearMap.congr_fun ((cechDeRhamBicomplex sY V).comm 2 1) q).trans
      ((congrArg (cechDeRhamDH sY V 2 2) hq).trans (map_zero _))
  have he' : ρ.cochainMap 2 1 q = R.edges + cechDiff sY G.open_ 2 0 e := by
    rw [← he]
    abel
  have hde : cechDiff sY G.open_ 3 0 (cechDeRhamDH sY G 2 0 e) =
      cechDeRhamDH sY G 2 1 (cechDiff sY G.open_ 2 0 e) :=
    LinearMap.congr_fun ((cechDeRhamBicomplex sY G).comm 2 0) e
  obtain ⟨r, hr, hres⟩ := descend_vertices ρ _ hd (R.vertices + cechDeRhamDH sY G 2 0 e)
    (by rw [← ρ.cochainMap_deRham, he', map_add, R.d_edges, map_add, hde])
  have hs : ρ.cochainMap 3 0 r - R.vertices = cechDeRhamDH sY G 2 0 e := by
    rw [hres]
    abel
  have hdr : cechDeRhamDH sY V 3 0 r = 0 :=
    (cech_forms_vanish sY V (n := 3) (p := 4) (by decide) 0).elim _ _
  refine ⟨r, q, e, hdr, hr.symm, hq, hs, he, ?_⟩
  have hd' : cechDeRhamDH sY G 3 0 (ρ.cochainMap 3 0 r) = 0 := by
    rw [ρ.cochainMap_deRham, hdr, map_zero]
  have hq' : cechDiff sY G.open_ 2 1 (ρ.cochainMap 2 1 q) = 0 := by
    rw [ρ.cochainMap_diff, hq, map_zero]
  have hr' : cechDeRhamDH sY G 2 1 (ρ.cochainMap 2 1 q) =
      cechDiff sY G.open_ 3 0 (ρ.cochainMap 3 0 r) := by
    rw [ρ.cochainMap_deRham, ρ.cochainMap_diff, hr]
  refine Eq.trans ?_ (classes_eq_of_gauge sY G hY _ _ _ _ e hs he hd' hr' hq'
    R.d_vertices R.d_edges R.δ_edges)
  unfold globalClass
  rw [← H_dR_equiv_comp_coverIso sY hY V G 3, LinearEquiv.trans_apply]
  apply congrArg (H_dR_equiv sY hY G 3)
  have ef := refinementMap_mapH_eq_coverIso sY V G ρ.index ρ.le_open 3
  change (coverIso sY V G 3).toLinearMap _ = _
  erw [← ef, KChainMap.mapH_mkH]
  apply ((cechDeRhamComplex sY G).mkH_eq_mkH_iff _ _ _ _ _).mpr
  erw [refine_column ρ r q, sub_self]
  exact Submodule.zero_mem _

end Column

section Top

variable [P.IsSeparated] [SmoothOfRelativeDimension 4 sP] (U : FinAffineCover P)
local notation "B" => cechDeRhamBicomplex sP U
local notation "T" => cechDeRhamComplex sP U

/-- In top form degree the only differential is the vertical one. -/
theorem top_d (q : ℕ) (w : cechObj sP U.open_ 4 q) :
    (B).totD (4 + q) ((B).totSingle (rfl : 4 + q = 4 + q) w) =
      (B).totSingle (rfl : 4 + (q + 1) = 4 + q + 1) (cechDiff sP U.open_ 4 q w) := by
  funext i j hij
  have h : i + j = 4 + q + 1 := hij.down
  rcases lt_trichotomy i 4 with hi | rfl | hi
  · erw [KBicomplex.totD_totSingle_lt _ _ _ _ hi,
      KBicomplex.totSingle_ne_p _ _ _ _ hi.ne]
  · have hj : j = q + 1 := by omega
    subst j
    erw [KBicomplex.totD_totSingle_self, KBicomplex.totSingle_self]
    change (1 : ℤ) • (cechDiff sP U.open_ 4 q) w = _
    rw [one_zsmul]
  · exact (cech_forms_vanish sP U hi j).elim _ _

theorem closed_top (w : cechObj sP U.open_ 4 3) (hw : cechDiff sP U.open_ 4 3 w = 0) :
    (B).totD 7 ((B).totSingle (rfl : 4 + 3 = 7) w) = 0 := by
  rw [top_d U 3 w, hw]
  funext i j h
  by_cases hi : i = 4
  · subst i
    have hj : j = 4 := by have hh : 4 + j = 8 := h.down; omega
    subst j
    rfl
  · exact (B).totSingle_ne_p _ _ _ hi

/-- A difference on the top coherent row lifts to a total coboundary. -/
theorem top_eq (v w : cechObj sP U.open_ 4 3) (hv hw)
    (b : cechObj sP U.open_ 4 2) (hb : v - w = cechDiff sP U.open_ 4 2 b) :
    (T).mkH 7 ((B).totSingle (rfl : 4 + 3 = 7) v) hv =
    (T).mkH 7 ((B).totSingle (rfl : 4 + 3 = 7) w) hw := by
  apply ((T).mkH_eq_mkH_iff _ _ _ _ _).mpr
  apply ((T).mem_boundaries_succ_iff 6 _).mpr
  refine ⟨(B).totSingle (rfl : 4 + 2 = 6) b, ?_⟩
  change (B).totD 6 _ = _
  rw [top_d U 2 b, ← hb]
  funext i j h
  change (B).totSingle _ (v - w) i j h =
    (B).totSingle _ v i j h - (B).totSingle _ w i j h
  by_cases hi : i = 4
  · subst i
    have hj : j = 3 := by have hh : 4 + j = 7 := h.down; omega
    subst j
    rfl
  · erw [KBicomplex.totSingle_ne_p _ _ _ _ hi, KBicomplex.totSingle_ne_p _ _ _ _ hi,
      KBicomplex.totSingle_ne_p _ _ _ _ hi, sub_zero]

variable {U} {U' : FinAffineCover P} (ρ : Refinement U U')

omit [P.IsSeparated] [SmoothOfRelativeDimension 4 sP] in
private theorem refine_top (w : cechObj sP U.open_ 4 3) :
    (refinementMap sP U U' ρ.index ρ.le_open).f 7
      ((B).totSingle (rfl : 4 + 3 = 7) w) =
      (cechDeRhamBicomplex sP U').totSingle (rfl : 4 + 3 = 7) (ρ.cochainMap 4 3 w) := by
  funext i j h α
  erw [refinementMap_apply sP U U' ρ.index ρ.le_open 7 i j h]
  by_cases hi : i = 4
  · subst i
    have hj : j = 3 := by have hh : 4 + j = 7 := h.down; omega
    subst j
    rfl
  · erw [KBicomplex.totSingle_ne_p _ _ _ _ hi, KBicomplex.totSingle_ne_p _ _ _ _ hi]
    exact map_zero _

/-- A representative on the smaller cover computes the same total class when the
difference on the refinement is just a Čech boundary of top forms. -/
theorem top_class (hP : Nonempty (FinAffineCover P)) (w : cechObj sP U.open_ 4 3)
    (z : cechObj sP U'.open_ 4 3) (hw hz)
    (b : cechObj sP U'.open_ 4 2) (hb : ρ.cochainMap 4 3 w - z = cechDiff sP U'.open_ 4 2 b) :
    H_dR_equiv sP hP U 7 ((T).mkH 7 ((B).totSingle (rfl : 4 + 3 = 7) w) hw) =
      H_dR_equiv sP hP U' 7 ((cechDeRhamComplex sP U').mkH 7
        ((cechDeRhamBicomplex sP U').totSingle (rfl : 4 + 3 = 7) z) hz) := by
  rw [← H_dR_equiv_comp_coverIso sP hP U U' 7, LinearEquiv.trans_apply]
  apply congrArg (H_dR_equiv sP hP U' 7)
  have e := refinementMap_mapH_eq_coverIso sP U U' ρ.index ρ.le_open 7
  let y := (B).totSingle (rfl : 4 + 3 = 7) w
  change (coverIso sP U U' 7).toLinearMap ((T).mkH 7 y hw) = _
  erw [← e, KChainMap.mapH_mkH]
  have aux (u : (cechDeRhamComplex sP U').obj 7)
      (hu : (cechDeRhamComplex sP U').d 7 u = 0)
      (he : u = (cechDeRhamBicomplex sP U').totSingle (rfl : 4 + 3 = 7)
        (ρ.cochainMap 4 3 w)) :
      (cechDeRhamComplex sP U').mkH 7 u hu = (cechDeRhamComplex sP U').mkH 7
        ((cechDeRhamBicomplex sP U').totSingle (rfl : 4 + 3 = 7) z) hz := by
    subst u
    exact top_eq U' _ _ hu hz b hb
  exact aux _ _ (refine_top ρ w)

end Top

section Trace

variable [IsAffine X] [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
  (D : KProdData sX sY sP) (V : FinAffineCover Y) (τ : CornerFunctional sY V 2 2 k)
  (W : FinAffineCover P)
local notation "U" => FinAffineCover.ofAffine X
local notation "A" => D.cover U V
local notation "T" => cechDeRhamComplex sP W
local notation "B" => cechDeRhamBicomplex sP W

omit [X.IsSeparated] in
/-- Any two coherent descents have equal coefficients as differential forms. -/
theorem unique_coefficient (ρ : Refinement (A) W)
    (v w : cechObj sP (A).open_ 4 3)
    (hv : cechDiff sP (A).open_ 4 3 v = 0) (hw : cechDiff sP (A).open_ 4 3 w = 0)
    (b : cechObj sP W.open_ 4 2)
    (hb : ρ.cochainMap 4 3 v - ρ.cochainMap 4 3 w = cechDiff sP W.open_ 4 2 b) :
    D.traceRow U V (0 : Fin 1) τ 1 v = D.traceRow U V (0 : Fin 1) τ 1 w := by
  let M := cechFormComplex sP (A) 4
  let N := cechFormComplex sP W 4
  have e : M.mkH 3 v hv = M.mkH 3 w hw := by
    apply (ρ.formEquiv sP 4 3).injective
    apply (N.mkH_eq_mkH_iff _ _ _ _ _).mpr
    exact (N.mem_boundaries_succ_iff 2 _).mpr ⟨b, hb.symm⟩
  obtain ⟨c, hc⟩ := (M.mem_boundaries_succ_iff 2 _).mp
    ((M.mkH_eq_mkH_iff _ _ _ _ _).mp e)
  change cechDiff sP (A).open_ 4 2 c = v - w at hc
  apply sub_eq_zero.mp
  rw [← map_sub, ← hc]
  exact D.traceRow_boundary U V (0 : Fin 1) τ 1 c

variable [SmoothOfRelativeDimension 4 sP]
  (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
  (hP : Nonempty (FinAffineCover P))

/-- Compute the pushforward from a refined representative of the top row.
The returned witness compares the representatives using only the Čech differential. -/
theorem descend_trace (ρ : Refinement (A) W) (z : cechObj sP W.open_ 4 3)
    (hz : (B).totD 7 ((B).totSingle (rfl : 4 + 3 = 7) z) = 0) :
    ∃ y : cechObj sP (A).open_ 4 3, cechDiff sP (A).open_ 4 3 y = 0 ∧
      (∃ b : cechObj sP W.open_ 4 2, ρ.cochainMap 4 3 y - z = cechDiff sP W.open_ 4 2 b) ∧
      onAffine sX hX (kunnethPushforward D hX hY hP 1 6 (τ.onH_dR hY 5 rfl)
        (H_dR_equiv sP hP W 7 ((T).mkH 7 ((B).totSingle (rfl : 4 + 3 = 7) z) hz))) =
        (exactForms k (Sec sX ⊤) 1).mkQ (D.traceRow U V (0 : Fin 1) τ 1 y) := by
  have hδ : cechDiff sP W.open_ 4 3 z = 0 := by
    rw [top_d W 3 z] at hz
    exact congrFun (congrFun (congrFun hz 4) 4) ⟨rfl⟩
  obtain ⟨y, hy, b, hb⟩ := ρ.exists_descent sP 4 2 z hδ
  refine ⟨y, hy, ⟨b, hb⟩, ?_⟩
  erw [← top_class ρ hP y z (closed_top (A) y hy) hz b hb]
  exact onAffine_pushforward hX D hY hP V τ _ (closed_top (A) y hy)

/-- The cup of a filtered graph with a double-pole column can be evaluated using
only the graph's two-form row and the edges of the column on any common refinement. -/
theorem filtered_trace (ρ : Refinement (A) W) (G : FinAffineCover Y) (σ : Fin W.m → Fin G.m)
    (hσ : ∀ i, W.open_ i ≤ D.π₂ ⁻¹ᵁ G.open_ (σ i))
    (R : CycleQ2DoublePoleCech.ResidueSections sY G) (v : (B).totObj 4)
    (hv : (B).totD 4 v = 0) (hf : FiltrationTwo sP W v) :
    let z := cechCupTerm sP W 2 2 2 1 (v 2 2 ⟨rfl⟩) (pullRow D.h₂ W G σ hσ 2 1 R.edges)
    ∃ y : cechObj sP (A).open_ 4 3, cechDiff sP (A).open_ 4 3 y = 0 ∧
      (∃ b : cechObj sP W.open_ 4 2, ρ.cochainMap 4 3 y - z = cechDiff sP W.open_ 4 2 b) ∧
      onAffine sX hX (kunnethPushforward D hX hY hP 1 6 (τ.onH_dR hY 5 rfl)
        (H_dR_cup sP hP 4 3 (H_dR_equiv sP hP W 4 ((T).mkH 4 v hv))
          (H_dR_pullback D.h₂ hP hY 3 (R.cohomologyClass hY)))) =
        (exactForms k (Sec sX ⊤) 1).mkQ (D.traceRow U V (0 : Fin 1) τ 1 y) := by
  intro z
  obtain ⟨hz, he⟩ := cup_class D.h₂ W G σ hσ hP hY R v hv hf
  rw [he]
  exact descend_trace D V τ W hX hY hP ρ z hz

end Trace

section Proper

open CycleQ2CechRegularOneForms (regularCochain regularCochain_closed)
open CycleQ2CurveNormalGeometry (H_dR_pullback_one_injective)

variable [CharZero k] [IsIntegral X] [X.IsSeparated]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c]
  (hstalk : ∀ x : X, ValuationRing (X.presheaf.stalk x))
  (hdim : ∀ O : X.affineOpens, Ring.KrullDimLE 1 Γ(X, O.1))
  (U : FinAffineCover X)

include hstalk hdim in
/-- The class on any one nonempty chart detects degree one on a normal curve. -/
theorem chart_injective (i : Fin U.m) (hi : Nonempty (U.open_ i)) :
    Function.Injective (chartClass (sX := c) U i 1) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro z hz
  let O := U.open_ i
  let j := O.ι
  have : Nonempty O.toScheme := hi
  have : IsAffine O.toScheme := U.isAffine i
  let A := FinAffineCover.ofAffine O.toScheme
  apply (H_dR_equiv c ⟨U⟩ U 1).injective
  rw [map_zero]
  apply H_dR_pullback_one_injective c j hstalk hdim ⟨A⟩ ⟨U⟩
  rw [map_zero]
  apply onAffine_injective ⟨A⟩ (j ≫ c)
  have ht : ⊤ ≤ j ⁻¹ᵁ O := fun x _ => x.property
  rw [map_zero, H_dR_pullback_eq_pullbackChainMap (f := j) (sY := c) rfl ⟨A⟩ ⟨U⟩
    A U (fun _ => i) (fun _ => ht)]
  simp only [onAffine, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  erw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  induction z using Submodule.Quotient.induction_on with | H w => ?_
  obtain ⟨w, hw⟩ := w
  let β : Fin 1 → Fin U.m := fun _ => i
  let ω := w 1 0 ⟨rfl⟩ β
  have ht' : A.inter (fun _ : Fin 1 => (0 : Fin 1)) ≤ j ⁻¹ᵁ U.inter β :=
    fun x _ => le_inter_const U i 0 x.property
  change (exactForms k (Sec c O) 1).mkQ (deRhamSecRes c (le_inter_const U i 0) 1 ω) = 0 at hz
  obtain ⟨u, hu⟩ := (Submodule.Quotient.mk_eq_zero _).mp hz
  change (exactForms k (Sec (j ≫ c) ⊤) 1).mkQ
    (deRhamSecRes (j ≫ c) (le_inter_const A (0 : Fin 1) 0) 1
      (deRhamMap (secPullback (f := j) (sY := c) rfl ht') 1 ω)) = 0
  erw [deRhamSecRes_secPullback (f := j) (sX := c) rfl (le_inter_const U i 0) _ ht ht',
    ← hu, deRhamMap_diff]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (deRhamDiff_mem_exactForms k _ 0 _)

variable [Y.IsSeparated] [P.IsSeparated] (D : KProdData c sY sP)
  (V : FinAffineCover Y) (τ : CornerFunctional sY V 2 2 k)
  (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
  (hP : Nonempty (FinAffineCover P))
local notation "A" => D.cover U V
local notation "B" => cechDeRhamBicomplex sP (A)
local notation "T" => cechDeRhamComplex sP (A)

include hstalk hdim in
/-- A coherent top row on the complete product pushes forward to the global
regular differential obtained by tracing the row on each base chart. -/
theorem pushforward_regular (w : cechObj sP (A).open_ 4 3)
    (hw : cechDiff sP (A).open_ 4 3 w = 0)
    (ht : (B).totD 7 ((B).totSingle (rfl : 4 + 3 = 7) w) = 0) :
    let ω := D.traceFamily V τ 1 U w
    let hδ := D.traceFamily_closed V τ 1 w hw
    let hd : cechDeRhamDH c U 1 0 ω = 0 :=
      (cech_forms_vanish c U (n := 1) (p := 2) (by decide) 0).elim _ _
    kunnethPushforward D hX hY hP 1 6 (τ.onH_dR hY 5 rfl)
        (H_dR_equiv sP hP (A) 7 ((T).mkH 7 ((B).totSingle (rfl : 4 + 3 = 7) w) ht)) =
      H_dR_equiv c hX U 1 ((cechDeRhamComplex c U).mkH 1 (regularCochain c U ω)
        (regularCochain_closed c U ω hδ hd)) := by
  intro ω hδ hd
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have h : x ∈ ⨆ i, U.open_ i := by rw [U.covers]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp h
  apply (H_dR_equiv c hX U 1).symm.injective
  apply chart_injective c hstalk hdim U i ⟨⟨x, hi⟩⟩
  rw [LinearEquiv.symm_apply_apply]
  erw [chartClass_pushforward_mkH D U V i τ hX hY hP 1 5 rfl _ ht]
  change (exactForms k _ 1).mkQ (D.traceRow U V i τ 1 w) =
    (exactForms k _ 1).mkQ (deRhamSecRes c (le_inter_const U i 0) 1 (ω (fun _ => i)))
  exact congrArg _ (D.traceFamily_apply V τ 1 i w).symm

variable [IsProper c] {L : Scheme.{0}} [L.IsSeparated] [Nonempty L]
  (j : L ⟶ X) [IsOpenImmersion j] (hL : Nonempty (FinAffineCover L))

include hstalk hdim in
/-- A nonzero coefficient of the complete row detects the trace on every nonempty
test open, even when the row is evaluated outside that open. -/
theorem pullback_trace_ne_zero (w : cechObj sP (A).open_ 4 3)
    (hw : cechDiff sP (A).open_ 4 3 w = 0)
    (ht : (B).totD 7 ((B).totSingle (rfl : 4 + 3 = 7) w) = 0)
    (i : Fin U.m) (hi : D.traceRow U V i τ 1 w ≠ 0) :
    H_dR_pullback (f := j) (sY := c) rfl hL hX 1
      (kunnethPushforward D hX hY hP 1 6 (τ.onH_dR hY 5 rfl)
        (H_dR_equiv sP hP (A) 7 ((T).mkH 7 ((B).totSingle (rfl : 4 + 3 = 7) w) ht))) ≠ 0 := by
  rw [pushforward_regular c hstalk hdim U D V τ hX hY hP w hw ht]
  refine CycleQ2CurveRegularFormRestriction.pullback_regularClass_ne_zero c j hstalk hdim
    hL hX U (D.traceFamily V τ 1 U w) (D.traceFamily_closed V τ 1 w hw)
    ((cech_forms_vanish c U (n := 1) (p := 2) (by decide) 0).elim _ _) ?_
  intro he
  apply hi
  rw [← D.traceFamily_apply V τ 1 i w, he]
  exact map_zero _

variable {Z N M S : Scheme.{0}} [Z.IsSeparated] [N.IsSeparated] [M.IsSeparated] [S.IsSeparated]
  {sZ : Z ⟶ Spec (CommRingCat.of k)} {sN : N ⟶ Spec (CommRingCat.of k)}
  {sM : M ⟶ Spec (CommRingCat.of k)} {sS : S ⟶ Spec (CommRingCat.of k)}
  {E : KProdData sZ sN sM} {D' : KProdData (j ≫ c) sY sS}
  (F : KProdHom D' E) (G : KProdHom D' D) (hG : G.fX = j) (hg : G.fY = 𝟙 Y)
  (hZ : Nonempty (FinAffineCover Z)) (hN : Nonempty (FinAffineCover N))
  (hM : Nonempty (FinAffineCover M)) (hS : Nonempty (FinAffineCover S))

include hstalk hdim hG hg hL hX in
/-- It suffices to extend the pulled-back cup to a coherent top row on the complete
product, with one nonzero section coefficient. The morphism `F` permits simultaneous
change of the spatial model and further shrinking of the test open. -/
theorem cup_ne_zero_of_global_row (z : H_dR sM hM 4) (η : H_dR sN hN 3)
    (tr : H_dR sN hN 6 →ₗ[k] k)
    (htr : tr = (τ.onH_dR hY 5 rfl).comp (H_dR_pullback F.hY hY hN 6))
    (w : cechObj sP (A).open_ 4 3) (hw : cechDiff sP (A).open_ 4 3 w = 0)
    (ht : (B).totD 7 ((B).totSingle (rfl : 4 + 3 = 7) w) = 0)
    (i : Fin U.m) (hi : D.traceRow U V i τ 1 w ≠ 0)
    (hcup : H_dR_cup sS hS 4 3 (H_dR_pullback F.hP hS hM 4 z)
        (H_dR_pullback D'.h₂ hS hY 3 (H_dR_pullback F.hY hY hN 3 η)) =
      H_dR_pullback G.hP hS hP 7
        (H_dR_equiv sP hP (A) 7 ((T).mkH 7 ((B).totSingle (rfl : 4 + 3 = 7) w) ht))) :
    kunnethPushforward E hZ hN hM 1 6 tr
      (H_dR_cup sM hM 4 3 z (H_dR_pullback E.h₂ hM hN 3 η)) ≠ 0 := by
  let t := τ.onH_dR hY 5 rfl
  let x := H_dR_equiv sP hP (A) 7 ((T).mkH 7 ((B).totSingle (rfl : 4 + 3 = 7) w) ht)
  have h₁ : H_dR_pullback F.hX hL hZ 1 (kunnethPushforward E hZ hN hM 1 6 tr
      (H_dR_cup sM hM 4 3 z (H_dR_pullback E.h₂ hM hN 3 η))) =
      kunnethPushforward D' hL hY hS 1 6 t (H_dR_pullback G.hP hS hP 7 x) := by
    unfold x
    rw [← hcup, htr]
    exact kunnethPushforward_natural_cup_snd F hL hY hS hZ hN hM 1 4 3 6 rfl t z η
  have h₂ : H_dR_pullback G.hY hY hY 6 = LinearMap.id := by
    have e {g : Y ⟶ Y} (h : g ≫ sY = sY) (he : g = 𝟙 Y) :
        H_dR_pullback h hY hY 6 = LinearMap.id := by
      subst g
      exact H_dR_pullback_id sY hY 6
    exact e G.hY hg
  have h₃ : H_dR_pullback G.hX hL hX 1 =
      H_dR_pullback (f := j) (sY := c) rfl hL hX 1 := by
    have e {f : L ⟶ X} (h : f ≫ c = j ≫ c) (he : f = j) :
        H_dR_pullback h hL hX 1 = H_dR_pullback (f := j) (sY := c) rfl hL hX 1 := by
      subst f
      rfl
    exact e G.hX hG
  have h₄ := kunnethPushforward_natural G hL hY hS hX hY hP 1 6 t x
  erw [h₂, h₃, LinearMap.comp_id] at h₄
  intro hzero
  rw [hzero, map_zero] at h₁
  exact pullback_trace_ne_zero c hstalk hdim U D V τ hX hY hP j hL w hw ht i hi
    (h₄.trans h₁.symm)

end Proper

end CycleQ2FilteredCupTrace
end

end

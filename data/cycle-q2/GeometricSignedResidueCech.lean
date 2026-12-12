import Proposal.GeometricMarkedHodgeGauge
import Proposal.GeometricFiniteCechOrbitPullback
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Tactic.Abel

/-! Changing the coordinate chart at each endpoint of a Čech edge and adding a
vertex gauge. Prepared for fqlx with OpenAI ChatGPT assistance. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2SignedResidueCech

open CategoryTheory Opposite TopologicalSpace
open CycleQ2GeometricSheafLocalIso

variable {X Y : TopCat.{0}} (f : X ⟶ Y) (F : AddSheaf X) (Q : AddSheaf Y)
    (J : (TopCat.Sheaf.pushforward AddCommGrpCat f).obj F ⟶ Q)

private abbrev pre (W : Opens Y) := (Opens.map f).obj W
private abbrev applyJ (W : Opens Y) : F.obj.obj (op (pre f W)) →+ Q.obj.obj (op W) :=
  (J.hom.app (op W)).hom

/-- The residue of the vertex gauge plus the transition from the native chart
to the moving chart, taken before restricting to an edge. -/
def vertex {ι : Type} (U : ι → Opens Y)
    (gauge endpoint : ∀ i, F.obj.obj (op (pre f (U i)))) (i : ι) : Q.obj.obj (op (U i)) :=
  applyJ f F Q J (U i) (gauge i + endpoint i)

/-- The zero-cochain for the differential taking the second restriction
minus the first on each ordered overlap. -/
def primitive {ι : Type} (U : ι → Opens Y)
    (gauge endpoint : ∀ i, F.obj.obj (op (pre f (U i)))) : CycleQ2FiniteCechDescent.Zero Q U :=
  -vertex f F Q J U gauge endpoint

theorem primitive_apply {ι : Type} (U : ι → Opens Y)
    (gauge endpoint : ∀ i, F.obj.obj (op (pre f (U i)))) (i : ι) :
    primitive f F Q J U gauge endpoint i = -applyJ f F Q J (U i) (gauge i + endpoint i) := rfl

private theorem vertex_res {ι : Type} (U : ι → Opens Y)
    (gauge endpoint : ∀ i, F.obj.obj (op (pre f (U i)))) (i : ι) (W : Opens Y) (hi : W ≤ U i) :
    res Q hi (vertex f F Q J U gauge endpoint i) = applyJ f F Q J W
      (res F (fun _ hx => hi hx) (gauge i) + res F (fun _ hx => hi hx) (endpoint i)) := by
  have e := NatTrans.naturality_apply J.hom (homOfLE hi).op (gauge i + endpoint i)
  exact e.symm.trans (congrArg (applyJ f F Q J W) (map_add (res F (fun _ hx => hi hx)) _ _))

/-- An edge identity on the curve descends through adjunction on the surface,
with the vertex sums formed on the original vertex opens. -/
theorem image_signed_edges {ι : Type} (U : ι → Opens Y)
    (gauge endpoint : ∀ i, F.obj.obj (op (pre f (U i)))) (i j : ι)
    (W : Opens Y) (hi : W ≤ U i) (hj : W ≤ U j) (x y : F.obj.obj (op (pre f W)))
    (he : -x + y = res F (fun _ hx => hi hx) (gauge i + endpoint i) -
      res F (fun _ hx => hj hx) (gauge j + endpoint j)) :
    -applyJ f F Q J W x + applyJ f F Q J W y =
      res Q hi (vertex f F Q J U gauge endpoint i) - res Q hj (vertex f F Q J U gauge endpoint j) := by
  rw [← map_neg, ← map_add, he, map_sub, vertex_res, vertex_res]
  simp only [map_add]

/-- On any common subopen, the two signed adjunction images sum to the
coboundary in the first-minus-second convention. The central coordinate
edge can be arbitrary. -/
theorem signed_sum {ι : Type} (U : ι → Opens Y)
    (gauge endpoint : ∀ i, F.obj.obj (op (pre f (U i)))) (i j : ι)
    (W : Opens Y) (hi : W ≤ U i) (hj : W ≤ U j) (e : F.obj.obj (op (pre f W))) :
    -applyJ f F Q J W (e + (res F (fun _ hx => hj hx) (gauge j) - res F (fun _ hx => hi hx) (gauge i))) +
      applyJ f F Q J W (e + res F (fun _ hx => hi hx) (endpoint i) - res F (fun _ hx => hj hx) (endpoint j)) =
      res Q hi (vertex f F Q J U gauge endpoint i) - res Q hj (vertex f F Q J U gauge endpoint j) := by
  rw [vertex_res, vertex_res]
  simp only [map_add, map_sub]
  abel

section ChartChange

open CycleQ2FiniteInjectiveCech (One IsOneCocycle edgeValue)
open CycleQ2MarkedHodgeGauge (correction sum_eq_correction_neg)

variable {ι κ : Type} (T : κ → Opens X) (c : One F T)

/-- Changing both charts of a closed edge introduces one transition at
each endpoint, with opposite signs. All four charts contain the same open. -/
theorem change_charts (hc : IsOneCocycle F T c) (a b p q : κ) (Z : Opens X)
    (ha : Z ≤ T a) (hb : Z ≤ T b) (hp : Z ≤ T p) (hq : Z ≤ T q) :
    edgeValue F T c a b Z ha hb =
      edgeValue F T c p q Z hp hq + edgeValue F T c a p Z ha hp - edgeValue F T c b q Z hb hq := by
  have h₁ := hc a b q Z ha hb hq
  have h₂ := hc a p q Z ha hp hq
  unfold edgeValue
  linear_combination (norm := abel) h₂ - h₁

variable (U : ι → Opens Y)

private abbrev commonPre {W V : Opens Y} (h : W ≤ V) : pre f W ≤ pre f V := fun _ hx => h hx

/-- The curve edge in the chosen charts, restricted to the full surface overlap. -/
def chartEdge (a : ι → κ) (ha : ∀ i, pre f (U i) ≤ T (a i)) (i j : ι) :=
  edgeValue F T c (a i) (a j) (pre f (U i ⊓ U j))
    ((commonPre f inf_le_left).trans (ha i)) ((commonPre f inf_le_right).trans (ha j))

/-- The transition between the two choices of chart at a single vertex. -/
def chartTransition (a b : ι → κ)
    (ha : ∀ i, pre f (U i) ≤ T (a i)) (hb : ∀ i, pre f (U i) ≤ T (b i)) (i : ι) :=
  edgeValue F T c (a i) (b i) (pre f (U i)) (ha i) (hb i)

private theorem chartTransition_res (a b : ι → κ)
    (ha : ∀ i, pre f (U i) ≤ T (a i)) (hb : ∀ i, pre f (U i) ≤ T (b i))
    (i : ι) (W : Opens Y) (h : W ≤ U i) :
    res F (commonPre f h) (chartTransition f F T c U a b ha hb i) =
      edgeValue F T c (a i) (b i) (pre f W) ((commonPre f h).trans (ha i)) ((commonPre f h).trans (hb i)) :=
  res_comp F (le_inf (ha i) (hb i)) (commonPre f h) (c (a i) (b i))

/-- For a closed test cocycle, the signed sum is a Čech coboundary on the
whole common cover. Its primitive is computed from the gauges and the two
choices of chart, using only the cocycle law for the test edges. -/
theorem signed_chart_coboundary (hc : IsOneCocycle F T c) (a b : ι → κ)
    (ha : ∀ i, pre f (U i) ≤ T (a i)) (hb : ∀ i, pre f (U i) ≤ T (b i))
    (gauge : ∀ i, F.obj.obj (op (pre f (U i)))) :
    let m : One Q U := fun i j => -applyJ f F Q J _ (chartEdge f F T c U b hb i j +
      (res F (commonPre f inf_le_right) (gauge j) - res F (commonPre f inf_le_left) (gauge i)))
    let g : One Q U := fun i j => applyJ f F Q J _ (chartEdge f F T c U a ha i j)
    m + g = correction U (primitive f F Q J U gauge (chartTransition f F T c U a b ha hb)) := by
  unfold primitive
  apply sum_eq_correction_neg
  intro i j
  let W := U i ⊓ U j
  have he := change_charts F T c hc (a i) (a j) (b i) (b j) (pre f W)
    ((commonPre f inf_le_left).trans (ha i)) ((commonPre f inf_le_right).trans (ha j))
    ((commonPre f inf_le_left).trans (hb i)) ((commonPre f inf_le_right).trans (hb j))
  change -applyJ f F Q J W _ + applyJ f F Q J W (edgeValue F T c (a i) (a j) _ _ _) = _
  rw [he, ← chartTransition_res f F T c U a b ha hb i W inf_le_left,
    ← chartTransition_res f F T c U a b ha hb j W inf_le_right]
  exact signed_sum f F Q J U gauge (chartTransition f F T c U a b ha hb) i j W
      inf_le_left inf_le_right (chartEdge f F T c U b hb i j)

end ChartChange

section Evaluation

variable {T Z : TopCat.{0}} (q : T ⟶ Z) (r : X ⟶ T) (A : AddSheaf Z) (B : AddSheaf T)
  (qForms : A ⟶ (TopCat.Sheaf.pushforward AddCommGrpCat q).obj B)
  (time : B ⟶ (TopCat.Sheaf.pushforward AddCommGrpCat r).obj F)

/-- Pull a section along the first map, apply the time evaluation along the
second map, then restrict to the chosen open of the curve. -/
def evaluate {P : Opens Z} {U : Opens X} (h : U ≤ pre r (pre q P)) :
    A.obj.obj (op P) →+ F.obj.obj (op U) :=
  (res F h).comp ((time.hom.app (op (pre q P))).hom.comp (qForms.hom.app (op P)).hom)

theorem evaluate_source {P Q : Opens Z} {U : Opens X} (k : Q ≤ P)
    (h : U ≤ pre r (pre q Q)) (s : A.obj.obj (op P)) :
    evaluate F q r A B qForms time h (res A k s) =
      evaluate F q r A B qForms time (fun _ hx => k (h hx)) s := by
  let kq : pre q Q ≤ pre q P := fun _ hx => k hx
  let kr : pre r (pre q Q) ≤ pre r (pre q P) := fun _ hx => kq hx
  let a : B.obj.obj (op (pre q P)) := qForms.hom.app (op P) s
  have hq : qForms.hom.app (op Q) (res A k s) = res B kq a :=
    NatTrans.naturality_apply qForms.hom (homOfLE k).op s
  have hr : time.hom.app (op (pre q Q)) (res B kq a) =
      res F kr (time.hom.app (op (pre q P)) a) :=
    NatTrans.naturality_apply time.hom (homOfLE kq).op a
  exact (congrArg (fun x => res F h (time.hom.app (op (pre q Q)) x)) hq).trans
    ((congrArg (res F h) hr).trans (res_comp F kr h _))

open CycleQ2FiniteCechOrbitPullback (cover pullOne)
open CycleQ2FiniteCechRefinement (restrictOne)
open CycleQ2FiniteInjectiveCech (One edgeValue)
open CycleQ2FiniteCechDescent (Zero)
open CycleQ2MarkedHodgeGauge (correction)

/-- Evaluate a refined edge with a vertex correction by pulling the original
edge twice and evaluating each vertex on the same common subopen. -/
theorem evaluate_gauge_edge {ι κ : Type} (D : κ → Opens Z) (P : ι → Opens Z)
    (σ : ι → κ) (hσ : ∀ i, P i ≤ D (σ i)) (c : One A D) (g : Zero A P)
    (p : One A P) (hp : p = restrictOne D P σ hσ c + correction P g)
    (i j : ι) (W : Opens X) (h : W ≤ pre r (pre q (P i ⊓ P j))) :
    evaluate F q r A B qForms time h (p i j) =
      edgeValue F (cover r (cover q D)) (pullOne r time _ (pullOne q qForms D c))
        (σ i) (σ j) W (fun _ hx => hσ i (h hx).1) (fun _ hx => hσ j (h hx).2) +
      (evaluate F q r A B qForms time (fun _ hx => (h hx).2) (g j) -
        evaluate F q r A B qForms time (fun _ hx => (h hx).1) (g i)) := by
  subst p
  change evaluate F q r A B qForms time h
    (res A (inf_le_inf (hσ i) (hσ j)) (c (σ i) (σ j)) +
      (res A inf_le_right (g j) - res A inf_le_left (g i))) = _
  simp only [map_add, map_sub, evaluate_source]
  rfl

end Evaluation

end CycleQ2SignedResidueCech
end
#print axioms CycleQ2SignedResidueCech.signed_sum
#print axioms CycleQ2SignedResidueCech.signed_chart_coboundary

import Proposal.GeometricSheafLocalIso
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

private theorem vertex_res {ι : Type} (U : ι → Opens Y)
    (gauge endpoint : ∀ i, F.obj.obj (op (pre f (U i)))) (i : ι) (W : Opens Y) (hi : W ≤ U i) :
    res Q hi (vertex f F Q J U gauge endpoint i) = applyJ f F Q J W
      (res F (fun _ hx => hi hx) (gauge i) + res F (fun _ hx => hi hx) (endpoint i)) := by
  have e := NatTrans.naturality_apply J.hom (homOfLE hi).op (gauge i + endpoint i)
  exact e.symm.trans (congrArg (applyJ f F Q J W) (map_add (res F (fun _ hx => hi hx)) _ _))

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

end Evaluation

end CycleQ2SignedResidueCech
end
#print axioms CycleQ2SignedResidueCech.signed_sum

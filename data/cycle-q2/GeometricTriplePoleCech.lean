import Proposal.GeometricDoublePoleCech
import Proposal.GeometricTriplePoleVertex
import Proposal.GeometricTriplePoleMixed
import Proposal.GeometricAffineResidueEvaluation

/-! # Global Čech classes from the three components of a normalized triple-pole residue -/
noncomputable section
namespace CycleQ2TriplePoleCech
open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham
open CycleQ2DoublePoleCech (vertex_le)
universe u
variable {K : Type u} [CommRing K] {T : Scheme.{u}}
  (s : T ⟶ Spec (CommRingCat.of K)) (V : FinAffineCover T)

private abbrev B := cechDeRhamBicomplex s V

/-- The normalized residue has Čech components in bidegrees (3,0), (2,1), and (1,2). -/
def cochain (r : cechObj s V.open_ 3 0) (q : cechObj s V.open_ 2 1) (t : cechObj s V.open_ 1 2) :
    (B s V).totObj 3 :=
  CycleQ2DoublePoleCech.cochain s V r q + (B s V).totSingle (rfl : 1 + 2 = 3) t

theorem closed (r : cechObj s V.open_ 3 0) (q : cechObj s V.open_ 2 1) (t : cechObj s V.open_ 1 2)
    (hdr : cechDeRhamDH s V 3 0 r = 0)
    (hrq : cechDeRhamDH s V 2 1 q = cechDiff s V.open_ 3 0 r)
    (hqt : cechDiff s V.open_ 2 1 q + cechDeRhamDH s V 1 2 t = 0)
    (ht : cechDiff s V.open_ 1 2 t = 0) :
    (cechDeRhamComplex s V).d 3 (cochain s V r q t) = 0 := by
  change (B s V).totD 3 (cochain s V r q t) = 0
  funext p k h
  have hh : p + k = 4 := h.down
  have cases : (p = 0 ∧ k = 4) ∨ (p = 1 ∧ k = 3) ∨ (p = 2 ∧ k = 2) ∨
      (p = 3 ∧ k = 1) ∨ (p = 4 ∧ k = 0) := by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [KBicomplex.totD_zero_succ]
    change cechDiff s V.open_ 0 3 (0+0+0) = 0
    simp
  · rw [KBicomplex.totD_succ_succ]
    change cechDeRhamDH s V 0 3 (0+0+0) + (-1 : ℤ)^1 • cechDiff s V.open_ 1 2 (0+0+t) = 0
    simp [ht]
  · rw [KBicomplex.totD_succ_succ]
    change cechDeRhamDH s V 1 2 (0+0+t) + (-1 : ℤ)^2 • cechDiff s V.open_ 2 1 (0+q+0) = 0
    simpa [add_comm] using hqt
  · rw [KBicomplex.totD_succ_succ]
    change cechDeRhamDH s V 2 1 (0+q+0) + (-1 : ℤ)^3 • cechDiff s V.open_ 3 0 (r+0+0) = 0
    simp [hrq]
  · rw [KBicomplex.totD_succ_zero]
    change cechDeRhamDH s V 3 0 (r+0+0) = 0
    simpa using hdr

/-- The cover-independent class of the three-component residue cocycle. -/
def globalClass [T.IsSeparated] (hT : Nonempty (FinAffineCover T))
    (r : cechObj s V.open_ 3 0) (q : cechObj s V.open_ 2 1) (t : cechObj s V.open_ 1 2)
    (hdr : cechDeRhamDH s V 3 0 r = 0)
    (hrq : cechDeRhamDH s V 2 1 q = cechDiff s V.open_ 3 0 r)
    (hqt : cechDiff s V.open_ 2 1 q + cechDeRhamDH s V 1 2 t = 0)
    (ht : cechDiff s V.open_ 1 2 t = 0) : H_dR s hT 3 :=
  H_dR_equiv s hT V 3 ((cechDeRhamComplex s V).mkH 3 (cochain s V r q t)
    (closed s V r q t hdr hrq hqt ht))

variable {X : Scheme.{u}} {sx : X ⟶ Spec (CommRingCat.of K)} {f : X ⟶ T}
  (hf : f ≫ s = sx) (U : FinAffineCover X) (i : Fin V.m) (hi : ∀ j, U.open_ j ≤ f ⁻¹ᵁ V.open_ i)

/-- A map factoring through one gradient chart sees the vertex whenever the
edge and triangle vanish on constant tuples of that chart. -/
theorem pullback_cochain (r : cechObj s V.open_ 3 0) (q : cechObj s V.open_ 2 1)
    (t : cechObj s V.open_ 1 2) (hq : q (fun _ => i) = 0) (ht : t (fun _ => i) = 0)
    (a : deRhamSec sx ⊤ 3)
    (ha : ∀ α : Fin 1 → Fin U.m,
      deRhamMap (secPullback hf (vertex_le V U i hi α)) 3 (r (fun _ => i)) =
        deRhamMap (secRes sx (show U.inter α ≤ ⊤ from le_top)) 3 a) :
    (pullbackChainMap hf U V (fun _ => i) hi).f 3 (cochain s V r q t) =
      (cechDeRhamAug sx U).f 3 a := by
  have hz : (pullbackChainMap hf U V (fun _ => i) hi).f 3
      ((B s V).totSingle (rfl : 1 + 2 = 3) t) = 0 := by
    funext p k h α
    have hh : p + k = 3 := h.down
    have cases : (p = 0 ∧ k = 3) ∨ (p = 1 ∧ k = 2) ∨ (p = 2 ∧ k = 1) ∨ (p = 3 ∧ k = 0) := by omega
    rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · change deRhamMap _ 0 0 = 0
      exact map_zero _
    · change deRhamMap _ 1 (t (fun _ => i)) = 0
      rw [ht,map_zero]
    · change deRhamMap _ 2 0 = 0
      exact map_zero _
    · change deRhamMap _ 3 0 = 0
      exact map_zero _
  let pull := (pullbackChainMap hf U V (fun _ => i) hi).f 3
  let base := CycleQ2DoublePoleCech.cochain s V r q
  let tri := (B s V).totSingle (rfl : 1 + 2 = 3) t
  exact (pull.map_add base tri).trans
    ((congrArg (pull base + ·) hz).trans ((add_zero _).trans
      (CycleQ2DoublePoleCech.pullback_cochain s V hf U i hi r q hq a ha)))

/-- A single native chart evaluates the global triple-pole class at its three-form. -/
theorem pullback_globalClass [X.IsSeparated] [T.IsSeparated] (hX : Nonempty (FinAffineCover X))
    (hT : Nonempty (FinAffineCover T)) (r : cechObj s V.open_ 3 0) (q : cechObj s V.open_ 2 1)
    (t : cechObj s V.open_ 1 2) (hdr : cechDeRhamDH s V 3 0 r = 0)
    (hrq : cechDeRhamDH s V 2 1 q = cechDiff s V.open_ 3 0 r)
    (hqt : cechDiff s V.open_ 2 1 q + cechDeRhamDH s V 1 2 t = 0)
    (ht : cechDiff s V.open_ 1 2 t = 0) (hqdiag : q (fun _ => i) = 0) (htdiag : t (fun _ => i) = 0)
    (a : deRhamSec sx ⊤ 3) (hda : deRhamDiff K (Sec sx ⊤) 3 a = 0)
    (ha : ∀ α : Fin 1 → Fin U.m,
      deRhamMap (secPullback hf (vertex_le V U i hi α)) 3 (r (fun _ => i)) =
        deRhamMap (secRes sx (show U.inter α ≤ ⊤ from le_top)) 3 a) :
    H_dR_pullback hf hX hT 3 (globalClass s V hT r q t hdr hrq hqt ht) =
      H_dR_equiv sx hX U 3 ((cechDeRhamAug sx U).mapH 3
        ((deRhamComplex K (Sec sx ⊤)).mkH 3 a hda)) := by
  rw [H_dR_pullback_eq_pullbackChainMap hf hX hT U V (fun _ => i) hi]
  simp only [globalClass,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  congr 1
  have eqClass {x y : (cechDeRhamComplex sx U).obj 3}
      (hx : (cechDeRhamComplex sx U).d 3 x = 0) (hy : (cechDeRhamComplex sx U).d 3 y = 0)
      (h : x = y) : (cechDeRhamComplex sx U).mkH 3 x hx = (cechDeRhamComplex sx U).mkH 3 y hy := by
    subst y
    rfl
  exact eqClass _ _ (pullback_cochain s V hf U i hi r q t hqdiag htdiag a ha)

/-- The constant vertex intersection is the one chosen target chart. -/
theorem constantVertex_le (htop : (⊤ : X.Opens) ≤ f ⁻¹ᵁ V.open_ i) :
    (⊤ : X.Opens) ≤ f ⁻¹ᵁ V.inter (fun _ : Fin 1 => i) := by
  intro x hx
  change f x ∈ V.inter (fun _ : Fin 1 => i)
  exact (mem_opensInter _ _ _).mpr (fun _ => htop hx)

/-- The actual vertex of an arbitrary degree-three cochain restricts to a
closed global form when its vertex differential vanishes. -/
theorem pulledVertex_closed (htop : (⊤ : X.Opens) ≤ f ⁻¹ᵁ V.open_ i)
    (r : cechObj s V.open_ 3 0) (hdr : cechDeRhamDH s V 3 0 r = 0) :
    deRhamDiff K (Sec sx ⊤) 3 (deRhamMap (secPullback hf (constantVertex_le V i htop)) 3
      (r (fun _ => i))) = 0 := by
  have hr : deRhamDiff K _ 3 (r (fun _ => i)) = 0 := congrFun hdr (fun _ => i)
  rw [← deRhamMap_diff,hr,map_zero]

/-- On any scheme mapping entirely to a target chart, the global class is
represented by the pullback of the original vertex. No vertex comparison is required. -/
theorem pullback_on_chart [X.IsSeparated] [T.IsSeparated] (hX : Nonempty (FinAffineCover X))
    (hT : Nonempty (FinAffineCover T)) (htop : (⊤ : X.Opens) ≤ f ⁻¹ᵁ V.open_ i)
    (r : cechObj s V.open_ 3 0) (q : cechObj s V.open_ 2 1) (t : cechObj s V.open_ 1 2)
    (hdr : cechDeRhamDH s V 3 0 r = 0)
    (hrq : cechDeRhamDH s V 2 1 q = cechDiff s V.open_ 3 0 r)
    (hqt : cechDiff s V.open_ 2 1 q + cechDeRhamDH s V 1 2 t = 0)
    (ht : cechDiff s V.open_ 1 2 t = 0) (hqdiag : q (fun _ => i) = 0) (htdiag : t (fun _ => i) = 0) :
    H_dR_pullback hf hX hT 3 (globalClass s V hT r q t hdr hrq hqt ht) =
      H_dR_equiv sx hX U 3 ((cechDeRhamAug sx U).mapH 3
        ((deRhamComplex K (Sec sx ⊤)).mkH 3
          (deRhamMap (secPullback hf (constantVertex_le V i htop)) 3 (r (fun _ => i)))
          (pulledVertex_closed s V hf i htop r hdr))) := by
  let hi := fun j => (show U.open_ j ≤ ⊤ from le_top).trans htop
  apply pullback_globalClass s V hf U i hi hX hT r q t hdr hrq hqt ht hqdiag htdiag
  intro α
  let hv := constantVertex_le V i htop
  let hα := vertex_le V U i hi α
  let hres := show U.inter α ≤ ⊤ from le_top
  have hcomp : (secRes sx hres).comp (secPullback hf hv) = secPullback hf hα := by
    ext b
    change (f.appLE _ _ _ ≫ X.presheaf.map _).hom b = (f.appLE _ _ _).hom b
    rw [Scheme.Hom.appLE_map]
  rw [← LinearMap.comp_apply, ← deRhamMap_comp, hcomp]

end CycleQ2TriplePoleCech
#print axioms CycleQ2TriplePoleCech.closed
#print axioms CycleQ2TriplePoleCech.pullback_globalClass
#print axioms CycleQ2TriplePoleCech.pullback_on_chart
end

/-! # A triple-pole residue on a cover by normalized gradient charts -/

noncomputable section
namespace CycleQ2TriplePoleAtlas

open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham MvPolynomial
open CycleQ2DoublePoleWeights (sexticWeight scale)
open CycleQ2TriplePoleVertex (poleThreeVertex)
open CycleQ2TriplePoleMixed (weightedEdge poleThreeEdge)
open CycleQ2TriplePoleTriangles (triangleForm triangleForm_changeFrame)

variable {K : Type} [Field K] {T : Scheme} (s : T ⟶ Spec (CommRingCat.of K))
    (V : FinAffineCover T) (F : MvPolynomial (Fin 5) K)

/-- Coordinates on a weighted sextic gradient cover. On overlaps the homogeneous
coordinates may differ by an invertible section of varying value. -/
structure Atlas where
  chart : Fin V.m → Fin 4
  normal : Fin V.m → Fin 5
  chartOpen : Fin 4 → T.Opens
  le_chart (i) : V.open_ i ≤ chartOpen (chart i)
  distinct (i) : (chart i).castSucc ≠ normal i
  x (a) (W : T.Opens) (_ : W ≤ chartOpen a) : Fin 5 → Sec s W
  u (a) (W : T.Opens) (_ : W ≤ chartOpen a) : Fin 5 → Sec s W
  one (a W ha) : x a W ha a.castSucc = 1
  equation_zero (a W ha) : aeval (x a W ha) F = 0
  inverse (i a W ha) (_ : W ≤ V.open_ i) :
    u a W ha (normal i) * aeval (x a W ha) (pderiv (normal i) F) = 1
  transition (a b) (W : T.Opens) (_ : W ≤ chartOpen a) (_ : W ≤ chartOpen b) : (Sec s W)ˣ
  changeFrame (a b W U ha hb) (h : U ≤ W) :
    (secRes s h) ∘ x a W ha = scale sexticWeight (transition a b U (h.trans ha) hb : Sec s U) (x b U hb)

namespace Atlas
variable {s V F} (D : Atlas s V F) (hf : F.IsWeightedHomogeneous sexticWeight 6)
    (p : MvPolynomial (Fin 5) K) (hp : p.IsWeightedHomogeneous sexticWeight 12)

/-- The explicit degree-one form of a normalized pole-three residue in a
single coordinate frame on a threefold gradient overlap. -/
def chartTriangle (a : Fin 4) (W : T.Opens) (ha : W ≤ D.chartOpen a)
    (i j k : Fin V.m) : deRhamSec s W 1 :=
  triangleForm K sexticWeight (D.x a W ha) (D.u a W ha)
    (aeval (D.x a W ha) p) (D.normal i) (D.normal j) (D.normal k)

include hf hp in
theorem chartTriangle_res (a b : Fin 4) (W U : T.Opens)
    (ha : W ≤ D.chartOpen a) (hb : U ≤ D.chartOpen b) (h : U ≤ W)
    (i j k : Fin V.m) (hi : W ≤ V.open_ i) (hj : W ≤ V.open_ j) (hk : W ≤ V.open_ k) :
    deRhamSecRes s h 1 (chartTriangle D p a W ha i j k) = chartTriangle D p b U hb i j k :=
  triangleForm_changeFrame K _ _ _ _ _ _ (D.changeFrame a b W U ha hb h) _ p
    (hf) hp (D.normal i) (D.normal j) (D.normal k)
    (D.inverse i a W ha hi) (D.inverse j a W ha hj) (D.inverse k a W ha hk)
    (D.inverse i b U hb (h.trans hi)) (D.inverse j b U hb (h.trans hj))
    (D.inverse k b U hb (h.trans hk))

/-- The actual full Čech row on the coordinate-and-gradient opens.
The first chart determines the frame for each ordered triple of vertices. -/
def triangles : cechObj s V.open_ 1 2 := fun α =>
  chartTriangle D p (D.chart (α 0)) (V.inter α)
    ((opensInter_le _ α 0).trans (D.le_chart (α 0))) (α 0) (α 1) (α 2)

include hf hp in
/-- The Čech differential of the degree-one triangle component vanishes for
every weight-twelve homogeneous numerator of the generic monic sextic. -/
theorem triangles_closed : cechDiff s V.open_ 1 2 (triangles D p) = 0 := by
  funext α
  let W := V.inter α
  let a := D.chart (α 0)
  have h (t : Fin 4) : W ≤ V.open_ (α t) := opensInter_le _ α t
  let ha := (h 0).trans (D.le_chart (α 0))
  have res (k : Fin 4) : deRhamSecRes s (opensInter_le_face V.open_ α k) 1
      (triangles D p (α ∘ k.succAbove)) =
      chartTriangle D p a W ha (α (k.succAbove 0)) (α (k.succAbove 1)) (α (k.succAbove 2)) :=
    chartTriangle_res D hf p hp _ a _ W _ ha (opensInter_le_face V.open_ α k) _ _ _
      (opensInter_le _ _ 0) (opensInter_le _ _ 1) (opensInter_le _ _ 2)
  change (∑ k : Fin 4, (-1 : ℤ)^k.val • deRhamSecRes s
    (opensInter_le_face V.open_ α k) 1 (triangles D p (α ∘ k.succAbove))) = 0
  simp only [res,Fin.sum_univ_four]
  change (1 : ℤ) • chartTriangle D p a W ha (α 1) (α 2) (α 3) +
    (-1 : ℤ) • chartTriangle D p a W ha (α 0) (α 2) (α 3) +
    (1 : ℤ) • chartTriangle D p a W ha (α 0) (α 1) (α 3) +
    (-1 : ℤ) • chartTriangle D p a W ha (α 0) (α 1) (α 2) = 0
  let φ : MvPolynomial (Fin 5) K →ₐ[K] Sec s W := aeval (D.x a W ha)
  simpa only [chartTriangle,φ,aeval_X,sub_eq_add_neg,one_zsmul,neg_one_zsmul] using
    CycleQ2TriplePoleTriangles.coboundary K sexticWeight φ F p
      hf (D.equation_zero a W ha) (D.u a W ha)
      (D.normal (α 0)) (D.normal (α 1)) (D.normal (α 2)) (D.normal (α 3))
      (D.inverse _ a W ha (h 0)) (D.inverse _ a W ha (h 1))
      (D.inverse _ a W ha (h 2)) (D.inverse _ a W ha (h 3))

def chartEdge (a : Fin 4) (W : T.Opens) (ha : W ≤ D.chartOpen a)
    (i j : Fin V.m) : deRhamSec s W 2 :=
  weightedEdge K (D.x a W ha) (D.u a W ha) F p
    (D.normal i) (D.normal j)

include hf hp in
theorem chartEdge_res (a b : Fin 4) (W U : T.Opens)
    (ha : W ≤ D.chartOpen a) (hb : U ≤ D.chartOpen b) (h : U ≤ W)
    (i j : Fin V.m) (hi : W ≤ V.open_ i) (hj : W ≤ V.open_ j) :
    deRhamSecRes s h 2 (chartEdge D p a W ha i j) = chartEdge D p b U hb i j :=
  CycleQ2TriplePoleMixed.weightedEdge_changeFrame (K := K) _ _ _ _ _ _ (D.changeFrame a b W U ha hb h) F p
    (hf) hp (D.normal i) (D.normal j)
    (D.inverse i a W ha hi) (D.inverse j a W ha hj)
    (D.inverse i b U hb (h.trans hi)) (D.inverse j b U hb (h.trans hj))

/-- The normalized pole-three edge cochain on the gradient opens. -/
def edges : cechObj s V.open_ 2 1 := fun α =>
  chartEdge D p (D.chart (α 0)) (V.inter α)
    ((opensInter_le _ α 0).trans (D.le_chart (α 0))) (α 0) (α 1)

include hf hp in
/-- Evaluate the Čech differential on any triple in the specified projective frame. -/
theorem cechDiff_edges (α : Fin 3 → Fin V.m) (a : Fin 4)
    (ha : V.inter α ≤ D.chartOpen a) :
    cechDiff s V.open_ 2 1 (edges D p) α =
      chartEdge D p a (V.inter α) ha (α 1) (α 2) -
      chartEdge D p a (V.inter α) ha (α 0) (α 2) +
      chartEdge D p a (V.inter α) ha (α 0) (α 1) := by
  let W := V.inter α
  have res (k : Fin 3) : deRhamSecRes s (opensInter_le_face V.open_ α k) 2
      (edges D p (α ∘ k.succAbove)) =
      chartEdge D p a W ha (α (k.succAbove 0)) (α (k.succAbove 1)) :=
    chartEdge_res D hf p hp _ a _ W _ ha (opensInter_le_face V.open_ α k) _ _
      (opensInter_le _ _ 0) (opensInter_le _ _ 1)
  change (∑ k : Fin 3, (-1 : ℤ)^k.val • deRhamSecRes s
    (opensInter_le_face V.open_ α k) 2 (edges D p (α ∘ k.succAbove))) = _
  simp only [res,Fin.sum_univ_three]
  change (1 : ℤ) • _ + (-1 : ℤ) • _ + (1 : ℤ) • _ = _
  simp only [one_zsmul,neg_one_zsmul,sub_eq_add_neg]
  rfl

include hf hp in
/-- The middle equation in the actual de Rham–Čech bicomplex follows
from the local mixed equation in each triple intersection's first frame. -/
theorem mixed_of_local
    (h : ∀ (α : Fin 3 → Fin V.m),
      let W := V.inter α
      let a := D.chart (α 0)
      let ha := (opensInter_le _ α 0).trans (D.le_chart (α 0))
      chartEdge D p a W ha (α 1) (α 2) - chartEdge D p a W ha (α 0) (α 2) +
        chartEdge D p a W ha (α 0) (α 1) + deRhamDiff K (Sec s W) 1
          (chartTriangle D p a W ha (α 0) (α 1) (α 2)) = 0) :
    cechDiff s V.open_ 2 1 (edges D p) +
      cechDeRhamDH s V 1 2 (triangles D p) = 0 := by
  funext α
  let ha := (opensInter_le _ α 0).trans (D.le_chart (α 0))
  change cechDiff s V.open_ 2 1 (edges D p) α + _ = 0
  rw [cechDiff_edges D hf p hp α (D.chart (α 0)) ha]
  exact h α

private theorem chartEdge_eq (a : Fin 4) (W : T.Opens) (ha : W ≤ D.chartOpen a)
    (i j : Fin V.m) :
    chartEdge D p a W ha i j = CycleQ2TriplePoleMixed.poleThreeEdge K sexticWeight
      (aeval (D.x a W ha)) F p (D.u a W ha) (D.normal i) (D.normal j) := by
  simp only [chartEdge, CycleQ2TriplePoleMixed.weightedEdge, CycleQ2WeightedCechEdges.edgeForm,
    CycleQ2TriplePoleMixed.poleThreeEdge, aeval_X]
  unfold CycleQ2TriplePoleMixed.edgeCoefficient CycleQ2TriplePoleMixed.edgeNumerator
  congr 1
  ring

include hf hp in
/-- The alternating differential of the edge cochain cancels the exterior
differential of the triangle cochain on the actual gradient opens. -/
theorem mixed_closed :
    cechDiff s V.open_ 2 1 (edges D p) +
      cechDeRhamDH s V 1 2 (triangles D p) = 0 := by
  apply mixed_of_local D hf p hp
  intro α
  let W := V.inter α
  let a := D.chart (α 0)
  have h (t : Fin 3) : W ≤ V.open_ (α t) := opensInter_le _ α t
  let ha := (h 0).trans (D.le_chart (α 0))
  let φ : MvPolynomial (Fin 5) K →ₐ[K] Sec s W := aeval (D.x a W ha)
  dsimp only
  rw [chartEdge_eq,chartEdge_eq,chartEdge_eq]
  simpa only [chartTriangle, φ, aeval_X] using
    CycleQ2TriplePoleMixed.mixed K sexticWeight φ F p
      (hf) hp (D.equation_zero a W ha)
      (by decide) (D.u a W ha)
      (D.normal (α 0)) (D.normal (α 1)) (D.normal (α 2))
      (D.inverse _ a W ha (h 0)) (D.inverse _ a W ha (h 1))
      (D.inverse _ a W ha (h 2))

def chartVertex (a : Fin 4) (W : T.Opens) (ha : W ≤ D.chartOpen a) (i : Fin V.m) :=
  poleThreeVertex sexticWeight (aeval (D.x a W ha)) F p (D.u a W ha) (D.normal i)

include hf hp in
theorem chartVertex_res (a b : Fin 4) (W U : T.Opens) (ha : W ≤ D.chartOpen a)
    (hb : U ≤ D.chartOpen b) (h : U ≤ W) (i : Fin V.m) (hi : W ≤ V.open_ i) :
    deRhamSecRes s h 3 (chartVertex D p a W ha i) = chartVertex D p b U hb i :=
  CycleQ2TriplePoleVertex.poleThreeVertex_changeFrame _ _ _ _ _ _ (D.changeFrame a b W U ha hb h)
    F p hf hp (D.normal i) (D.inverse i a W ha hi) (D.inverse i b U hb (h.trans hi))

def vertices : cechObj s V.open_ 3 0 := fun α =>
  chartVertex D p (D.chart (α 0)) (V.inter α) ((opensInter_le _ α 0).trans (D.le_chart _)) (α 0)

theorem vertices_closed : cechDeRhamDH s V 3 0 (vertices D p) = 0 := by
  funext α
  let i := α 0
  let W := V.inter α
  have hi : W ≤ V.open_ i := opensInter_le _ α 0
  let ha := hi.trans (D.le_chart i)
  exact CycleQ2TriplePoleVertex.poleThreeVertex_closed sexticWeight (aeval (D.x (D.chart i) W ha))
    F p _ (D.normal i) (D.chart i).castSucc (D.distinct i)
    (by simpa only [aeval_X] using D.one (D.chart i) W ha) (D.equation_zero _ W ha)
    (D.inverse i _ W ha hi)

include hf hp in
theorem edge_differential : cechDeRhamDH s V 2 1 (edges D p) = cechDiff s V.open_ 3 0 (vertices D p) := by
  funext α
  let W := V.inter α
  let a := D.chart (α 0)
  have h (t : Fin 2) : W ≤ V.open_ (α t) := opensInter_le _ α t
  let ha := (h 0).trans (D.le_chart _)
  have res (k : Fin 2) : deRhamSecRes s (opensInter_le_face V.open_ α k) 3
      (vertices D p (α ∘ k.succAbove)) = chartVertex D p a W ha (α (k.succAbove 0)) :=
    chartVertex_res D hf p hp _ a _ W _ ha (opensInter_le_face V.open_ α k) _ (opensInter_le _ _ 0)
  change deRhamDiff _ _ 2 (chartEdge D p a W ha (α 0) (α 1)) =
    ∑ k : Fin 2, (-1 : ℤ)^k.val • deRhamSecRes s (opensInter_le_face V.open_ α k) 3 (vertices D p (α ∘ k.succAbove))
  simp only [res, Fin.sum_univ_two, chartEdge_eq]
  change _ = (1 : ℤ) • chartVertex D p a W ha (α 1) + (-1 : ℤ) • chartVertex D p a W ha (α 0)
  simp only [one_zsmul, neg_one_zsmul, ← sub_eq_add_neg]
  exact CycleQ2TriplePoleVertex.vertex_difference sexticWeight _ F p hf hp (D.equation_zero a W ha)
    (by decide) _ _ _ ((show ∀ i, 2 * sexticWeight i ≤ 6 by decide) _)
    ((show ∀ i, 2 * sexticWeight i ≤ 6 by decide) _) (D.inverse _ a W ha (h 0)) (D.inverse _ a W ha (h 1))

/-- The weight-twelve numerator gives a global degree-three class on the covered scheme. -/
def residueClass [T.IsSeparated] : H_dR s ⟨V⟩ 3 :=
  CycleQ2TriplePoleCech.globalClass s V _ _ _ _ (vertices_closed D p) (edge_differential D hf p hp)
    (mixed_closed D hf p hp) (triangles_closed D hf p hp)

variable {X : Scheme} {sx : X ⟶ Spec (CommRingCat.of K)} {f : X ⟶ T}
    (hover : f ≫ s = sx) (i : Fin V.m) (hi : (⊤ : X.Opens) ≤ f ⁻¹ᵁ V.open_ i)

def pulledVertex : deRhamSec sx ⊤ 3 :=
  deRhamMap (secPullback hover hi) 3 (chartVertex D p (D.chart i) (V.open_ i) (D.le_chart i) i)

theorem pulledVertex_closed : deRhamDiff K (Sec sx ⊤) 3 (pulledVertex D p hover i hi) = 0 := by
  rw [pulledVertex, ← deRhamMap_diff]
  have hn := D.inverse i (D.chart i) _ (D.le_chart i) le_rfl
  have h := CycleQ2TriplePoleVertex.poleThreeVertex_closed sexticWeight (aeval (D.x (D.chart i) _ (D.le_chart i)))
    F p _ (D.normal i) (D.chart i).castSucc (D.distinct i)
    (by simpa only [aeval_X] using D.one (D.chart i) _ (D.le_chart i)) (D.equation_zero _ _ _) hn
  exact (congrArg (deRhamMap (secPullback hover hi) 4) h).trans (map_zero _)

/-- A map landing in one gradient open pulls the global class back to the
ordinary three-form of its vertex. -/
theorem pullback_residueClass [X.IsSeparated] [T.IsSeparated] (U : FinAffineCover X)
    (hX : Nonempty (FinAffineCover X)) :
    H_dR_pullback hover hX ⟨V⟩ 3 (residueClass D hf p hp) =
      H_dR_equiv sx hX U 3 ((cechDeRhamAug sx U).mapH 3
        ((deRhamComplex K (Sec sx ⊤)).mkH 3 (pulledVertex D p hover i hi)
          (pulledVertex_closed D p hover i hi))) := by
  let hc (j : Fin U.m) : U.open_ j ≤ f ⁻¹ᵁ V.open_ i := le_top.trans hi
  refine CycleQ2TriplePoleCech.pullback_globalClass s V hover U i hc hX _ _ _ _
    (vertices_closed D p) (edge_differential D hf p hp) (mixed_closed D hf p hp)
    (triangles_closed D hf p hp) ?_ ?_ _ _ ?_
  · simp only [edges, chartEdge, weightedEdge, CycleQ2WeightedCechEdges.edgeForm_self]
  · exact (CycleQ2TriplePoleTriangles.triangleForm_repeat K _ _ _ _ _ _).1
  · intro α
    let hY := opensInter_le V.open_ (fun _ : Fin 1 => i) 0
    let hX' : U.inter α ≤ (⊤ : X.Opens) := le_top
    let hα := CycleQ2DoublePoleCech.vertex_le V U i hc α
    have hcomp : (secPullback hover hα).comp (secRes s hY) =
        (secRes sx hX').comp (secPullback hover hi) := by
      ext b
      change (T.presheaf.map _ ≫ f.appLE _ _ _).hom b = (f.appLE _ _ _ ≫ X.presheaf.map _).hom b
      rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
    let v := chartVertex D p (D.chart i) (V.open_ i) (D.le_chart i) i
    have hres := chartVertex_res D hf p hp (D.chart i) (D.chart i) (V.open_ i) _ (D.le_chart i)
      (hY.trans (D.le_chart i)) hY i le_rfl
    change deRhamMap (secPullback hover hα) 3 (chartVertex D p _ _ _ i) =
      deRhamMap (secRes sx hX') 3 (deRhamMap (secPullback hover hi) 3 v)
    rw [← hres]
    change deRhamMap (secPullback hover hα) 3 (deRhamMap (secRes s hY) 3 v) = _
    rw [← LinearMap.comp_apply, ← deRhamMap_comp, hcomp, deRhamMap_comp]
    rfl

end Atlas
end CycleQ2TriplePoleAtlas
end
#print axioms CycleQ2TriplePoleAtlas.Atlas.residueClass

#print axioms CycleQ2TriplePoleAtlas.Atlas.pullback_residueClass

noncomputable section
namespace CycleQ2TriplePoleAtlas.Atlas
open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham MvPolynomial
open CycleQ2DoublePoleWeights (sexticWeight)
open CycleQ2AffineResidueEvaluation (specBase sectionAlg affineClass affineClass_mkH)
variable {K : Type} [Field K] {T : Scheme} [T.IsSeparated] {s : T ⟶ Spec (CommRingCat.of K)}
    {V : FinAffineCover T} {F : MvPolynomial (Fin 5) K} (D : CycleQ2TriplePoleAtlas.Atlas s V F)
    (hf : F.IsWeightedHomogeneous sexticWeight 6) (p : MvPolynomial (Fin 5) K)
    (hp : p.IsWeightedHomogeneous sexticWeight 12)

/-- Identify the restriction of a triple-pole class with an ordinary affine residue
from equality of the two vertex representatives on global sections. -/
theorem pullback_affineClass {A : Type} [CommRing A] [Algebra K A]
    {j : Spec (CommRingCat.of A) ⟶ T} (hj : j ≫ s = specBase K A) (i : Fin V.m)
    (hi : (⊤ : (Spec (CommRingCat.of A)).Opens) ≤ j ⁻¹ᵁ V.open_ i)
    (U : FinAffineCover (Spec (CommRingCat.of A))) (ω : deRhamModule K A 3)
    (hω : deRhamDiff K A 3 ω = 0)
    (hv : D.pulledVertex p hj i hi = deRhamMap (sectionAlg K A) 3 ω) :
    H_dR_pullback hj ⟨U⟩ ⟨V⟩ 3 (D.residueClass hf p hp) =
      affineClass K A U ⟨U⟩ 3 ((deRhamComplex K A).mkH 3 ω hω) := by
  refine (D.pullback_residueClass hf p hp hj i hi U ⟨U⟩).trans ?_
  refine Eq.trans ?_ (affineClass_mkH K A U ⟨U⟩ 3 ω hω).symm
  apply congrArg (H_dR_equiv _ _ U 3)
  apply congrArg ((cechDeRhamAug _ U).mapH 3)
  have eqClass {x y : deRhamModule K (Sec (specBase K A) ⊤) 3}
      (hx : deRhamDiff _ _ 3 x = 0) (hy : deRhamDiff _ _ 3 y = 0) (hxy : x = y) :
      (deRhamComplex _ _).mkH 3 x hx = (deRhamComplex _ _).mkH 3 y hy := by subst y; rfl
  exact eqClass _ _ hv
end CycleQ2TriplePoleAtlas.Atlas
end
#print axioms CycleQ2TriplePoleAtlas.Atlas.pullback_affineClass

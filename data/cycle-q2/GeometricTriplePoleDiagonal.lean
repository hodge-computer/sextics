import Proposal.GeometricDiagonalResidue
import Proposal.GeometricTriplePoleCech
import Proposal.GeometricInvariantResidueSections

/-! The diagonal action on the three Čech rows of a triple-pole residue. -/

noncomputable section
namespace CycleQ2TriplePoleDiagonal

open MvPolynomial HodgeComputer.CechDeRham
open CycleQ2DiagonalResidue
open CycleQ2WeightedEdgeOrientation (signed tripleOrder tripleOdd)
open CycleQ2WeightedHorizontal (chartForm chartForm_map)
open CycleQ2TriplePoleMixed (edgeNumerator weightedEdge)
open CycleQ2TriplePoleVertex (poleThreeVertex vertexCoefficient)
open CycleQ2TriplePoleTriangles (triangleForm triangleForm_map triangleForm_repeat triangleForm_on_order)

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
local notation "I" => Fin 5
variable (t : I → K)

private theorem differentiate {p : MvPolynomial I K} {a b : K}
    (h : C a * diagonal t p = C b * p) (i : I) :
    C (a * t i) * diagonal t (pderiv i p) = C b * pderiv i p := by
  simpa only [pderiv_C_mul, deriv_diagonal, map_mul, mul_assoc] using congrArg (pderiv i) h

variable (g : A →ₐ[K] A) (x : I → A) (hxy : g ∘ x = moved t x)

include hxy in
private theorem evaluate {p : MvPolynomial I K} {a b : K}
    (h : C a * diagonal t p = C b * p) :
    algebraMap K A a * g (aeval x p) = algebraMap K A b * aeval x p := by
  have h' := congrArg (aeval x) h
  rw [comp_aeval_apply]
  change algebraMap K A a * (aeval (g ∘ x)) p = _
  rw [hxy,ev_move]
  simpa only [map_mul, aeval_C] using h'

variable (f p : MvPolynomial I K) (c : K) (hf : diagonal t f = f)
  (hp : diagonal t p = C c * p)
include hxy hp hf in
private theorem coefficients (i j : I) :
    let v : MvPolynomial I K →ₐ[K] A := aeval x
    let s := fun a => algebraMap K A (t a)
    let b := algebraMap K A c
    g (v p) = b * v p ∧
    s i * g (v (pderiv i p)) = b * v (pderiv i p) ∧
    s i ^ 2 * g (v (pderiv i (pderiv i p))) = b * v (pderiv i (pderiv i p)) ∧
    s i * s j * g (v (pderiv i (pderiv j f))) = v (pderiv i (pderiv j f)) ∧
    s i ^ 3 * g (v (pderiv i (pderiv i (pderiv i f)))) = v (pderiv i (pderiv i (pderiv i f))) := by
  have P : C 1 * diagonal t p = C c * p := by simpa using hp
  have F : C 1 * diagonal t f = C 1 * f := by simpa using hf
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using evaluate t g x hxy P
  · simpa using evaluate t g x hxy (differentiate t P i)
  · simpa [pow_two] using evaluate t g x hxy (differentiate t (differentiate t P i) i)
  · simpa [mul_comm (t j) (t i)] using evaluate t g x hxy (differentiate t (differentiate t F j) i)
  · simpa [pow_succ] using evaluate t g x hxy (differentiate t (differentiate t (differentiate t F i) i) i)

private theorem signed_scale {M : Type*} [AddCommGroup M] [Module A M]
    (b : Bool) (a : A) (v : M) : signed b (a • v) = a • signed b v := by
  cases b <;> simp [signed]

variable (hd : c * ∏ j, t j = 1) (u : I → A)

include hf hp hxy in
private theorem vertex_scalar (i : I) (hi : u i * aeval x (pderiv i f) = 1) :
    let v : MvPolynomial I K →ₐ[K] A := aeval x
    let coeff := vertexCoefficient (v p) (fun a => v (pderiv a p)) u
      (fun a b => v (pderiv a (pderiv b p))) (fun a b => v (pderiv a (pderiv b f)))
      (fun a b d => v (pderiv a (pderiv b (pderiv d f)))) i
    g coeff = algebraMap K A c * algebraMap K A (t i) * coeff := by
  let v : MvPolynomial I K →ₐ[K] A := aeval x
  let s := algebraMap K A (t i)
  let b := algebraMap K A c
  obtain ⟨h0,h1,h2,hF,h3⟩ := coefficients t g x hxy f p c hf hp i i
  have F2 : s^2 * g (v (pderiv i (pderiv i f))) = v (pderiv i (pderiv i f)) := by
    simpa only [pow_two] using hF
  have hs := mapped_inverse g t x hxy f hf i (u i) hi
  dsimp only [vertexCoefficient]
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,hs,h0]
  calc
    _ = b * s * u i ^ 3 * v (pderiv i (pderiv i p)) -
          3 * s * u i ^ 4 * (s * g (v (pderiv i p))) * (s^2 * g (v (pderiv i (pderiv i f)))) +
          b * v p * s * (3 * u i ^ 5 * (s^2 * g (v (pderiv i (pderiv i f))))^2 -
          u i ^ 4 * (s^3 * g (v (pderiv i (pderiv i (pderiv i f)))))) := by
            dsimp only [v,s,b] at *
            linear_combination (norm := ring) algebraMap K A (t i) * u i ^ 3 * h2
    _ = _ := by rw [F2, h1, h3]; dsimp only [v,s,b]; ring

include hf hp hd hxy in
theorem vertex_fixed (w : I → ℕ) (i : I) (hi : u i * aeval x (pderiv i f) = 1) :
    deRhamMap g 3 (poleThreeVertex w (aeval x) f p u i) = poleThreeVertex w (aeval x) f p u i := by
  let s := fun j => algebraMap K A (t j)
  have det := congrArg (algebraMap K A) hd
  rw [map_mul,map_prod,map_one,Fin.prod_univ_succAbove s i] at det
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one] at det
  change algebraMap K A c * (s i * (s (i.succAbove 0) * (s (i.succAbove 1) *
    (s (i.succAbove 2) * s (i.succAbove 3))))) = 1 at det
  unfold poleThreeVertex
  simp only [aeval_X, deRhamMap_smul, vertex_scalar t g x hxy f p c hf hp u i hi]
  let odd := CycleQ2WeightedVertexOrientation.vertexOdd i
  have sign_map (z : deRhamModule K A 3) :
      deRhamMap g 3 (signed odd z) = signed odd (deRhamMap g 3 z) := by
    cases odd <;> simp [signed]
  rw [sign_map]
  erw [chartForm_map K g w x (i.succAbove 0) [i.succAbove 1, i.succAbove 2, i.succAbove 3]]
  rw [hxy, chart_factor, signed_scale (A := A) odd _
    (chartForm K w x (i.succAbove 0) [i.succAbove 1, i.succAbove 2, i.succAbove 3])]
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,smul_smul]
  congr 1
  have cancel (v : A) : algebraMap K A c * s i * v * (s (i.succAbove 0) *
      (s (i.succAbove 1) * (s (i.succAbove 2) * s (i.succAbove 3)))) = v := by
    linear_combination (norm := ring) v * det
  exact cancel _


include hf hp hxy in
private theorem edge_scalar (i j : I)
    (hi : u i * aeval x (pderiv i f) = 1) (hj : u j * aeval x (pderiv j f) = 1) :
    g (edgeNumerator x u f p i j) = algebraMap K A c * edgeNumerator x u f p i j := by
  let s := fun a => algebraMap K A (t a)
  let v : MvPolynomial I K →ₐ[K] A := aeval x
  let b := algebraMap K A c
  obtain ⟨h0,hiP,_,hijF,_⟩ := coefficients t g x hxy f p c hf hp i j
  have hjP := (coefficients t g x hxy f p c hf hp j j).2.1
  have hiiF := (coefficients t g x hxy f p c hf hp i i).2.2.2.1
  have hjjF := (coefficients t g x hxy f p c hf hp j j).2.2.2.1
  have ui := mapped_inverse g t x hxy f hf i (u i) hi
  have uj := mapped_inverse g t x hxy f hf j (u j) hj
  unfold edgeNumerator
  simp only [map_add,map_sub,map_mul,map_pow,ui,uj,h0]
  calc
    _ = u i * (s i * g (v (pderiv i p))) -
        b * v p * u i ^ 2 * (s i * s i * g (v (pderiv i (pderiv i f)))) +
        (u j * (s j * g (v (pderiv j p))) -
        b * v p * u j ^ 2 * (s j * s j * g (v (pderiv j (pderiv j f))))) -
        b * v p * u i * u j * (s i * s j * g (v (pderiv i (pderiv j f)))) := by
          dsimp only [s,v,b]; ring
    _ = _ := by
      dsimp only [s,v,b]
      rw [hiP,hjP,hiiF,hjjF,hijF]
      ring

include hf hp hd hxy in
theorem edge_fixed (i j : I) (hi : u i * aeval x (pderiv i f) = 1)
    (hj : u j * aeval x (pderiv j f) = 1) :
    deRhamMap g 2 (weightedEdge K x u f p i j) = weightedEdge K x u f p i j := by
  unfold weightedEdge
  rw [CycleQ2WeightedCechEdges.edgeForm_map, edge_scalar t g x hxy f p c hf hp u i j hi hj,
    hxy, ← edge_equivariant t _ x u (edgeNumerator x u f p i j) c hd i j]
  simp only [CycleQ2WeightedCechEdges.edgeForm, Function.comp_apply,
    mapped_inverse g t x hxy f hf i _ hi, mapped_inverse g t x hxy f hf j _ hj]

private theorem triple_bijective : ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k →
    Function.Bijective (tripleOrder i j k) := by decide

include hf hp hd hxy in
theorem triangle_fixed (w : I → ℕ) (i j k : I) (hi : u i * aeval x (pderiv i f) = 1)
    (hj : u j * aeval x (pderiv j f) = 1) (hk : u k * aeval x (pderiv k f) = 1) :
    deRhamMap g 1 (triangleForm K w x u (aeval x p) i j k) =
      triangleForm K w x u (aeval x p) i j k := by
  by_cases hij : i = j
  · subst j; rw [(triangleForm_repeat _ _ _ _ _ _ _).1,map_zero]
  by_cases hik : i = k
  · subst k; rw [(triangleForm_repeat _ _ _ _ _ _ _).2.1,map_zero]
  by_cases hjk : j = k
  · subst k; rw [(triangleForm_repeat _ _ _ _ _ _ _).2.2,map_zero]
  let s := fun a => algebraMap K A (t a)
  let e := Equiv.ofBijective _ (triple_bijective i j k hij hik hjk)
  have det := congrArg (algebraMap K A) hd
  rw [map_mul,map_prod,map_one,← e.prod_comp s] at det
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one] at det
  let m := tripleOrder i j k 3
  let n := tripleOrder i j k 4
  change algebraMap K A c * (s i * (s j * (s k * (s m * s n)))) = 1 at det
  rw [triangleForm_map, triangleForm_on_order _ _ _ _ _ _ _ _ hij hik hjk,
    triangleForm_on_order _ _ x _ _ _ _ _ hij hik hjk, hxy, chart_factor]
  have sign_neg (b : Bool) (a : A) (v : deRhamModule K A 1) :
      signed b (-(a • v)) = a • signed b (-v) := by
    rw [← smul_neg a v, signed_scale (A := A) b a (-v)]
  erw [sign_neg (tripleOdd i j k) _ (chartForm K w x m [n])]
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    smul_smul,Function.comp_apply, (coefficients t g x hxy f p c hf hp i j).1,
    mapped_inverse g t x hxy f hf i _ hi, mapped_inverse g t x hxy f hf j _ hj,
    mapped_inverse g t x hxy f hf k _ hk]
  congr 1
  change algebraMap K A c * aeval x p * (s i * u i) * (s j * u j) * (s k * u k) * (s m * s n) = _
  linear_combination (norm := ring) (aeval x p * u i * u j * u k) * det



end CycleQ2TriplePoleDiagonal

namespace CycleQ2TriplePoleAtlas.Atlas
open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham MvPolynomial
open CycleQ2DiagonalResidue (diagonal moved)
open CycleQ2InvariantResidueSections (inter_maps)
open CycleQ2TriplePoleDiagonal (vertex_fixed edge_fixed triangle_fixed)
variable {K : Type} [Field K] {T : Scheme} [T.IsSeparated]
    {s : T ⟶ Spec (CommRingCat.of K)} {V : FinAffineCover T} {F : MvPolynomial (Fin 5) K}
    (D : Atlas s V F) (hf : F.IsWeightedHomogeneous CycleQ2DoublePoleWeights.sexticWeight 6)
    (p : MvPolynomial (Fin 5) K) (hp : p.IsWeightedHomogeneous CycleQ2DoublePoleWeights.sexticWeight 12)

/-- The full class, including its triangle row, is fixed when the diagonal
character of the numerator cancels the coordinate determinant on each chart. -/
theorem residueClass_fixed (g : T ⟶ T) (hg : g ≫ s = s) (hs : ∀ i, V.open_ i ≤ g ⁻¹ᵁ V.open_ i)
    (t : Fin 4 → Fin 5 → K) (c : K)
    (hx : ∀ a W (ha : W ≤ D.chartOpen a) (hW : W ≤ g ⁻¹ᵁ W),
      secPullback hg hW ∘ D.x a W ha = moved (t a) (D.x a W ha))
    (hF : ∀ a, diagonal (t a) F = F) (hP : ∀ a, diagonal (t a) p = C c * p)
    (hd : ∀ a, c * ∏ j, t a j = 1) :
    H_dR_pullback hg ⟨V⟩ ⟨V⟩ 3 (D.residueClass hf p hp) = D.residueClass hf p hp := by
  let z := CycleQ2TriplePoleCech.cochain s V (D.vertices p) (D.edges p) (D.triangles p)
  have fixed : (pullbackChainMap hg V V id hs).f 3 z = z := by
    funext d q h α
    have deg : d + q = 3 := h.down
    have cases : (d = 0 ∧ q = 3) ∨ (d = 1 ∧ q = 2) ∨ (d = 2 ∧ q = 1) ∨ (d = 3 ∧ q = 0) := by omega
    rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · change deRhamMap _ 0 (0 + 0 + 0) = 0 + 0 + 0
      simp
    · change deRhamMap _ 1 (0 + 0 + D.triangles p α) = 0 + 0 + D.triangles p α
      simp only [zero_add]
      let a := D.chart (α 0)
      let ha := (opensInter_le V.open_ α 0).trans (D.le_chart (α 0))
      let hW := inter_maps V g hs α
      exact triangle_fixed (t a) (secPullback hg hW) _ (hx a _ ha hW) F p c (hF a) (hP a) (hd a)
        _ _ _ _ _ (D.inverse _ a _ ha (opensInter_le _ α 0))
        (D.inverse _ a _ ha (opensInter_le _ α 1)) (D.inverse _ a _ ha (opensInter_le _ α 2))
    · change deRhamMap _ 2 (0 + D.edges p α + 0) = 0 + D.edges p α + 0
      simp only [zero_add,add_zero]
      let a := D.chart (α 0)
      let ha := (opensInter_le V.open_ α 0).trans (D.le_chart (α 0))
      let hW := inter_maps V g hs α
      exact edge_fixed (t a) (secPullback hg hW) _ (hx a _ ha hW) F p c (hF a) (hP a) (hd a)
        _ _ _ (D.inverse _ a _ ha (opensInter_le _ α 0)) (D.inverse _ a _ ha (opensInter_le _ α 1))
    · change deRhamMap _ 3 (D.vertices p α + 0 + 0) = D.vertices p α + 0 + 0
      simp only [add_zero]
      let a := D.chart (α 0)
      let ha := (opensInter_le V.open_ α 0).trans (D.le_chart (α 0))
      let hW := inter_maps V g hs α
      exact vertex_fixed (t a) (secPullback hg hW) _ (hx a _ ha hW) F p c (hF a) (hP a) (hd a)
        _ _ _ (D.inverse _ a _ ha (opensInter_le _ α 0))
  rw [H_dR_pullback_eq_pullbackChainMap hg ⟨V⟩ ⟨V⟩ V V id hs]
  simp only [residueClass, CycleQ2TriplePoleCech.globalClass, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  congr 1
  have eqClass {a b : (cechDeRhamComplex s V).obj 3}
      (ha : (cechDeRhamComplex s V).d 3 a = 0) (hb : (cechDeRhamComplex s V).d 3 b = 0)
      (h : a = b) : (cechDeRhamComplex s V).mkH 3 a ha = (cechDeRhamComplex s V).mkH 3 b hb := by
    subst b
    rfl
  exact eqClass _ _ fixed

end CycleQ2TriplePoleAtlas.Atlas
end

#print axioms CycleQ2TriplePoleAtlas.Atlas.residueClass_fixed

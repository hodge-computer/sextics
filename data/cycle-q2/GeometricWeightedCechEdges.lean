import Proposal.GeometricDoublePoleWeights
import Proposal.GeometricWeightedHorizontalFace
import Proposal.GeometricWeightedEdgeOrientation

/-! # The Čech coboundary of the oriented homogeneous double-pole edges -/

noncomputable section

namespace CycleQ2WeightedCechEdges
namespace OverRing

open MvPolynomial HodgeComputer.CechDeRham CycleQ2WeightedHorizontal
open CycleQ2WeightedEdgeOrientation (edge signed)

variable (k : Type) {A : Type} [CommRing k] [CommRing A] [Algebra k A]

/-- The Euler contraction on an ordered triple of complementary coordinates. -/
def bracket (w : Fin 5 → ℕ) (x : Fin 5 → A) (a b c : Fin 5) : deRhamModule k A 2 :=
  chartForm k w x a [b,c]

/-- The two-form on an ordered pair of normal patches, in homogeneous coordinates. -/
def edgeForm (w : Fin 5 → ℕ) (x u : Fin 5 → A) (p : A) (i j : Fin 5) :
    deRhamModule k A 2 :=
  (p * u i * u j) • edge (bracket k w x) i j

@[simp] theorem edgeForm_self (w : Fin 5 → ℕ) (x u : Fin 5 → A) (p : A) (i : Fin 5) :
    edgeForm k w x u p i i = 0 := by simp [edgeForm]

theorem edgeForm_swap (w : Fin 5 → ℕ) (x u : Fin 5 → A) (p : A) (i j : Fin 5) :
    edgeForm k w x u p i j = -edgeForm k w x u p j i := by
  rw [edgeForm, edgeForm, CycleQ2WeightedEdgeOrientation.edge_swap _ i j, smul_neg,
    mul_right_comm p (u i) (u j)]

/-- The Čech differential of the normal-pair correction vanishes on every
ordered triple, including overlaps with repeated normals. -/
theorem coboundary (w : Fin 5 → ℕ) {d : ℕ}
    (φ : MvPolynomial (Fin 5) k →ₐ[k] A) (f p : MvPolynomial (Fin 5) k)
    (hw : f.IsWeightedHomogeneous w d) (hf : φ f = 0) (u : Fin 5 → A) (i j m : Fin 5)
    (hi : u i * φ (pderiv i f) = 1) (hj : u j * φ (pderiv j f) = 1)
    (hm : u m * φ (pderiv m f) = 1) :
    let x := fun n => φ (X n)
    edgeForm k w x u (φ p) j m - edgeForm k w x u (φ p) i m +
      edgeForm k w x u (φ p) i j = 0 := by
  dsimp only
  by_cases hij : i = j
  · subst j; simp
  by_cases hjm : j = m
  · subst m; simp
  by_cases him : i = m
  · subst m
    rw [edgeForm_self, sub_zero, edgeForm_swap _ _ _ _ _ j i, neg_add_cancel]
  let x := fun n => φ (X n)
  let H := bracket k w x
  obtain ⟨e, a, h₀, h₁, h₂, q₀, q₁, q₂⟩ := CycleQ2WeightedEdgeOrientation.triangle H
    (fun a b c => (edge_swap k w x a b c).1) (fun a b c => (edge_swap k w x a b c).2)
    i j m hij him hjm
  have ht := polynomial_triangle w e φ f p hw hf (u i) (u j) (u m)
    (by simpa only [h₀] using hi) (by simpa only [h₁] using hj) (by simpa only [h₂] using hm)
  change (φ p * u j * u m) • H (e 0) (e 3) (e 4) + (φ p * u i * u m) • H (e 1) (e 3) (e 4) +
    (φ p * u i * u j) • H (e 2) (e 3) (e 4) = 0 at ht
  rw [h₀, h₁, h₂] at ht
  change (φ p * u j * u m) • edge H j m - (φ p * u i * u m) • edge H i m +
    (φ p * u i * u j) • edge H i j = 0
  have hneg := congrArg (fun z : deRhamModule k A 2 => (φ p * u i * u m) • z) q₁
  simp only [smul_neg] at hneg
  rw [sub_eq_add_neg, q₀, hneg, q₂]
  cases a with
  | false => exact ht
  | true =>
    simp only [signed, ite_true, smul_neg]
    rw [← neg_add, ← neg_add, ht, neg_zero]

/-- Each vertex may choose its own inverse on the intersection. Uniqueness of
inverses identifies these choices even when two vertices use the same normal. -/
theorem coboundary_of_inverses (w : Fin 5 → ℕ) {d : ℕ}
    (φ : MvPolynomial (Fin 5) k →ₐ[k] A) (f p : MvPolynomial (Fin 5) k)
    (hw : f.IsWeightedHomogeneous w d) (hf : φ f = 0) (i j m : Fin 5) (a b c : A)
    (hi : a * φ (pderiv i f) = 1) (hj : b * φ (pderiv j f) = 1)
    (hm : c * φ (pderiv m f) = 1) :
    let H := bracket k w (fun n => φ (X n))
    (φ p * b * c) • edge H j m - (φ p * a * c) • edge H i m +
      (φ p * a * b) • edge H i j = 0 := by
  let u := fun t => Ring.inverse (φ (pderiv t f))
  have inv (t : Fin 5) (v : A) (hv : v * φ (pderiv t f) = 1) : u t = v := by
    have hu := isUnit_iff_exists_inv'.mpr ⟨v, hv⟩
    exact (one_mul (u t)).symm.trans
      ((congrArg (fun z => z * u t) hv.symm).trans (Ring.mul_inverse_cancel_right _ _ hu))
  have e := coboundary k w φ f p hw hf u i j m
    (by rwa [inv i a hi]) (by rwa [inv j b hj]) (by rwa [inv m c hm])
  simpa only [edgeForm, inv i a hi, inv j b hj, inv m c hm] using e

/-- The oriented normal-pair form commutes with every restriction of coordinates. -/
theorem edgeForm_map {B : Type} [CommRing B] [Algebra k B] (g : A →ₐ[k] B)
    (w : Fin 5 → ℕ) (x u : Fin 5 → A) (p : A) (i j : Fin 5) :
    deRhamMap g 2 (edgeForm k w x u p i j) = edgeForm k w (g ∘ x) (g ∘ u) (g p) i j := by
  have semilin (r : A) (ω : deRhamModule k A 2) :
      deRhamMap g 2 (r • ω) = g r • deRhamMap g 2 ω := by
    apply Subtype.ext
    change deRhamAlgMap g (r • ω.val) = g r • deRhamAlgMap g ω.val
    rw [Algebra.smul_def, map_mul, deRhamAlgMap_algebraMap, ← Algebra.smul_def]
  rw [edgeForm, edgeForm, semilin, map_mul, map_mul]
  congr 1
  change (deRhamMap g 2).toAddMonoidHom (edge _ i j) = _
  rw [CycleQ2WeightedEdgeOrientation.map_edge]
  congr 1
  funext a b c
  exact chartForm_map k g w x a [b,c]

open CycleQ2DoublePoleWeights
open CycleQ2WeightedEdgeOrientation (complement edgeOdd)

private theorem complement_weight : ∀ i j : Fin 5, i ≠ j →
    let v := complement i j
    ([v 0,v 1,v 2].map sexticWeight).sum = 6 - sexticWeight i - sexticWeight j := by decide

/-- The signed sextic edge on a fixed normal pair is independent of the
chosen projective coordinates, including the derivative of the changing frame. -/
theorem edgeForm_rescale (z : Aˣ) (x u : Fin 5 → A) (p : MvPolynomial (Fin 5) k)
    (hp : p.IsWeightedHomogeneous sexticWeight 6) (i j : Fin 5) :
    edgeForm k sexticWeight (scale sexticWeight (z : A) x)
      (fun m => scaleInverse z (6 - sexticWeight m) (u m))
      (aeval (scale sexticWeight (z : A) x) p) i j =
      edgeForm k sexticWeight x u (aeval x p) i j := by
  by_cases hij : i = j
  · subst j; simp
  let v := complement i j
  have hwt : ∀ i j : Fin 5, sexticWeight i + sexticWeight j ≤ 6 := by decide
  have h := edge_invariant (u := z) (x := x) p hp i j (hwt i j) (u i) (u j) (v 0) [v 1,v 2]
    (complement_weight i j hij)
  simp only [edgeForm, edge, hij, ↓reduceIte]
  change _ • signed (edgeOdd i j) (chartForm k _ _ (v 0) [v 1,v 2]) =
    _ • signed (edgeOdd i j) (chartForm k _ _ (v 0) [v 1,v 2])
  cases edgeOdd i j with
  | false => exact h
  | true => simpa only [signed, ite_true, smul_neg] using congrArg Neg.neg h

/-- Restricting a normal inverse and changing projective frame gives the
inverse determined by the target chart's normal. -/
theorem gradientInverse_changeFrame {B : Type} [CommRing B] [Algebra k B]
    (g : A →ₐ[k] B) (z : Bˣ) (x : Fin 5 → A) (y : Fin 5 → B)
    (hxy : g ∘ x = scale sexticWeight (z : B) y) (f : MvPolynomial (Fin 5) k)
    (hf : f.IsWeightedHomogeneous sexticWeight 6) (i : Fin 5) (a : A) (b : B)
    (ha : a * aeval x (pderiv i f) = 1) (hb : b * aeval y (pderiv i f) = 1) :
    g a = scaleInverse z (6 - sexticWeight i) b := by
  have hw : ∀ i : Fin 5, sexticWeight i ≤ 6 := by decide
  have h₁ := congrArg g ha
  rw [map_mul, map_one, comp_aeval_apply] at h₁
  change g a * aeval (g ∘ x) (pderiv i f) = 1 at h₁
  rw [hxy] at h₁
  have h₂ := scaleInverse_spec sexticWeight z y f hf i (hw i) b hb
  calc
    _ = g a * 1 := (mul_one _).symm
    _ = g a * (_ * _) := congrArg (g a * ·) h₂.symm
    _ = _ := by rw [mul_left_comm, h₁, mul_one]

/-- The signed edge calculated on a larger chart, restricted into the ring of
a smaller overlap, is its signed edge in the smaller chart's projective frame. -/
theorem edgeForm_changeFrame {B : Type} [CommRing B] [Algebra k B]
    (g : A →ₐ[k] B) (z : Bˣ) (x u : Fin 5 → A) (y v : Fin 5 → B)
    (hxy : g ∘ x = scale sexticWeight (z : B) y) (f p : MvPolynomial (Fin 5) k)
    (hf : f.IsWeightedHomogeneous sexticWeight 6) (hp : p.IsWeightedHomogeneous sexticWeight 6)
    (i j : Fin 5) (hi : u i * aeval x (pderiv i f) = 1) (hj : u j * aeval x (pderiv j f) = 1)
    (hi' : v i * aeval y (pderiv i f) = 1) (hj' : v j * aeval y (pderiv j f) = 1) :
    deRhamMap g 2 (edgeForm k sexticWeight x u (aeval x p) i j) =
      edgeForm k sexticWeight y v (aeval y p) i j := by
  have equ (m : Fin 5) (h : u m * aeval x (pderiv m f) = 1)
      (h' : v m * aeval y (pderiv m f) = 1) :=
    gradientInverse_changeFrame k g z x y hxy f hf m (u m) (v m) h h'
  rw [edgeForm_map, comp_aeval_apply]
  change edgeForm k sexticWeight (g ∘ x) (g ∘ u) (aeval (g ∘ x) p) i j = _
  rw [hxy, ← edgeForm_rescale k z y v p hp i j]
  simp only [edgeForm, Function.comp_apply, equ i hi hi', equ j hj hj']

end OverRing

open MvPolynomial HodgeComputer.CechDeRham CycleQ2WeightedHorizontal
open CycleQ2WeightedEdgeOrientation (edge signed)

variable (k : Type) {A : Type} [Field k] [CommRing A] [Algebra k A]

/-- The Euler contraction on an ordered triple of complementary coordinates. -/
def bracket (w : Fin 5 → ℕ) (x : Fin 5 → A) (a b c : Fin 5) : deRhamModule k A 2 :=
  chartForm k w x a [b,c]

/-- The two-form on an ordered pair of normal patches, in homogeneous coordinates. -/
def edgeForm (w : Fin 5 → ℕ) (x u : Fin 5 → A) (p : A) (i j : Fin 5) :
    deRhamModule k A 2 :=
  (p * u i * u j) • edge (bracket k w x) i j

@[simp] theorem edgeForm_self (w : Fin 5 → ℕ) (x u : Fin 5 → A) (p : A) (i : Fin 5) :
    edgeForm k w x u p i i = 0 :=
  OverRing.edgeForm_self k w x u p i

theorem edgeForm_swap (w : Fin 5 → ℕ) (x u : Fin 5 → A) (p : A) (i j : Fin 5) :
    edgeForm k w x u p i j = -edgeForm k w x u p j i :=
  OverRing.edgeForm_swap k w x u p i j

theorem coboundary (w : Fin 5 → ℕ) {d : ℕ}
    (φ : MvPolynomial (Fin 5) k →ₐ[k] A) (f p : MvPolynomial (Fin 5) k)
    (hw : f.IsWeightedHomogeneous w d) (hf : φ f = 0) (u : Fin 5 → A) (i j m : Fin 5)
    (hi : u i * φ (pderiv i f) = 1) (hj : u j * φ (pderiv j f) = 1)
    (hm : u m * φ (pderiv m f) = 1) :
    let x := fun n => φ (X n)
    edgeForm k w x u (φ p) j m - edgeForm k w x u (φ p) i m +
      edgeForm k w x u (φ p) i j = 0 :=
  OverRing.coboundary k w φ f p hw hf u i j m hi hj hm

theorem coboundary_of_inverses (w : Fin 5 → ℕ) {d : ℕ}
    (φ : MvPolynomial (Fin 5) k →ₐ[k] A) (f p : MvPolynomial (Fin 5) k)
    (hw : f.IsWeightedHomogeneous w d) (hf : φ f = 0) (i j m : Fin 5) (a b c : A)
    (hi : a * φ (pderiv i f) = 1) (hj : b * φ (pderiv j f) = 1)
    (hm : c * φ (pderiv m f) = 1) :
    let H := bracket k w (fun n => φ (X n))
    (φ p * b * c) • edge H j m - (φ p * a * c) • edge H i m +
      (φ p * a * b) • edge H i j = 0 :=
  OverRing.coboundary_of_inverses k w φ f p hw hf i j m a b c hi hj hm

theorem edgeForm_map {B : Type} [CommRing B] [Algebra k B] (g : A →ₐ[k] B)
    (w : Fin 5 → ℕ) (x u : Fin 5 → A) (p : A) (i j : Fin 5) :
    deRhamMap g 2 (edgeForm k w x u p i j) = edgeForm k w (g ∘ x) (g ∘ u) (g p) i j :=
  OverRing.edgeForm_map k g w x u p i j

open CycleQ2DoublePoleWeights
open CycleQ2WeightedEdgeOrientation (complement edgeOdd)

theorem edgeForm_rescale (z : Aˣ) (x u : Fin 5 → A) (p : MvPolynomial (Fin 5) k)
    (hp : p.IsWeightedHomogeneous sexticWeight 6) (i j : Fin 5) :
    edgeForm k sexticWeight (scale sexticWeight (z : A) x)
      (fun m => scaleInverse z (6 - sexticWeight m) (u m))
      (aeval (scale sexticWeight (z : A) x) p) i j =
      edgeForm k sexticWeight x u (aeval x p) i j :=
  OverRing.edgeForm_rescale k z x u p hp i j

theorem gradientInverse_changeFrame {B : Type} [CommRing B] [Algebra k B]
    (g : A →ₐ[k] B) (z : Bˣ) (x : Fin 5 → A) (y : Fin 5 → B)
    (hxy : g ∘ x = scale sexticWeight (z : B) y) (f : MvPolynomial (Fin 5) k)
    (hf : f.IsWeightedHomogeneous sexticWeight 6) (i : Fin 5) (a : A) (b : B)
    (ha : a * aeval x (pderiv i f) = 1) (hb : b * aeval y (pderiv i f) = 1) :
    g a = scaleInverse z (6 - sexticWeight i) b :=
  OverRing.gradientInverse_changeFrame k g z x y hxy f hf i a b ha hb

theorem edgeForm_changeFrame {B : Type} [CommRing B] [Algebra k B]
    (g : A →ₐ[k] B) (z : Bˣ) (x u : Fin 5 → A) (y v : Fin 5 → B)
    (hxy : g ∘ x = scale sexticWeight (z : B) y) (f p : MvPolynomial (Fin 5) k)
    (hf : f.IsWeightedHomogeneous sexticWeight 6) (hp : p.IsWeightedHomogeneous sexticWeight 6)
    (i j : Fin 5) (hi : u i * aeval x (pderiv i f) = 1) (hj : u j * aeval x (pderiv j f) = 1)
    (hi' : v i * aeval y (pderiv i f) = 1) (hj' : v j * aeval y (pderiv j f) = 1) :
    deRhamMap g 2 (edgeForm k sexticWeight x u (aeval x p) i j) =
      edgeForm k sexticWeight y v (aeval y p) i j :=
  OverRing.edgeForm_changeFrame k g z x u y v hxy f p hf hp i j hi hj hi' hj'

end CycleQ2WeightedCechEdges

#print axioms CycleQ2WeightedCechEdges.coboundary

#print axioms CycleQ2WeightedCechEdges.coboundary_of_inverses

#print axioms CycleQ2WeightedCechEdges.edgeForm_map
#print axioms CycleQ2WeightedCechEdges.edgeForm_rescale

#print axioms CycleQ2WeightedCechEdges.edgeForm_changeFrame

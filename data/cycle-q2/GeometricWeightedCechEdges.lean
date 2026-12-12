import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic
import Proposal.GeometricWeightedHorizontal
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.Kaehler.Polynomial
import Proposal.GeometricDoublePoleWeights

/-!
# Orientation and change of frame for the weighted Čech edges

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

/-! # Compatible orientations of the three normal-pair residues -/

section

namespace CycleQ2WeightedEdgeOrientation

abbrev I := Fin 5

def signed {M : Type*} [Neg M] (odd : Bool) (x : M) : M :=
  if odd then -x else x

private theorem signed_xor {M : Type*} [AddCommGroup M] (a b : Bool) (x : M) :
    signed (a ^^ b) x = signed a (signed b x) := by
  cases a <;> cases b <;> simp [signed]

private theorem neg_signed_not {M : Type*} [AddCommGroup M] (a : Bool) (x : M) :
    - signed (!a) x = signed a x := by
  cases a <;> simp [signed]

/-- Sort three labels while retaining the parity of the reordering. -/
private def sortTriple (a b c : I) : Bool × (Fin 3 → I) :=
  if a < b then
    if b < c then (false, ![a,b,c])
    else if a < c then (true, ![a,c,b]) else (false, ![c,a,b])
  else
    if a < c then (true, ![b,a,c])
    else if b < c then (false, ![b,c,a]) else (true, ![c,b,a])

private def applyTriple {M : Type*} (H : I → I → I → M) (v : Fin 3 → I) : M :=
  H (v 0) (v 1) (v 2)

private theorem sortTriple_spec {M : Type*} [AddCommGroup M] (H : I → I → I → M)
    (s₁ : ∀ a b c, H a b c = -H b a c) (s₂ : ∀ a b c, H a b c = -H a c b) (a b c : I) :
    H a b c = signed (sortTriple a b c).1 (applyTriple H (sortTriple a b c).2) := by
  unfold sortTriple
  split
  · split
    · rfl
    · split
      · exact s₂ _ _ _
      · change H a b c = H c a b
        rw [s₂ a b c, s₁ a c b, neg_neg]
  · split
    · exact s₁ _ _ _
    · split
      · change H a b c = H b c a
        rw [s₁ a b c, s₂ b a c, neg_neg]
      · change H a b c = -H c b a
        rw [s₁ a b c, s₂ b a c, s₁ b c a, neg_neg]

/-- The complement of the two normals, in ascending order. -/
def complement (a b : I) : Fin 3 → I :=
  fun i => (((List.finRange 5).erase a).erase b).getD i.val 0

/-- Parity of the two oriented deletions from the five-coordinate volume. -/
def edgeOdd (a b : I) : Bool :=
  (a.val + b.val + (if a < b then 1 else 0)) % 2 == 1

def edge {M : Type*} [AddCommGroup M] (H : I → I → I → M) (a b : I) : M :=
  if a = b then 0 else signed (edgeOdd a b) (applyTriple H (complement a b))

@[simp] theorem edge_self {M : Type*} [AddCommGroup M] (H : I → I → I → M) (i : I) :
    edge H i i = 0 := by simp [edge]

@[simp] theorem map_edge {M N : Type*} [AddCommGroup M] [AddCommGroup N] (g : M →+ N)
    (H : I → I → I → M) (i j : I) :
    g (edge H i j) = edge (fun a b c => g (H a b c)) i j := by
  by_cases h : i = j
  · subst j; simp
  · cases hs : edgeOdd i j <;> simp [edge, h, hs, signed, applyTriple]

private theorem reverse_table : ∀ i j : I, i ≠ j →
    edgeOdd j i = !(edgeOdd i j) ∧ complement j i = complement i j := by decide

theorem edge_swap {M : Type*} [AddCommGroup M] (H : I → I → I → M) (i j : I) :
    edge H i j = -edge H j i := by
  by_cases h : i = j
  · subst j; simp
  obtain ⟨hs,hc⟩ := reverse_table i j h
  simp only [edge, ite_eq_right h, ite_eq_right (Ne.symm h), hs, hc, neg_signed_not]

private def order (i j k : I) : Fin 5 → I :=
  let rest := (((List.finRange 5).erase i).erase j).erase k
  ![i,j,k,rest.getD 0 0,rest.getD 1 0]

private def triangleOdd (i j k : I) :=
  edgeOdd j k ^^ (sortTriple i (order i j k 3) (order i j k 4)).1

private def edgeData (i j : I) : Bool × (Fin 3 → I) := (edgeOdd i j, complement i j)

private theorem table : ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k →
    let e := order i j k
    let a := triangleOdd i j k
    let x := sortTriple i (e 3) (e 4)
    let y := sortTriple j (e 3) (e 4)
    let z := sortTriple k (e 3) (e 4)
    Function.Bijective e ∧
    edgeData j k = (a ^^ x.1, x.2) ∧
    edgeData i k = (!(a ^^ y.1), y.2) ∧
    edgeData i j = (a ^^ z.1, z.2) := by decide

/-- The three displayed gradient indices followed by their increasing complement. -/
def tripleOrder (i j k : I) : Fin 5 → I := order i j k

/-- The common parity of the three oriented edges in the ordered gradient coordinates. -/
def tripleOdd (i j k : I) : Bool :=
  let inversions := (if j < i then 1 else 0) + (if k < i then 1 else 0) + (if k < j then 1 else 0)
  (i.val + j.val + k.val + inversions) % 2 == 0

private theorem tripleOdd_spec : ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k →
    tripleOdd i j k = triangleOdd i j k := by decide

/-- In the same order and parity used by the coordinate triple one-form, the
three oriented edges are Euler contractions with their respective remaining normals. -/
theorem triangle_on_order {M : Type*} [AddCommGroup M] (H : I → I → I → M)
    (s₁ : ∀ a b c, H a b c = -H b a c) (s₂ : ∀ a b c, H a b c = -H a c b)
    (i j k : I) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let e := tripleOrder i j k
    let a := tripleOdd i j k
    Function.Bijective e ∧
    edge H j k = signed a (H i (e 3) (e 4)) ∧
    -edge H i k = signed a (H j (e 3) (e 4)) ∧
    edge H i j = signed a (H k (e 3) (e 4)) := by
  dsimp only [tripleOrder]
  rw [tripleOdd_spec i j k hij hik hjk]
  obtain ⟨he,h₀,h₁,h₂⟩ := table i j k hij hik hjk
  refine ⟨he, ?_, ?_, ?_⟩
  all_goals unfold edge
  · simp only [ite_eq_right hjk]
    simp only [edgeData, Prod.mk.injEq] at h₀
    rw [h₀.1, h₀.2, signed_xor]
    exact congrArg (signed _) (sortTriple_spec H s₁ s₂ i _ _).symm
  · simp only [ite_eq_right hik]
    simp only [edgeData, Prod.mk.injEq] at h₁
    rw [h₁.1, h₁.2, neg_signed_not, signed_xor]
    exact congrArg (signed _) (sortTriple_spec H s₁ s₂ j _ _).symm
  · simp only [ite_eq_right hij]
    simp only [edgeData, Prod.mk.injEq] at h₂
    rw [h₂.1, h₂.2, signed_xor]
    exact congrArg (signed _) (sortTriple_spec H s₁ s₂ k _ _).symm

/-- All three oriented edges of a triangle use the same overall sign after ordering
the five coordinates as the three given normals followed by their complement. -/
theorem triangle {M : Type*} [AddCommGroup M] (H : I → I → I → M)
    (s₁ : ∀ a b c, H a b c = -H b a c) (s₂ : ∀ a b c, H a b c = -H a c b)
    (i j k : I) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ (e : Fin 5 ≃ I) (a : Bool), e 0 = i ∧ e 1 = j ∧ e 2 = k ∧
      edge H j k = signed a (H i (e 3) (e 4)) ∧
      -edge H i k = signed a (H j (e 3) (e 4)) ∧
      edge H i j = signed a (H k (e 3) (e 4)) := by
  obtain ⟨he,h₀,h₁,h₂⟩ := triangle_on_order H s₁ s₂ i j k hij hik hjk
  exact ⟨Equiv.ofBijective _ he, tripleOdd i j k, rfl, rfl, rfl, h₀, h₁, h₂⟩

end CycleQ2WeightedEdgeOrientation

end

/-! # The homogeneous face identity for double-pole residues -/

noncomputable section

namespace CycleQ2WeightedHorizontal

open MvPolynomial KaehlerDifferential HodgeComputer.CechDeRham

variable {k A I : Type} [CommRing k] [CommRing A] [Algebra k A] [Fintype I]

/-- Euler's identity and the conormal equation together kill the alternating
sum of the homogeneous edges over a fixed list of complementary indices. -/
theorem polynomial_conormal_sum (w : I → ℕ) {d : ℕ}
    (φ : MvPolynomial I k →ₐ[k] A) (f : MvPolynomial I k)
    (hw : f.IsWeightedHomogeneous w d) (hf : φ f = 0) (l : List I) :
    ∑ i, φ (pderiv i f) • chartForm k w (fun j => φ (X j)) i l = 0 := by
  classical
  let v := fun i => D k A (φ (X i))
  let a := fun i => (w i : A) * φ (X i)
  let b := fun i => φ (pderiv i f)
  have hd : ∑ i, b i • v i = 0 := by
    have e := (mvPolynomialBasis k I).sum_repr (D k _ f)
    simpa only [mvPolynomialBasis_repr_apply, mvPolynomialBasis_apply, map_sum,
      kaehlerMap_smul, kaehlerMap_D, hf, map_zero] using congrArg (kaehlerMap φ) e
  have he : ∑ i, b i * a i = 0 := by
    have e := congrArg φ hw.sum_weight_X_mul_pderiv
    simpa [b, a, hf, mul_comm, mul_left_comm, mul_assoc] using e
  apply Subtype.ext
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero]
  change ∑ i, b i • (a i • wedge v l - ExteriorAlgebra.ι A (v i) * horizontal a v l) = 0
  simp only [smul_sub, smul_smul, Finset.sum_sub_distrib, ← Finset.sum_smul, he, zero_smul,
    ← smul_mul_assoc, ← map_smul, ← Finset.sum_mul, ← map_sum, hd, map_zero, zero_mul, sub_zero]

omit [Fintype I] in
/-- Swapping adjacent entries of the three-index Euler contraction negates the edge form. -/
theorem edge_swap (k : Type*) [CommRing k] [Algebra k A] (w : I → ℕ) (x : I → A) (i j m : I) :
    chartForm k w x i [j,m] = -chartForm k w x j [i,m] ∧
    chartForm k w x i [j,m] = -chartForm k w x i [m,j] := by
  let v := fun a => ExteriorAlgebra.ι A (D k A (x a))
  have swap (a b : I) : v a * v b = -(v b * v a) :=
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap ..)
  have e (a b c : I) : (chartForm k w x a [b,c]).val =
      ((w a : A) * x a) • (v b * v c) - ((w b : A) * x b) • (v a * v c) +
      ((w c : A) * x c) • (v a * v b) := by
    simp [chartForm, horizontal, wedge, v, mul_sub]
    abel
  constructor <;> apply Subtype.ext <;> simp only [NegMemClass.coe_neg, e]
  · rw [swap i j, smul_neg]
    abel
  · rw [swap j m, smul_neg]
    abel

omit [Fintype I] in
/-- Repeating either of the two complementary indices makes the corresponding
homogeneous edge identically zero. -/
theorem chartForm_repeat (k : Type*) [CommRing k] [Algebra k A]
    (w : I → ℕ) (x : I → A) (i j : I) :
    chartForm k w x i [i,j] = 0 ∧ chartForm k w x j [i,j] = 0 := by
  constructor <;> apply Subtype.ext <;>
    simp only [chartForm, horizontal, wedge, mul_one, mul_zero, sub_zero,
      mul_sub, mul_smul_comm, ExteriorAlgebra.ι_sq_zero, smul_zero, ZeroMemClass.coe_zero]
  · abel
  · have swap := ExteriorAlgebra.ι_add_mul_swap (R := A) (D k A (x i)) (D k A (x j))
    rw [eq_neg_of_add_eq_zero_left swap, smul_neg]
    abel

/-- The homogeneous-coordinate triangle relation with all three inverse
normal factors, valid on every chart of the triple overlap. -/
theorem polynomial_triangle {d : ℕ} (w : I → ℕ) (e : Fin 5 ≃ I)
    (φ : MvPolynomial I k →ₐ[k] A) (f p : MvPolynomial I k)
    (hw : f.IsWeightedHomogeneous w d) (hf : φ f = 0) (u₀ u₁ u₂ : A)
    (h₀ : u₀ * φ (pderiv (e 0) f) = 1) (h₁ : u₁ * φ (pderiv (e 1) f) = 1)
    (h₂ : u₂ * φ (pderiv (e 2) f) = 1) :
    let H := fun i => chartForm k w (fun j => φ (X j)) (e i) [e 3,e 4]
    (φ p * u₁ * u₂) • H 0 + (φ p * u₀ * u₂) • H 1 + (φ p * u₀ * u₁) • H 2 = 0 := by
  let H := fun i => chartForm k w (fun j => φ (X j)) i [e 3,e 4]
  let b := fun i => φ (pderiv i f)
  have hs : ∑ i : Fin 5, b (e i) • H (e i) = 0 :=
    (e.sum_comp (fun i => b i • H i)).trans (polynomial_conormal_sum w φ f hw hf _)
  have hr := chartForm_repeat k w (fun j => φ (X j)) (e 3) (e 4)
  change H (e 3) = 0 ∧ H (e 4) = 0 at hr
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    Fin.reduceSucc, hr.1, hr.2, smul_zero] at hs
  have h := congrArg (fun q => (φ p * u₀ * u₁ * u₂) • q) hs
  simp only [smul_add, smul_smul, smul_zero] at h
  have simplify (t y z : A) (ht : z * y = 1) : t * z * y = t := by rw [mul_assoc,ht,mul_one]
  have r₀ : φ p * u₀ * u₁ * u₂ * b (e 0) = φ p * u₁ * u₂ := by
    rw [show φ p * u₀ * u₁ * u₂ = φ p * u₁ * u₂ * u₀ by ring]
    exact simplify _ _ _ h₀
  have r₁ : φ p * u₀ * u₁ * u₂ * b (e 1) = φ p * u₀ * u₂ := by
    rw [mul_right_comm (φ p * u₀) u₁ u₂]
    exact simplify _ _ _ h₁
  rw [r₀,r₁,simplify _ _ _ h₂,← add_assoc] at h
  exact h

/-- On the PR's coordinate chart `x₀ = 1`, omitting the `x₁` normal
gives its ordered spatial volume `dx₂ ∧ dx₃ ∧ dw`. -/
theorem first_chart_normal (y z t s : A) :
    chartForm k ![1,1,1,1,2] ![1,y,z,t,s] 0 [2,3,4] =
      exteriorPower.ιMulti A 3 (D k A ∘ ![z,t,s]) := by
  apply Subtype.ext
  change horizontal _ _ _ = ExteriorAlgebra.ιMulti A 3 _
  simp [horizontal, wedge, ExteriorAlgebra.ιMulti_apply, Function.comp_def, Matrix.vecTail]

end CycleQ2WeightedHorizontal

end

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

end

import Proposal.GeometricWeightedHorizontal
import HodgeComputer.Constructions.CechDeRham.Local
import Proposal.GeometricWeightedCechEdges
import Proposal.GeometricDoublePoleWeights
import Proposal.GeometricHomogeneousDoublePolePair

/-!
# Orientation of the weighted residue at a vertex

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

/-! # Alternation of the Euler-contracted chart form -/

noncomputable section

namespace CycleQ2WeightedFormSwaps

open CycleQ2WeightedHorizontal

variable {A M I : Type*} [CommRing A] [AddCommGroup M] [Module A M]

/-- Interchanging adjacent entries changes the sign of both the ordered wedge
and its Euler contraction, even with arbitrary preceding and following entries. -/
theorem adjacent (a : I → A) (v : I → M) (p : List I) (i j : I) (s : List I) :
    wedge (A := A) v (p ++ i :: j :: s) = -wedge v (p ++ j :: i :: s) ∧
      horizontal a v (p ++ i :: j :: s) = -horizontal a v (p ++ j :: i :: s) := by
  induction p with
  | nil =>
    have h : ExteriorAlgebra.ι A (v i) * ExteriorAlgebra.ι A (v j) =
        -(ExteriorAlgebra.ι A (v j) * ExteriorAlgebra.ι A (v i)) :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap ..)
    dsimp only [List.nil_append, wedge, horizontal]
    simp only [mul_sub, mul_smul_comm, ← mul_assoc, h, neg_mul]
    exact ⟨trivial, by abel⟩
  | cons t p ih =>
    simp only [List.cons_append, wedge, horizontal, ih.1, ih.2, mul_neg, smul_neg]
    exact ⟨trivial, by abel⟩

variable (k : Type*) [CommRing k] [Algebra k A] (w : I → ℕ) (x : I → A) (i j l m : I)

theorem swap₁ : chartForm k w x i [j, l, m] = -chartForm k w x j [i, l, m] := by
  exact Subtype.ext ((adjacent _ _ [] i j [l, m]).2)

theorem swap₂ : chartForm k w x i [j, l, m] = -chartForm k w x i [l, j, m] := by
  exact Subtype.ext ((adjacent _ _ [i] j l [m]).2)

theorem swap₃ : chartForm k w x i [j, l, m] = -chartForm k w x i [j, m, l] := by
  exact Subtype.ext ((adjacent _ _ [i, j] l m []).2)

end CycleQ2WeightedFormSwaps
end

/-! # The oriented double-pole residues at the five normal charts -/

noncomputable section
namespace CycleQ2WeightedVertexOrientation

open CycleQ2WeightedEdgeOrientation (I signed edgeOdd complement edge)

private def insertFirst (i a b c : I) : Bool × (Fin 4 → I) :=
  if i < a then (false, ![i,a,b,c])
  else if i < b then (true, ![a,i,b,c])
  else if i < c then (false, ![a,b,i,c])
  else (true, ![a,b,c,i])

private def applyFour {M : Type*} (H : I → I → I → I → M) (t : Fin 4 → I) :=
  H (t 0) (t 1) (t 2) (t 3)

private theorem insertFirst_spec {M : Type*} [AddCommGroup M] (H : I → I → I → I → M)
    (s₁ : ∀ i a b c, H i a b c = -H a i b c)
    (s₂ : ∀ i a b c, H i a b c = -H i b a c)
    (s₃ : ∀ i a b c, H i a b c = -H i a c b) (i a b c : I) :
    H i a b c = signed (insertFirst i a b c).1 (applyFour H (insertFirst i a b c).2) := by
  unfold insertFirst
  split
  · rfl
  · split
    · exact s₁ _ _ _ _
    · split
      · change H i a b c = H a b i c
        rw [s₁ i a b c, s₂ a i b c, neg_neg]
      · change H i a b c = -H a b c i
        rw [s₁ i a b c, s₂ a i b c, s₃ a b i c, neg_neg]

/-- Sign of the vertex residue for deletion of coordinate `i`. -/
def vertexOdd (i : I) : Bool := i.val % 2 == 0

private def order (i j : I) : Fin 5 → I :=
  ![i, j, complement i j 0, complement i j 1, complement i j 2]

private theorem table : ∀ i j : I, i ≠ j →
    let e := order i j
    let t := insertFirst i (e 2) (e 3) (e 4)
    let s := insertFirst j (e 2) (e 3) (e 4)
    Function.Bijective e ∧ t.2 = j.succAbove ∧ s.2 = i.succAbove ∧
    (edgeOdd i j ^^ t.1) = vertexOdd j ∧ (edgeOdd i j ^^ s.1) = !(vertexOdd i) := by decide

private theorem signed_signed {M : Type*} [AddCommGroup M] (a b : Bool) (x : M) :
    signed a (signed b x) = signed (a ^^ b) x := by
  cases a <;> cases b <;> simp [signed]

private theorem signed_not {M : Type*} [AddCommGroup M] (a : Bool) (x : M) :
    signed (!a) x = - signed a x := by cases a <;> simp [signed]

private theorem oriented_four {M : Type*} [AddCommGroup M] (H : I → I → I → I → M)
    (s₁ : ∀ i a b c, H i a b c = -H a i b c)
    (s₂ : ∀ i a b c, H i a b c = -H i b a c)
    (s₃ : ∀ i a b c, H i a b c = -H i a c b)
    (i j : I) (h : i ≠ j) :
    let e := order i j
    signed (edgeOdd i j) (H i (e 2) (e 3) (e 4)) = signed (vertexOdd j) (applyFour H j.succAbove) ∧
    signed (edgeOdd i j) (H j (e 2) (e 3) (e 4)) = - signed (vertexOdd i) (applyFour H i.succAbove) := by
  obtain ⟨-,ht,hs,ht',hs'⟩ := table i j h
  dsimp only
  constructor
  · rw [insertFirst_spec H s₁ s₂ s₃ i, signed_signed, ht, ht']
  · rw [insertFirst_spec H s₁ s₂ s₃ j, signed_signed, hs, hs', signed_not]

open HodgeComputer.CechDeRham MvPolynomial CycleQ2WeightedHorizontal
open CycleQ2WeightedCechEdges (edgeForm bracket)

variable (k : Type) {A : Type} [Field k] [CommRing A] [Algebra k A]

/-- Oriented three-form for the normal patch of a homogeneous double pole. -/
def vertexForm (w : I → ℕ) (x : I → A) (f p : MvPolynomial I k) (i : I) (a : A) :
    deRhamModule k A 3 :=
  CycleQ2DoublePoleWeights.vertex x f p i a • signed (vertexOdd i)
    (chartForm k w x (i.succAbove 0) [i.succAbove 1,i.succAbove 2,i.succAbove 3])

private theorem signed_smul {M : Type*} [AddCommGroup M] [Module A M]
    (b : Bool) (c : A) (t : M) : signed b (c • t) = c • signed b t := by
  cases b <;> simp [signed]

private theorem signed_add {M : Type*} [AddCommGroup M] (b : Bool) (s t : M) :
    signed b (s + t) = signed b s + signed b t := by
  cases b <;> simp [signed, add_comm]

/-- Scalar coefficients on the two normal charts and their common two-form
give the oriented coboundary as soon as the differential holds in homogeneous
coordinates ordered with these two normals first. -/
theorem pair_of_ordered_coefficients (w : I → ℕ) (x : I → A) (Q Vᵢ Vⱼ : A) (i j : I)
    (hdiag : i = j → Vᵢ = Vⱼ)
    (hpair : ∀ (e : Fin 5 ≃ I), e 0 = i → e 1 = j →
      deRhamDiff k A 2 (Q • chartForm k w x (e 2) [e 3,e 4]) =
        Vⱼ • chartForm k w x i [e 2,e 3,e 4] + Vᵢ • chartForm k w x j [e 2,e 3,e 4]) :
    deRhamDiff k A 2 (Q • edge (bracket k w x) i j) =
      Vⱼ • signed (vertexOdd j) (chartForm k w x (j.succAbove 0) [j.succAbove 1,j.succAbove 2,j.succAbove 3]) -
      Vᵢ • signed (vertexOdd i) (chartForm k w x (i.succAbove 0) [i.succAbove 1,i.succAbove 2,i.succAbove 3]) := by
  by_cases hij : i = j
  · subst j
    simp [hdiag rfl]
  let e := Equiv.ofBijective (order i j) (table i j hij).1
  let H : I → I → I → I → deRhamModule k A 3 := fun a b l m => chartForm k w x a [b,l,m]
  have h := hpair e rfl rfl
  change deRhamDiff k A 2 (Q • bracket k w x (e 2) (e 3) (e 4)) =
    Vⱼ • H i (e 2) (e 3) (e 4) + Vᵢ • H j (e 2) (e 3) (e 4) at h
  obtain ⟨h₀,h₁⟩ := oriented_four (M := deRhamModule k A 3) H (CycleQ2WeightedFormSwaps.swap₁ k w x)
    (CycleQ2WeightedFormSwaps.swap₂ k w x) (CycleQ2WeightedFormSwaps.swap₃ k w x) i j hij
  have hs := congrArg (signed (edgeOdd i j)) h
  rw [signed_add] at hs
  erw [signed_smul (edgeOdd i j) Vⱼ (H i (e 2) (e 3) (e 4)),
    signed_smul (edgeOdd i j) Vᵢ (H j (e 2) (e 3) (e 4)), h₀, h₁, smul_neg] at hs
  change deRhamDiff k A 2 (Q • edge (bracket k w x) i j) =
    Vⱼ • signed (vertexOdd j) (applyFour H j.succAbove) - Vᵢ • signed (vertexOdd i) (applyFour H i.succAbove)
  unfold edge
  rw [ite_eq_right hij, sub_eq_add_neg, ← hs]
  cases edgeOdd i j <;> simp [signed] <;> rfl

/-- The differential of the oriented edge is the difference of the two canonical
vertex representatives on an overlap of normal patches. -/
theorem pair (w : I → ℕ) (x u : I → A) (f p : MvPolynomial I k) {d : ℕ}
    (hF : f.IsWeightedHomogeneous w d) (hP : p.IsWeightedHomogeneous w d)
    (hw : ∑ n, w n = d) (hf : aeval x f = 0) (i j : I)
    (hi : u i * aeval x (pderiv i f) = 1) (hj : u j * aeval x (pderiv j f) = 1) :
    deRhamDiff k A 2 (edgeForm k w x u (aeval x p) i j) =
      vertexForm k w x f p j (u j) - vertexForm k w x f p i (u i) := by
  by_cases hij : i = j
  · subst j
    simp
  let e := Equiv.ofBijective (order i j) (table i j hij).1
  let c := fun n => CycleQ2DoublePoleWeights.vertex x f p n (u n)
  let H : I → I → I → I → deRhamModule k A 3 := fun a b l m => chartForm k w x a [b,l,m]
  have hweight := (e.sum_comp w).trans hw
  have he : w (e 0) + w (e 1) + w (e 2) + w (e 3) + w (e 4) = d := by
    simpa only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.reduceSucc, add_zero, add_assoc]
      using hweight
  have h := CycleQ2HomogeneousDoublePolePair.polynomial_pair e (aeval x) w f p hF hP he hf
    (u i) (u j) hi hj
  have hx : (fun n => (aeval (R := k) x) (X (e n))) = x ∘ e := by ext n; simp
  change deRhamDiff k A 2 ((aeval x p * u i * u j) • chartForm k (w ∘ e)
    (fun n => aeval (R := k) x (X (e n))) 2 [3,4]) =
    c j • chartForm k (w ∘ e) (fun n => aeval (R := k) x (X (e n))) 0 [2,3,4] +
    c i • chartForm k (w ∘ e) (fun n => aeval (R := k) x (X (e n))) 1 [2,3,4] at h
  rw [hx] at h
  change deRhamDiff k A 2 ((aeval x p * u i * u j) • bracket k w x (e 2) (e 3) (e 4)) =
    c j • H i (e 2) (e 3) (e 4) + c i • H j (e 2) (e 3) (e 4) at h
  obtain ⟨h₀,h₁⟩ := oriented_four (M := deRhamModule k A 3) H (CycleQ2WeightedFormSwaps.swap₁ k w x)
    (CycleQ2WeightedFormSwaps.swap₂ k w x) (CycleQ2WeightedFormSwaps.swap₃ k w x) i j hij
  have hs := congrArg (signed (edgeOdd i j)) h
  rw [signed_add] at hs
  erw [signed_smul (edgeOdd i j) (c j) (H i (e 2) (e 3) (e 4)),
    signed_smul (edgeOdd i j) (c i) (H j (e 2) (e 3) (e 4)), h₀, h₁, smul_neg] at hs
  change deRhamDiff k A 2 ((aeval x p * u i * u j) • edge (bracket k w x) i j) =
    c j • signed (vertexOdd j) (applyFour H j.succAbove) -
      c i • signed (vertexOdd i) (applyFour H i.succAbove)
  unfold edge
  rw [ite_eq_right hij]
  rw [sub_eq_add_neg, ← hs]
  cases edgeOdd i j <;> simp [signed] <;> rfl

/-- Two normal charts may choose their inverses independently. -/
theorem pair_of_inverses (w : I → ℕ) (x : I → A) (f p : MvPolynomial I k) {d : ℕ}
    (hF : f.IsWeightedHomogeneous w d) (hP : p.IsWeightedHomogeneous w d)
    (hw : ∑ n, w n = d) (hf : aeval x f = 0) (i j : I) (a b : A)
    (hi : a * aeval x (pderiv i f) = 1) (hj : b * aeval x (pderiv j f) = 1) :
    deRhamDiff k A 2 ((aeval x p * a * b) • edge (bracket k w x) i j) =
      vertexForm k w x f p j b - vertexForm k w x f p i a := by
  let u := fun n => Ring.inverse (aeval x (pderiv n f))
  have inv (n : I) (v : A) (hv : v * aeval x (pderiv n f) = 1) : u n = v := by
    have hu := isUnit_iff_exists_inv'.mpr ⟨v, hv⟩
    exact (one_mul (u n)).symm.trans
      ((congrArg (fun z => z * u n) hv.symm).trans (Ring.mul_inverse_cancel_right _ _ hu))
  have h := pair k w x u f p hF hP hw hf i j (by rwa [inv i a hi]) (by rwa [inv j b hj])
  simpa only [edgeForm, inv i a hi, inv j b hj] using h

/-- Restricting a vertex representative along an algebra map restricts its
coordinates and normal inverse. -/
theorem vertexForm_map {B : Type} [CommRing B] [Algebra k B] (φ : A →ₐ[k] B) (w : I → ℕ)
    (x : I → A) (f p : MvPolynomial I k) (i : I) (a : A) :
    deRhamMap φ 3 (vertexForm k w x f p i a) = vertexForm k w (φ ∘ x) f p i (φ a) := by
  unfold vertexForm CycleQ2DoublePoleWeights.vertex
  rw [deRhamMap_smul]
  cases vertexOdd i <;> simp only [signed, ite_true, ite_false, Bool.false_eq_true, map_neg,
    map_sub, map_mul, map_pow, comp_aeval_apply]
  all_goals
    erw [chartForm_map k φ w x (i.succAbove 0) [i.succAbove 1,i.succAbove 2,i.succAbove 3]]
    rfl

/-- Rescaling the weighted homogeneous frame on an overlap preserves its
oriented three-form when the normal inverse is rescaled in the new frame. -/
theorem vertexForm_rescale (w : I → ℕ) (v : Aˣ) (x : I → A) (f p : MvPolynomial I k) {d : ℕ}
    (hF : f.IsWeightedHomogeneous w d) (hP : p.IsWeightedHomogeneous w d) (i : I)
    (hi : 2 * w i ≤ d) (hwt : ∑ n, w n = d) (a : A) :
    vertexForm k w (CycleQ2DoublePoleWeights.scale w (v : A) x) f p i
      (CycleQ2DoublePoleWeights.scaleInverse v (d - w i) a) = vertexForm k w x f p i a := by
  have htotal := Fin.sum_univ_succAbove w i
  rw [hwt] at htotal
  have hweights : (([i.succAbove 0, i.succAbove 1, i.succAbove 2, i.succAbove 3]).map w).sum =
      d - w i := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.reduceSucc, add_zero] at htotal
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    omega
  have h := CycleQ2DoublePoleWeights.vertex_invariant (w := w) (u := v) (x := x) f p hF hP i hi a
    (i.succAbove 0) [i.succAbove 1,i.succAbove 2,i.succAbove 3] hweights
  unfold vertexForm
  cases vertexOdd i <;> simpa only [signed, Bool.false_eq_true, ite_false, ite_true, smul_neg,
    neg_inj] using h

end CycleQ2WeightedVertexOrientation

end

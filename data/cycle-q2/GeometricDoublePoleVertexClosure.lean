import Proposal.GeometricDoublePoleWeights
import Proposal.GeometricWeightedVertexOrientation
import Mathlib.RingTheory.Kaehler.Polynomial

/-! The normalized double-pole vertex is closed on each projective normal chart. -/

noncomputable section
namespace CycleQ2DoublePoleVertexClosure
open HodgeComputer.CechDeRham KaehlerDifferential MvPolynomial
open CycleQ2WeightedHorizontal (wedge horizontal chartForm)
open CycleQ2DoublePoleWeights (vertex)

universe u
variable {k A : Type u} {J : Type} [CommRing k] [CommRing A] [Algebra k A] [Fintype J]
  (ord : Fin 5 ≃ J) (φ : MvPolynomial J k →ₐ[k] A)

private abbrev x (i : Fin 5) := φ (X (ord i))
private abbrev vol := wedge (A := A) (fun j => D k A (x ord φ j)) [2,3,4]

private def wedgeVol : KaehlerDifferential k A →ₗ[A] DeRhamAlg k A where
  toFun t := ExteriorAlgebra.ι A t * vol ord φ
  map_add' _ _ := by rw [map_add, add_mul]
  map_smul' _ _ := by rw [map_smul, smul_mul_assoc]; rfl

private theorem poly_diff (p : MvPolynomial J k) :
    (∑ j, φ (pderiv (ord j) p) • D k A (x ord φ j)) = D k A (φ p) := by
  have h := (KaehlerDifferential.mvPolynomialBasis k J).sum_repr (D k _ p)
  refine (ord.sum_comp (fun j => φ (pderiv j p) • D k A (φ (X j)))).trans ?_
  simpa only [KaehlerDifferential.mvPolynomialBasis_repr_apply,
    KaehlerDifferential.mvPolynomialBasis_apply, map_sum, kaehlerMap_smul,
    kaehlerMap_D, x] using congrArg (kaehlerMap φ) h

private lemma swap (a b : A) (v : DeRhamAlg k A) :
    ExteriorAlgebra.ι A (D k A a) * (ExteriorAlgebra.ι A (D k A b) * v) =
      -(ExteriorAlgebra.ι A (D k A b) * (ExteriorAlgebra.ι A (D k A a) * v)) := by
  rw [← mul_assoc, ← mul_assoc, ← neg_mul]
  exact congrArg (· * v) (eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap ..))

private lemma square (a : A) (v : DeRhamAlg k A) :
    ExteriorAlgebra.ι A (D k A a) * (ExteriorAlgebra.ι A (D k A a) * v) = 0 := by
  rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]

omit [Fintype J] in
private lemma wedge_free (j : Fin 5) (hj : j = 2 ∨ j = 3 ∨ j = 4) :
    wedgeVol ord φ (D k A (x ord φ j)) = 0 := by
  rcases hj with rfl | rfl | rfl <;>
    change ExteriorAlgebra.ι A _ * vol ord φ = 0 <;>
    simp only [vol, wedge, swap (x ord φ 3) (x ord φ 2), swap (x ord φ 4) (x ord φ 2),
      swap (x ord φ 4) (x ord φ 3), square, neg_zero, mul_zero]

private theorem wedge_poly (hframe : x ord φ 1 = 1) (p : MvPolynomial J k) :
    wedgeVol ord φ (D k A (φ p)) =
      φ (pderiv (ord 0) p) • wedgeVol ord φ (D k A (x ord φ 0)) := by
  rw [← poly_diff ord φ]
  simp only [map_add, map_smul, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.reduceSucc,
    wedge_free ord φ 2 (Or.inl rfl), wedge_free ord φ 3 (Or.inr (Or.inl rfl)),
    wedge_free ord φ 4 (Or.inr (Or.inr rfl)), hframe, Derivation.map_one_eq_zero,
    smul_zero, add_zero, zero_add]

private theorem wedge_poly_zero (hframe : x ord φ 1 = 1) (f : MvPolynomial J k) (hf : φ f = 0)
    (a : A) (ha : a * φ (pderiv (ord 0) f) = 1) (p : MvPolynomial J k) :
    wedgeVol ord φ (D k A (φ p)) = 0 := by
  have h := congrArg (a • ·) (wedge_poly ord φ hframe f)
  rw [hf, map_zero, map_zero, smul_zero, smul_smul, ha, one_smul] at h
  rw [wedge_poly ord φ hframe, ← h, smul_zero]

omit [Fintype J] in
private theorem vol_closed : deRhamTotalDiff k A (vol ord φ) = 0 := by
  have h : ∀ l : List (Fin 5),
      deRhamTotalDiff k A (wedge (A := A) (fun j => D k A (x ord φ j)) l) = 0 := by
    intro l
    induction l with
    | nil =>
      rw [wedge, ← (algebraMap A (DeRhamAlg k A)).map_one, deRhamTotalDiff_algebraMap,
        Derivation.map_one_eq_zero, map_zero]
    | cons i l ih =>
      rw [wedge, deRhamTotalDiff_mul, deRhamTotalDiff_ι_D, ih, zero_mul, mul_zero, add_zero]
  exact h _

private theorem d_smul (a : A) (v : DeRhamAlg k A) :
    deRhamTotalDiff k A (a • v) =
      ExteriorAlgebra.ι A (D k A a) * v + a • deRhamTotalDiff k A v := by
  simp only [Algebra.smul_def, deRhamTotalDiff_mul, deRhamTotalDiff_algebraMap, AlgHom.commutes]

private theorem closed_of_wedgeVol_zero (w : J → ℕ) (hframe : φ (X (ord 1)) = 1)
    (z : A) (hρ : wedgeVol ord φ (D k A z) = 0) :
    deRhamDiff k A 3 (z • chartForm k (w ∘ ord) (x ord φ) 1 [2,3,4]) = 0 := by
  have hred : horizontal (fun j => ((w ∘ ord) j : A) * x ord φ j)
      (fun j => D k A (x ord φ j)) [1,2,3,4] = (w (ord 1) : A) • vol ord φ := by
    rw [horizontal, show x ord φ 1 = 1 from hframe, mul_one, Derivation.map_one_eq_zero,
      map_zero, zero_mul, sub_zero]
    rfl
  apply Subtype.ext
  change deRhamTotalDiff k A (z • horizontal _ _ _) = 0
  rw [hred, d_smul, mul_smul_comm, d_smul, Derivation.map_natCast]
  simp only [map_zero, zero_mul, vol_closed, smul_zero, add_zero]
  exact (congrArg ((w (ord 1) : A) • ·) hρ).trans (smul_zero _)

/-- In the frame with normalized coordinate `ord 1` and normal `ord 0`,
the ordered Euler-contracted three-form has closed double-pole residue.
No smoothness or dimension assumption is needed on the target algebra. -/
theorem vertex_closed_front (w : J → ℕ) (p f : MvPolynomial J k)
    (hf : φ f = 0) (hframe : φ (X (ord 1)) = 1)
    (a : A) (ha : a * φ (pderiv (ord 0) f) = 1) :
    deRhamDiff k A 3 (vertex (fun j => φ (X j)) f p (ord 0) a •
      chartForm k (w ∘ ord) (x ord φ) 1 [2,3,4]) = 0 := by
  have hφ : aeval (fun j => φ (X j)) = φ := (aeval_unique φ).symm
  have hρ : wedgeVol ord φ (D k A (vertex (fun j => φ (X j)) f p (ord 0) a)) = 0 := by
    simp only [vertex, hφ, map_sub, Derivation.leibniz, Derivation.leibniz_pow,
      (D k A).leibniz_of_mul_eq_one ha, map_add, map_smul, map_nsmul,
      wedge_poly_zero ord φ hframe f hf a ha, smul_zero, sub_zero, add_zero]
  exact closed_of_wedgeVol_zero ord φ w hframe _ hρ

private def enumerate (i : Fin 5) (b : Fin 4) : Fin 5 → Fin 5 :=
  ![i, i.succAbove b, i.succAbove (b.succAbove 0), i.succAbove (b.succAbove 1),
    i.succAbove (b.succAbove 2)]

private theorem enumerate_bij : ∀ (i : Fin 5) (b : Fin 4), Function.Bijective (enumerate i b) := by
  decide

private def sortedOrder (i : Fin 5) (b : Fin 4) :=
  Equiv.ofBijective (enumerate i b) (enumerate_bij i b)

private theorem sortedOrder_table : ∀ (i : Fin 5) (b : Fin 4),
    sortedOrder i b 0 = i ∧ sortedOrder i b 1 = i.succAbove b ∧
    sortedOrder i b 2 = i.succAbove (b.succAbove 0) ∧
    sortedOrder i b 3 = i.succAbove (b.succAbove 1) ∧
    sortedOrder i b 4 = i.succAbove (b.succAbove 2) := by decide

private theorem normalized_reorder (w : Fin 5 → ℕ) (z : Fin 5 → A)
    (i : Fin 5) (b : Fin 4) (hframe : z (i.succAbove b) = 1) :
    chartForm k w z (i.succAbove 0) [i.succAbove 1,i.succAbove 2,i.succAbove 3] =
      if b.val % 2 = 0 then chartForm k (w ∘ sortedOrder i b) (z ∘ sortedOrder i b) 1 [2,3,4]
      else -chartForm k (w ∘ sortedOrder i b) (z ∘ sortedOrder i b) 1 [2,3,4] := by
  obtain ⟨_,h1,h2,h3,h4⟩ := sortedOrder_table i b
  fin_cases b <;>
    first | rw [if_pos (by decide)] | rw [if_neg (by decide)]
  all_goals
    apply Subtype.ext
    simp only [Submodule.coe_neg, chartForm, horizontal, wedge, Function.comp_apply, h1,h2,h3,h4]
  all_goals
    dsimp only [Fin.succAbove_zero,Fin.succAbove] at hframe ⊢
    norm_num at hframe ⊢
  all_goals simp only [hframe, Derivation.map_one_eq_zero, map_zero, zero_mul, mul_zero, smul_zero,
    sub_zero, zero_sub, mul_neg, neg_neg, mul_one, mul_smul_comm]

theorem sorted_vertex_closed (w : Fin 5 → ℕ) (ψ : MvPolynomial (Fin 5) k →ₐ[k] A)
    (p f : MvPolynomial (Fin 5) k) (i frame : Fin 5) (hne : frame ≠ i)
    (hframe : ψ (X frame) = 1) (hf : ψ f = 0) (a : A) (ha : a * ψ (pderiv i f) = 1) :
    deRhamDiff k A 3 (vertex (fun j => ψ (X j)) f p i a • chartForm k w (fun j => ψ (X j))
      (i.succAbove 0) [i.succAbove 1,i.succAbove 2,i.succAbove 3]) = 0 := by
  obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq hne
  obtain ⟨h0,h1,_,_,_⟩ := sortedOrder_table i b
  have hc := vertex_closed_front (sortedOrder i b) ψ w p f hf (h1 ▸ hframe) a (h0 ▸ ha)
  rw [h0] at hc
  rw [normalized_reorder (k := k) w (fun j => ψ (X j)) i b hframe]
  split
  · exact hc
  · rw [smul_neg, map_neg]
    exact neg_eq_zero.mpr hc

/-- A polynomial times any power of an inverse gradient gives a closed
three-form on the normalized projective chart. -/
theorem sorted_fraction_closed (w : Fin 5 → ℕ) (ψ : MvPolynomial (Fin 5) k →ₐ[k] A)
    (p f : MvPolynomial (Fin 5) k) (i frame : Fin 5) (hne : frame ≠ i)
    (hframe : ψ (X frame) = 1) (hf : ψ f = 0) (a : A) (ha : a * ψ (pderiv i f) = 1) (n : ℕ) :
    deRhamDiff k A 3 ((a ^ n * ψ p) • chartForm k w (fun j => ψ (X j))
      (i.succAbove 0) [i.succAbove 1,i.succAbove 2,i.succAbove 3]) = 0 := by
  obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq hne
  let e := sortedOrder i b
  obtain ⟨h0,h1,_,_,_⟩ := sortedOrder_table i b
  have ha' : a * ψ (pderiv (e 0) f) = 1 := by simpa only [e,h0] using ha
  have h1' : x e ψ 1 = 1 := by simpa only [x,e,h1] using hframe
  have hz (q : MvPolynomial (Fin 5) k) := wedge_poly_zero e ψ h1' f hf a ha' q
  have hρ : wedgeVol e ψ (D k A (a ^ n * ψ p)) = 0 := by
    simp only [Derivation.leibniz, Derivation.leibniz_pow, (D k A).leibniz_of_mul_eq_one ha',
      map_add, map_smul, map_nsmul, hz, smul_zero, add_zero]
  have hc := closed_of_wedgeVol_zero e ψ w h1' _ hρ
  rw [normalized_reorder (k := k) w (fun j => ψ (X j)) i b hframe]
  split
  · exact hc
  · rw [smul_neg, map_neg]
    exact neg_eq_zero.mpr hc

open CycleQ2WeightedVertexOrientation (vertexForm vertexOdd)
open CycleQ2WeightedEdgeOrientation (signed)

/-- The oriented vertex used by the double-pole Čech representative is closed
on every normalized projective chart on which its normal derivative is a unit. -/
theorem oriented_vertex_closed {K R : Type} [Field K] [CommRing R] [Algebra K R]
    (w : Fin 5 → ℕ) (ψ : MvPolynomial (Fin 5) K →ₐ[K] R)
    (p f : MvPolynomial (Fin 5) K) (i frame : Fin 5) (hne : frame ≠ i)
    (hframe : ψ (X frame) = 1) (hf : ψ f = 0) (a : R) (ha : a * ψ (pderiv i f) = 1) :
    deRhamDiff K R 3 (vertexForm K w (fun j => ψ (X j)) f p i a) = 0 := by
  have h := sorted_vertex_closed w ψ p f i frame hne hframe hf a ha
  cases hh : vertexOdd i <;> simp only [vertexForm, signed, hh, ite_true, ite_false,
    Bool.false_eq_true, smul_neg, map_neg, h, neg_zero]

end CycleQ2DoublePoleVertexClosure

#print axioms CycleQ2DoublePoleVertexClosure.vertex_closed_front
#print axioms CycleQ2DoublePoleVertexClosure.sorted_vertex_closed

#print axioms CycleQ2DoublePoleVertexClosure.oriented_vertex_closed

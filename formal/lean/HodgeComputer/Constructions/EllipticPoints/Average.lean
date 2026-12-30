import HodgeComputer.Constructions.EllipticPoints.Descent
import HodgeComputer.Constructions.EllipticPoints.FiniteData

/-!
# Descending the vector fields at prescribed points

In §9 only the points are fixed over the desired field. Taking normalized
traces there preserves the indexing set. In §10 tracing the terms down
to their individual point fields gives ordinary traces over the base.
Expanding these traces in the converse direction can increase the number
of terms.
-/

noncomputable section
namespace EllipticPoints
open Algebra

variable {I J k K : Type} [Fintype I] [Fintype J]
  [Field k] [CharZero k] [Field K] [CharZero K]

/-- One summand in (2) after contraction against the volume form. -/
def pointTerm (d : I → Derivation ℚ k k) (a y : k) (w : I → k) : k :=
  a / (2 * y) * ∑ i, w i * d i a

/-- The same as the moving identity, with the points and index set prescribed. -/
def MovingAt (d : I → Derivation ℚ k k) (f : k) (a y : J → k) : Prop :=
  (∀ j, y j ^ 2 = a j ^ 3 + 1) ∧ (∀ j, y j ≠ 0) ∧
  ∃ (v : I → k) (w : J → I → k), (∀ j, ∑ i, d i (w j i) = 0) ∧
    f = (∑ i, d i (v i)) + ∑ j, pointTerm d (a j) (y j) (w j)

theorem MovingAt.moving {d : I → Derivation ℚ k k} {f : k} {a y : J → k}
    (h : MovingAt d f a y) : Moving d f := by
  obtain ⟨he, hy, v, w, hw, hf⟩ := h
  exact ⟨J, inferInstance, a, y, v, w, he, hy, hw, hf⟩

variable [Algebra k K] [Algebra.IsAlgebraic k K]

omit [CharZero K] in
private theorem avg_mul (a : k) (b : K) :
    normalizedTrace k K (algebraMap k K a * b) = a * normalizedTrace k K b := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

private theorem avg_term (d : I → Derivation ℚ k k) (D : I → Derivation ℚ K K)
    (h : ∀ i x, D i (algebraMap k K x) = algebraMap k K (d i x))
    (a y : k) (w : I → K) :
    normalizedTrace k K (pointTerm D (algebraMap k K a) (algebraMap k K y) w) =
      pointTerm d a y (normalizedTrace k K ∘ w) := by
  have hc : algebraMap k K (a / (2*y)) = algebraMap k K a / (2 * algebraMap k K y) := by
    rw [map_div₀, map_mul, map_ofNat]
  rw [pointTerm, pointTerm, ← hc, avg_mul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [h, mul_comm, avg_mul, mul_comm]
  rfl

private theorem avg_div (d : I → Derivation ℚ k k) (D : I → Derivation ℚ K K)
    (h : ∀ i x, D i (algebraMap k K x) = algebraMap k K (d i x)) (v : I → K) :
    normalizedTrace k K (∑ i, D i (v i)) = ∑ i, d i (normalizedTrace k K (v i)) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => algebraicTrace_derivation _ _ (h i) _

/-- The count-preserving descent of §9, Step 3. All points, repetitions,
and the empty family are preserved. -/
theorem movingAt_descent (d : I → Derivation ℚ k k) (D : I → Derivation ℚ K K)
    (h : ∀ i x, D i (algebraMap k K x) = algebraMap k K (d i x))
    (f : k) (a y : J → k) :
    MovingAt D (algebraMap k K f) (algebraMap k K ∘ a) (algebraMap k K ∘ y) →
    MovingAt d f a y := by
  rintro ⟨he, hy, v, w, hw, hf⟩
  refine ⟨?_, ?_, normalizedTrace k K ∘ v, fun j => normalizedTrace k K ∘ w j, ?_, ?_⟩
  · intro j
    apply (algebraMap k K).injective
    rw [map_pow, map_add, map_pow, map_one]
    exact he j
  · intro j hj
    exact hy j ((congrArg (algebraMap k K) hj).trans (map_zero _))
  · intro j
    exact (avg_div d D h (w j)).symm.trans
      ((congrArg (normalizedTrace k K) (hw j)).trans (map_zero _))
  · simpa only [normalizedTrace_algebraMap_apply_eq_self, map_add, avg_div d D h,
      Function.comp_apply, map_sum, avg_term d D h, algebraicTrace_derivation _ _ (h _)]
      using congrArg (normalizedTrace k K) hf

private theorem point_trace {S : IntermediateField k K} [FiniteDimensional k S]
    (e : I → Derivation ℚ S S) (D : I → Derivation ℚ K K)
    (h : ∀ i x, D i (algebraMap S K x) = algebraMap S K (e i x))
    (a y : S) (w : I → K) :
    normalizedTrace k K (pointTerm D (algebraMap S K a) (algebraMap S K y) w) =
      trace k S (pointTerm e a y (fun i =>
        (Module.finrank k S : S)⁻¹ * normalizedTrace S K (w i))) := by
  rw [← normalizedTrace_trans_apply k S K, avg_term e D h,
    normalizedTrace_eq_of_finiteDimensional_apply]
  have hs : (Module.finrank k S : k)⁻¹ • pointTerm e a y (normalizedTrace S K ∘ w) =
      pointTerm e a y (fun i => (Module.finrank k S : S)⁻¹ * normalizedTrace S K (w i)) := by
    rw [Algebra.smul_def, map_inv₀, map_natCast, pointTerm, pointTerm, mul_left_comm, Finset.mul_sum]
    simp only [Function.comp_apply, mul_assoc]
  rw [← map_smul, hs]

private theorem closed_scale {S : Type} [Field S] [CharZero S]
    (e : I → Derivation ℚ S S) (n : ℕ) (w : I → S)
    (hw : ∑ i, e i (w i) = 0) : ∑ i, e i ((n : S)⁻¹ * w i) = 0 := by
  simp only [Derivation.leibniz, Derivation.leibniz_inv, Derivation.map_natCast,
    add_zero, smul_eq_mul, ← Finset.mul_sum, hw, mul_zero]

/-- The ordinary-trace identity (24) with a field for each individual point. -/
def TracedAt (d : I → Derivation ℚ k k) (f : k)
    (S : J → IntermediateField k K) (e : ∀ j, I → Derivation ℚ (S j) (S j))
    (a y : ∀ j, S j) : Prop :=
  (∀ j, y j ^ 2 = a j ^ 3 + 1) ∧ (∀ j, y j ≠ 0) ∧
  ∃ (v : I → k) (w : ∀ j, I → S j), (∀ j, ∑ i, e j i (w j i) = 0) ∧
    f = (∑ i, d i (v i)) + ∑ j, trace k (S j) (pointTerm (e j) (a j) (y j) (w j))

/-- Average at the individual fields, dividing by their degrees once to
convert normalized traces to ordinary traces. -/
theorem movingAt_to_traces (d : I → Derivation ℚ k k) (D : I → Derivation ℚ K K)
    (h : ∀ i x, D i (algebraMap k K x) = algebraMap k K (d i x))
    (f : k) (S : J → IntermediateField k K) [∀ j, FiniteDimensional k (S j)]
    (e : ∀ j, I → Derivation ℚ (S j) (S j))
    (hc : ∀ j i x, e j i (algebraMap k (S j) x) = algebraMap k (S j) (d i x))
    (a y : ∀ j, S j) :
    MovingAt D (algebraMap k K f) (fun j => algebraMap (S j) K (a j))
      (fun j => algebraMap (S j) K (y j)) →
    TracedAt d f S e a y := by
  rintro ⟨he, hy, v, w, hw, hf⟩
  have hl (j : J) (i : I) (x : S j) :
      D i (algebraMap (S j) K x) = algebraMap (S j) K (e j i x) :=
    finite_compatible (d i) (D i) (h i) (S j) (e j i) (hc j i) x
  refine ⟨?_, ?_, normalizedTrace k K ∘ v,
    fun j i => (Module.finrank k (S j) : S j)⁻¹ * normalizedTrace (S j) K (w j i), ?_, ?_⟩
  · intro j
    apply (algebraMap (S j) K).injective
    rw [map_pow, map_add, map_pow, map_one]
    exact he j
  · intro j hj
    exact hy j ((congrArg (algebraMap (S j) K) hj).trans (map_zero _))
  · intro j
    apply closed_scale (e j) _ (fun i => normalizedTrace (S j) K (w j i))
    rw [← avg_div (e j) D (hl j) (w j), hw j, map_zero]
  · have H := congrArg (normalizedTrace k K) hf
    rw [normalizedTrace_algebraMap_apply_eq_self, map_add, avg_div d D h, map_sum] at H
    exact H.trans (congrArg (_ + ·) (Finset.sum_congr rfl fun j _ =>
      point_trace (e j) D (hl j) (a j) (y j) (w j)))

omit [Algebra.IsAlgebraic k K] in
private theorem conjugate_deriv {S : IntermediateField k K} [FiniteDimensional k S]
    (d : Derivation ℚ k k) (D : Derivation ℚ K K) (e : Derivation ℚ S S)
    (h : ∀ x, D (algebraMap k K x) = algebraMap k K (d x))
    (hc : ∀ x, e (algebraMap k S x) = algebraMap k S (d x))
    (σ : S →ₐ[k] K) (z : S) : D (σ z) = σ (e z) := by
  let : Differential k := ⟨d.restrictScalars ℤ⟩
  let : Differential K := ⟨D.restrictScalars ℤ⟩
  let : Differential S := ⟨e.restrictScalars ℤ⟩
  let : DifferentialAlgebra k K := ⟨h⟩
  let : DifferentialAlgebra k S := ⟨hc⟩
  exact (Differential.algHom_deriv' σ σ.injective z).symm

omit [Algebra.IsAlgebraic k K] in
/-- Each ordinary trace gives a sum of conjugate point terms. The resulting
index set is the disjoint union of the sets of embeddings. -/
theorem tracedAt_to_moving [IsAlgClosed K]
    (d : I → Derivation ℚ k k) (D : I → Derivation ℚ K K)
    (h : ∀ i x, D i (algebraMap k K x) = algebraMap k K (d i x))
    (f : k) (S : J → IntermediateField k K) [∀ j, FiniteDimensional k (S j)]
    (e : ∀ j, I → Derivation ℚ (S j) (S j))
    (hc : ∀ j i x, e j i (algebraMap k (S j) x) = algebraMap k (S j) (d i x))
    (a y : ∀ j, S j) (ht : TracedAt d f S e a y) :
    Moving D (algebraMap k K f) := by
  obtain ⟨he, hy, v, w, hw, hf⟩ := ht
  have hl (j : J) (σ : S j →ₐ[k] K) (i : I) (x : S j) :
      D i (σ x) = σ (e j i x) :=
    conjugate_deriv (d i) (D i) (e j i) (h i) (hc j i) σ x
  refine ⟨Σ j, S j →ₐ[k] K, inferInstance,
    fun p => p.2 (a p.1), fun p => p.2 (y p.1), algebraMap k K ∘ v,
    fun p i => p.2 (w p.1 i), ?_, ?_, ?_, ?_⟩
  · rintro ⟨j, σ⟩
    simpa only [map_pow, map_add, map_one] using congrArg σ (he j)
  · rintro ⟨j, σ⟩ hz
    exact hy j (σ.injective (hz.trans (map_zero σ).symm))
  · rintro ⟨j, σ⟩
    simpa only [hl, map_sum, map_zero] using congrArg σ (hw j)
  · rw [hf, map_add, map_sum, map_sum, Fintype.sum_sigma]
    simp only [Function.comp_apply, h, trace_eq_sum_embeddings K, pointTerm, map_div₀, map_mul,
      map_ofNat, map_sum, hl]

/-- Equivalence of (19) and (24) in coordinates. The fields on the right
are exactly those generated by the coordinates, with no extra generators
needed for the vector fields. -/
theorem moving_iff_traces [IsAlgClosed K]
    (d : I → Derivation ℚ k k) (D : I → Derivation ℚ K K)
    (h : ∀ i x, D i (algebraMap k K x) = algebraMap k K (d i x)) (f : k) :
    Moving D (algebraMap k K f) ↔
    ∃ (J : Type) (_ : Fintype J) (S : J → IntermediateField k K)
      (_ : ∀ j, FiniteDimensional k (S j)) (e : ∀ j, I → Derivation ℚ (S j) (S j))
      (a y : ∀ j, S j),
      (∀ j, S j = IntermediateField.adjoin k {(a j : K), (y j : K)}) ∧
      (∀ j i x, e j i (algebraMap k (S j) x) = algebraMap k (S j) (d i x)) ∧
      TracedAt d f S e a y := by
  constructor
  · rintro ⟨J, hJ, a, y, v, w, he, hy, hw, hf⟩
    let S (j : J) := IntermediateField.adjoin k {a j, y j}
    have hs (j : J) : FiniteDimensional k (S j) :=
      IntermediateField.finiteDimensional_adjoin (fun x _ => IsIntegral.isIntegral x)
    let A (j : J) : S j := ⟨a j, IntermediateField.mem_adjoin_pair_left k _ _⟩
    let Y (j : J) : S j := ⟨y j, IntermediateField.mem_adjoin_pair_right k _ _⟩
    choose e hc using fun (j : J) (i : I) => finite_derivation (d i) (S j)
    refine ⟨J, hJ, S, hs, e, A, Y, fun _ => rfl, hc, ?_⟩
    exact movingAt_to_traces d D h f S e hc A Y ⟨he, hy, v, w, hw, hf⟩
  · rintro ⟨J, hJ, S, hs, e, a, y, _, hc, ht⟩
    exact tracedAt_to_moving d D h f S e hc a y ht

end EllipticPoints

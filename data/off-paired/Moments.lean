import HodgeComputer.Constructions.DoubleOctic.Differential
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Independence of shifted moments

Let the exponent columns of a family of Laurent polynomials have a
lattice basis among them. A family of vectors is indexed by a translate
of this lattice. Each parameter derivative shifts a vector by its column.
The Euler equations distinguish the exponents.

If none of the vectors vanish, they are linearly independent over
polynomials in the nonbasis parameters. To differentiate just the
coefficient of a relation, subtract two products of shifts having the
same total displacement. Only one of the products differentiates a
nonbasis parameter.
Prepared with OpenAI Codex and Lean Beam.
-/

namespace OffPaired.Moments

noncomputable section
open scoped Classical

variable {ι Γ K V : Type*} [AddCommGroup Γ] [Field K]
    [AddCommGroup V] [Module K V]

/-- Four linear functionals taking value 24 on the corresponding basis
column and zero on the others. The factor clears the lattice index. -/
structure Columns (ι Γ : Type*) [AddCommGroup Γ] where
  a : ι → Γ
  valid : Γ → Prop
  add : ∀ {e}, valid e → ∀ j, valid (e + a j)
  sub : ∀ {e}, valid e → ∀ j, valid (e - a j)
  p : Fin 4 → ι
  w : Fin 4 → Γ → ℤ
  sep : Function.Injective (fun e i => w i e)
  pivot : ∀ i k, w i (a (p k)) = if i = k then 24 else 0
  shift : ∀ j, ∃ u v : List (Fin 4),
    a j + (u.map (a ∘ p)).sum = (v.map (a ∘ p)).sum

/-- Commuting coefficient derivatives. -/
structure Parameters (ι K : Type*) [Field K] where
  t : ι → K
  D : ι → Derivation ℤ K K
  comm : ∀ i j, Function.Commute (D i) (D j)
  on_t : ∀ i j, D i (t j) = if i = j then (1 : K) else 0

variable [Fintype ι] (A : Columns ι Γ) (T : Parameters ι K)

/-- The Euler equations for logarithmic monomials, normalized so
differentiation raises the pole with coefficient one. -/
def Euler (m : Γ → V) : Prop :=
  ∀ e, A.valid e → ∀ i,
    (∑ j, ((A.w i (A.a j) : K) * T.t j) • m (e + A.a j)) =
      -(A.w i e : K) • m e

/-- A solution to the Euler equations equipped with parameter shifts. -/
structure System (A : Columns ι Γ) (T : Parameters ι K) (V : Type*)
    [AddCommGroup V] [Module K V] where
  m : Γ → V
  euler : Euler A T m
  nabla : ι → V →+ V
  leibniz : ∀ j (c : K) x, nabla j (c • x) = T.D j c • x + c • nabla j x
  step : ∀ j e, A.valid e → nabla j (m e) = m (e + A.a j)

variable {A T}

/-- A bound for the number of successive parameter derivatives. -/
def order (T : Parameters ι K) : ℕ → K → Prop
  | 0, x => x = 0
  | n+1, x => ∀ j, order T n (T.D j x)

/-- Polynomial coefficients independent of the four basis parameters. -/
def Free (A : Columns ι Γ) (T : Parameters ι K) (x : K) : Prop :=
  ∀ i, T.D (A.p i) x = 0

def Small (A : Columns ι Γ) (T : Parameters ι K) (x : K) : Prop :=
  Free A T x ∧ ∃ n, order T n x

section Coefficients
omit [Fintype ι]

variable {x y : K} {n : ℕ}

theorem order.zero (T : Parameters ι K) (n : ℕ) : order T n 0 := by
  induction n with
  | zero => rfl
  | succ n h => rw [order]; intro j; rwa [map_zero]

theorem order.succ (h : order T n x) : order T (n+1) x := by
  induction n generalizing x with
  | zero => rw [order] at h; rw [h]; exact order.zero _ _
  | succ n ih => rw [order] at h ⊢; exact fun i => ih (h i)

theorem order.mono (h : order T n x) {m : ℕ} (hle : n ≤ m) : order T m x := by
  induction hle with
  | refl => exact h
  | step _ ih => exact ih.succ

theorem order.add (hx : order T n x) (hy : order T n y) : order T n (x+y) := by
  induction n generalizing x y with
  | zero => simp [order] at hx hy ⊢; simp [hx, hy]
  | succ n ih =>
    rw [order] at hx hy ⊢
    intro j
    rw [map_add]
    exact ih (hx j) (hy j)

theorem order.neg (hx : order T n x) : order T n (-x) := by
  induction n generalizing x with
  | zero => simp [order] at hx ⊢; exact hx
  | succ n ih =>
    rw [order] at hx ⊢
    intro j
    rw [map_neg]
    exact ih (hx j)

theorem order.mul_const (hx : order T n x) (hy : ∀ i, T.D i y = 0) :
    order T n (x*y) := by
  induction n generalizing x with
  | zero => simp [order] at hx ⊢; simp [hx]
  | succ n ih =>
    rw [order] at hx ⊢
    intro j
    rw [Derivation.leibniz, hy, smul_zero, zero_add, smul_eq_mul, mul_comm]
    exact ih (hx j)

theorem order.mul_t (hx : order T n x) (j : ι) : order T (n+1) (x*T.t j) := by
  induction n generalizing x with
  | zero => rw [order] at hx; rw [hx, zero_mul]; exact order.zero _ _
  | succ n ih =>
    rw [order]
    intro k
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (T.t j), T.on_t]
    have h' : ∀ i, order T n (T.D i x) := hx
    apply order.add _ (ih (h' k))
    split
    · rwa [mul_one]
    · rw [mul_zero]; exact order.zero _ _

theorem Free.diff (hx : Free A T x) (j : ι) : Free A T (T.D j x) := by
  intro i
  rw [T.comm _ _ _, hx, map_zero]

theorem small_const (A : Columns ι Γ) (T : Parameters ι K) (x : K)
    (hx : ∀ i, T.D i x = 0) : Small A T x :=
  ⟨fun i => hx _, 1, by rw [order]; intro i; exact hx i⟩

theorem Small.add (hx : Small A T x) (hy : Small A T y) : Small A T (x+y) := by
  obtain ⟨fx,n,hx⟩ := hx
  obtain ⟨fy,m,hy⟩ := hy
  refine ⟨fun i => by rw [map_add, fx i, fy i, zero_add], n+m, ?_⟩
  exact (hx.mono (by omega)).add (hy.mono (by omega))

theorem Small.neg (hx : Small A T x) : Small A T (-x) := by
  obtain ⟨fx,n,hx⟩ := hx
  exact ⟨fun i => by rw [map_neg, fx i, neg_zero], n, hx.neg⟩

theorem Small.mul_const (hx : Small A T x) (hy : ∀ i, T.D i y = 0) :
    Small A T (x*y) := by
  obtain ⟨fx,n,hx⟩ := hx
  exact ⟨fun i => by rw [Derivation.leibniz, hy, fx i, smul_zero, smul_zero, zero_add],
    n, hx.mul_const hy⟩

theorem Small.mul_t (hx : Small A T x) {j : ι} (hj : ∀ i, A.p i ≠ j) :
    Small A T (x*T.t j) := by
  obtain ⟨fx,n,hx⟩ := hx
  refine ⟨fun i => ?_, n+1, hx.mul_t j⟩
  rw [Derivation.leibniz, T.on_t, ite_eq_right (hj i), fx i, smul_zero, smul_zero, zero_add]

end Coefficients

section Shift

variable (M : System A T V) {τ : Type*} {s : Finset τ} {c : τ → K} {e : τ → Γ}

/-- Translate a relation in the basis directions without changing
its coefficients. -/
theorem System.translate (hc : ∀ i ∈ s, Free A T (c i))
    (he : ∀ i ∈ s, A.valid (e i)) (hz : ∑ i ∈ s, c i • M.m (e i) = 0)
    (u : List (Fin 4)) :
    ∑ i ∈ s, c i • M.m (e i + (u.map (A.a ∘ A.p)).sum) = 0 := by
  induction u generalizing e with
  | nil => simpa using hz
  | cons j u ih =>
    have h := congrArg (M.nabla (A.p j)) hz
    rw [map_sum, map_zero] at h
    have ht : ∑ i ∈ s, c i • M.m (e i + A.a (A.p j)) = 0 := by
      refine Eq.trans (Finset.sum_congr rfl ?_) h
      intro i hi
      rw [M.leibniz, hc i hi j, zero_smul, zero_add, M.step _ _ (he i hi)]
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, ← add_assoc]
    exact ih (e := fun i => e i + A.a (A.p j)) (fun i hi => A.add (he i hi) _) ht

/-- The derivative of each coefficient gives another relation after a
common translation of the exponent indices. -/
theorem System.differentiate (hc : ∀ i ∈ s, Free A T (c i))
    (he : ∀ i ∈ s, A.valid (e i)) (hz : ∑ i ∈ s, c i • M.m (e i) = 0) (j : ι) :
    ∃ b : Γ, (∀ i ∈ s, A.valid (e i + b)) ∧
        ∑ i ∈ s, T.D j (c i) • M.m (e i + b) = 0 := by
  obtain ⟨u,v,hu⟩ := A.shift j
  let b := (u.map (A.a ∘ A.p)).sum
  have hb (i) (hi : i ∈ s) : A.valid (e i + b) := by
    unfold b
    clear hu
    induction u with
    | nil => simpa using he i hi
    | cons k u ih =>
      rw [List.map_cons, List.sum_cons, add_comm ((A.a ∘ A.p) k), ← add_assoc]
      exact A.add ih _
  refine ⟨b,hb,?_⟩
  have h := congrArg (M.nabla j) (M.translate hc he hz u)
  rw [map_sum, map_zero] at h
  have ht := M.translate hc he hz v
  have hh :
      ∑ i ∈ s, M.nabla j (c i • M.m (e i + b)) =
      ∑ i ∈ s, (T.D j (c i) • M.m (e i + b) +
        c i • M.m (e i + (v.map (A.a ∘ A.p)).sum)) := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [M.leibniz, M.step j _ (hb i hi), ← hu, add_assoc, add_comm b]
  rw [Finset.sum_add_distrib, ht, add_zero] at hh
  exact hh.symm.trans h

/-- The Euler operators, applied to a relation with constant
coefficients, separate its pairwise distinct exponent indices. -/
theorem System.const_independent [CharZero K] (hm : ∀ a, A.valid a → M.m a ≠ 0)
    (hc : ∀ i ∈ s, ∀ j, T.D j (c i) = 0)
    (he : ∀ i ∈ s, A.valid (e i)) (hin : Set.InjOn e s)
    (hz : ∑ i ∈ s, c i • M.m (e i) = 0) : ∀ i ∈ s, c i = 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing c with
  | _ s ih =>
    intro i hi
    by_cases h : ∃ k ∈ s, i ≠ k
    · obtain ⟨k,hk,hn⟩ := h
      have hne : e i ≠ e k := fun h => hn (hin hi hk h)
      have hd : ∃ l, A.w l (e i) ≠ A.w l (e k) := by
        by_contra! heq
        exact hne (A.sep (funext heq))
      obtain ⟨l,hl⟩ := hd
      let d := fun r => c r * (-(A.w l (e r) : K) - -(A.w l (e k) : K))
      let op : V →+ V := ∑ j, ((A.w l (A.a j) : K) * T.t j) • M.nabla j
      have hop (r) (hr : r ∈ s) :
          op (c r • M.m (e r)) = c r • (-(A.w l (e r) : K) • M.m (e r)) := by
        rw [← M.euler _ (he r hr), Finset.smul_sum]
        unfold op
        rw [AddMonoidHom.finsetSum_apply]
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [AddMonoidHom.smul_apply, M.leibniz, hc r hr j, zero_smul,
          zero_add, M.step _ _ (he r hr), smul_comm]
      have hd0 : ∑ r ∈ s.erase k, d r • M.m (e r) = 0 := by
        rw [Finset.sum_erase s (a := k) (f := fun r => d r • M.m (e r))
          (by simp [d])]
        calc
          _ = op (∑ r ∈ s, c r • M.m (e r)) -
                -(A.w l (e k) : K) • (∑ r ∈ s, c r • M.m (e r)) := by
            rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro r hr
            rw [hop r hr, smul_comm (-(A.w l (e k) : K)), ← smul_sub, ← sub_smul,
              ← mul_smul]
          _ = 0 := by rw [hz, map_zero, smul_zero, sub_zero]
      have hdc : ∀ r ∈ s.erase k, ∀ j, T.D j (d r) = 0 := by
        intro r hr j
        simp [d, Derivation.leibniz, hc r (Finset.mem_of_mem_erase hr) j]
      have heq := ih (s.erase k) (Finset.erase_ssubset hk) hdc
        (fun r hr => he r (Finset.mem_of_mem_erase hr)) (hin.mono (Finset.erase_subset k s))
        hd0 i (Finset.mem_erase.mpr ⟨hn,hi⟩)
      exact (mul_eq_zero.mp heq).resolve_right
        (sub_ne_zero.mpr (fun h => hl (Int.cast_injective (α := K) (neg_injective h))))
    · have heq : s = {i} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hi, fun k hk => by_contra fun hki => h ⟨k,hk,Ne.symm hki⟩⟩
      rw [heq, Finset.sum_singleton] at hz
      exact (smul_eq_zero.mp hz).resolve_right (hm _ (he i hi))

/-- Linear independence over polynomials in the remaining parameters. -/
theorem System.independent [CharZero K] (hm : ∀ a, A.valid a → M.m a ≠ 0)
    (hc : ∀ i ∈ s, Small A T (c i))
    (he : ∀ i ∈ s, A.valid (e i)) (hin : Set.InjOn e s)
    (hz : ∑ i ∈ s, c i • M.m (e i) = 0) : ∀ i ∈ s, c i = 0 := by
  classical
  choose! d hd using fun i h => (hc i h).2
  have hn : ∀ i ∈ s, order T (s.sup d) (c i) :=
    fun i hi => (hd i hi).mono (Finset.le_sup hi)
  have hf := fun i h => (hc i h).1
  clear hd hc
  generalize s.sup d = n at hn
  induction n generalizing c e with
  | zero => exact fun i hi => hn i hi
  | succ n ih =>
    refine M.const_independent hm ?_ he hin hz
    intro i hi j
    obtain ⟨b,hb,h⟩ := M.differentiate hf he hz j
    have hin' : Set.InjOn (fun i => e i + b) s :=
      fun _ hu _ hv huv => hin hu hv (add_right_cancel huv)
    have hm' (r) (hr : r ∈ s) : order T n (T.D j (c r)) := by
      have h' := hn r hr
      rw [order] at h'
      exact h' j
    exact ih hb hin' h (fun r hr => (hf r hr).diff j) hm' i hi

end Shift

end
end OffPaired.Moments

import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic

/-!
# Degree in a direction

When a derivation kills each element after enough iterations we can use
the last nonzero derivative as a leading coefficient. The product rule
at the top degree gives a useful divisibility test in characteristic zero.
Prepared with OpenAI Codex.
-/

noncomputable section
namespace StrictCertificate.DirectionalOrder

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
  (d : Derivation k R R) {x y : R} {m n : ℕ}

def Bound (x : R) (n : ℕ) := d^[n+1] x = 0

structure Degree (x : R) (n : ℕ) : Prop where
  top : d^[n] x ≠ 0
  bound : Bound d x n

def Finite : Prop := ∀ x : R, ∃ n, Bound d x n

theorem iter_add (n : ℕ) (x y : R) : d^[n] (x+y) = d^[n] x + d^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]

theorem iter_sub (n : ℕ) (x y : R) : d^[n] (x-y) = d^[n] x - d^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sub]

theorem iter_zero (n : ℕ) : d^[n] 0 = 0 := Function.iterate_fixed (map_zero d) n

variable {d}

theorem iter_mul_of_left (hx : d x = 0) (n : ℕ) (y : R) :
    d^[n] (x*y) = x * d^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.leibniz, hx, smul_zero, add_zero,
      smul_eq_mul, Function.iterate_succ_apply']

theorem Bound.mono (hx : Bound d x m) (hm : m ≤ n) : Bound d x n := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hm
  unfold Bound at *
  rw [show m+p+1 = p+(m+1) by omega, Function.iterate_add_apply, hx, iter_zero]

theorem Bound.add (hx : Bound d x n) (hy : Bound d y n) : Bound d (x+y) n := by
  unfold Bound at *
  rw [iter_add, hx, hy, zero_add]

theorem Bound.sub (hx : Bound d x n) (hy : Bound d y n) : Bound d (x-y) n := by
  unfold Bound at *
  rw [iter_sub, hx, hy, sub_zero]

theorem Bound.deriv (hx : Bound d x (n+1)) : Bound d (d x) n := by
  rwa [Bound, Function.iterate_succ_apply] at hx

theorem Bound.top (hx : Bound d x n) : d (d^[n] x) = 0 := by
  rwa [Bound, Function.iterate_succ_apply'] at hx

theorem top_mul (hx : Bound d x m) (hy : Bound d y n) :
    d^[m+n] (x*y) = (m+n).choose m • (d^[m] x * d^[n] y) := by
  induction m generalizing x n y with
  | zero =>
    simp only [zero_add, Nat.choose_zero_right, one_smul, Function.iterate_zero_apply]
    exact iter_mul_of_left hx _ _
  | succ m ih =>
    induction n generalizing y with
    | zero =>
      simp only [add_zero, Nat.choose_self, one_smul, Function.iterate_zero_apply]
      rw [mul_comm, iter_mul_of_left hy, mul_comm]
    | succ n jh =>
      rw [Nat.add_succ, Function.iterate_succ_apply, Derivation.leibniz, smul_eq_mul,
        smul_eq_mul, mul_comm y, iter_add, jh hy.deriv,
        show m.succ+n = m+n.succ by omega, ih hx.deriv hy, Nat.choose_succ_succ]
      rw [Function.iterate_succ_apply d m, Function.iterate_succ_apply d n,
        add_smul, add_comm]

theorem Bound.mul (hx : Bound d x m) (hy : Bound d y n) : Bound d (x*y) (m+n) := by
  rw [Bound, Function.iterate_succ_apply', top_mul hx hy]
  simp only [map_nsmul, Derivation.leibniz, hx.top, hy.top, smul_zero, add_zero, smul_zero]

theorem Bound.sum {ι : Type*} (s : Finset ι) {f : ι → R}
    (h : ∀ i ∈ s, Bound d (f i) n) : Bound d (∑ i ∈ s, f i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]
             exact iter_zero d (n+1)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Degree.ne (hx : Degree d x m) : x ≠ 0 := by
  intro h
  exact hx.top (h ▸ iter_zero d m)

theorem Degree.le (hx : Degree d x m) (hy : Bound d x n) : m ≤ n := by
  by_contra! hh
  obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le hh
  apply hx.top
  change m = n+1+p at hp
  rw [hp, add_comm, Function.iterate_add_apply, show d^[n+1] x = 0 from hy, iter_zero]

theorem Finite.exists_degree (hd : Finite d) (hx : x ≠ 0) : ∃ n, Degree d x n := by
  classical
  refine ⟨Nat.find (hd x), ?_, Nat.find_spec (hd x)⟩
  generalize he : Nat.find (hd x) = m
  cases m with
  | zero => exact hx
  | succ m =>
    intro hh
    have h := Nat.find_min' (hd x) (show Bound d x m from hh)
    omega

variable [IsDomain R] [CharZero R]

theorem Degree.mul (hx : Degree d x m) (hy : Degree d y n) : Degree d (x*y) (m+n) := by
  refine ⟨?_, hx.bound.mul hy.bound⟩
  rw [top_mul hx.bound hy.bound, nsmul_eq_mul]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
    (mul_ne_zero hx.top hy.top)

theorem Degree.pow (hx : Degree d x m) (p : ℕ) : Degree d (x^p) (m*p) := by
  induction p with
  | zero =>
    rw [pow_zero, mul_zero]
    exact ⟨one_ne_zero, d.map_one_eq_zero⟩
  | succ p ih =>
    rw [pow_succ, Nat.mul_succ]
    exact ih.mul hx

theorem Degree.le_of_dvd (hx : Degree d x m) (hd : Finite d) (hy : Bound d y n)
    (hn : y ≠ 0) (h : x ∣ y) : m ≤ n := by
  obtain ⟨t, rfl⟩ := h
  obtain ⟨p, hp⟩ := hd.exists_degree (right_ne_zero_of_mul hn)
  exact (Nat.le_add_right _ p).trans ((hx.mul hp).le hy)

theorem Degree.vanish (hx : Degree d x m) (hd : Finite d) (hy : Bound d y n)
    (hlt : n < m) (h : x ∣ y) : y = 0 := by
  by_contra hn
  exact hlt.not_ge (hx.le_of_dvd hd hy hn h)

end StrictCertificate.DirectionalOrder
end

import Proposal.PfCartRows
import Mathlib.Algebra.CharP.Invertible
import Proposal.PfCartClosed
import Proposal.PfCartCarry

/-!
# The comparison of two presentations of a sextic

We compare the divided powers attached to a diagonal sextic and to
four pairs. Under an additive map killing total derivatives and
the high terms after clearing the Schur denominators, integration by parts
leaves only the term with equal exponents on the four pairs.

Adapted from the corresponding PowerPairs module of short-power-five.
Prepared with OpenAI Codex assistance.
-/

namespace Power.Pairs
open DoubleOctic.Homotopy Power.Rows Power.Carry
noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S]

def even (j : Fin 4) : Fin 8 := ⟨2 * j, by omega⟩
def odd (j : Fin 4) : Fin 8 := ⟨2 * j + 1, by omega⟩

variable (D : Fin 8 → Derivation ℤ R R) (Y : Fin 8 → R)

def pairs (i : Fin 4) : R := Y (even i) * Y (odd i)

theorem sum_pairs : (∑ i, pairs Y i) = Eight.qform Y := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    Eight.qform, add_assoc]
  rfl

theorem prod_pairs :
    (∏ i, pairs Y i ^ balanced i) = ∏ i, Y i ^ 6 := by
  change (∏ i, pairs Y i ^ 6) = _
  simp only [Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
    pairs, mul_pow, mul_assoc]
  rfl

theorem diff_pair (i j : Fin 4) :
    cofactor D Y (even j) (pairs Y i) =
      if i = j then (jac D Y).det * pairs Y i else 0 := by
  have he : even i = even j ↔ i = j := by simp [even, Fin.val_inj]
  have ho : odd i ≠ even j := by
    intro h
    have h' : 2 * i.val + 1 = 2 * j.val := congrArg Fin.val h
    omega
  rw [pairs, Derivation.leibniz, cofactor_generator, cofactor_generator]
  simp only [smul_eq_mul, Pi.single_apply, ho, he, ite_false, mul_zero, zero_add]
  split
  · subst i
    ring
  · ring

theorem diff_power (i j : Fin 4) (a : ℕ) :
    cofactor D Y (even j) (pairs Y i ^ a) =
      if i = j then (a : R) * (jac D Y).det * pairs Y i ^ a else 0 := by
  cases a with
  | zero => simp
  | succ a =>
    rw [Derivation.leibniz_pow, diff_pair, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    split <;> ring

theorem diff_monomial (j : Fin 4) (b : Fin 4 →₀ ℕ) :
    cofactor D Y (even j) (∏ i, pairs Y i ^ b i) =
      (b j : R) * (jac D Y).det * ∏ i, pairs Y i ^ b i := by
  rw [ResidueCalculus.derivation_prod_update, Finset.sum_eq_single j]
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ (fun i => pairs Y i ^ b i) (Finset.mem_univ j),
      Function.update_self, diff_power, ite_eq_left rfl, mul_assoc (_ * _)]
    congr 2
    refine Finset.prod_congr rfl fun i hi => ?_
    exact Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
  · intro i _ hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Function.update_self,
      diff_power, ite_eq_right hi])
  · exact fun h => (h (Finset.mem_univ j)).elim

theorem diff_divided (j : Fin 4) :
    cofactor D Y (even j) (divided (pairs Y)) =
      (∑ i, pairs Y i)^6 * cofactor D Y (even j) (∑ i, pairs Y i) -
        (jac D Y).det * pairs Y j ^ 7 := by
  rw [derivative]
  congr 1
  simp only [diff_pair, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

variable (I : R →+ S) (G : Fin 6 → R) (hf : Eight.qform Y = ∑ i, G i)
  (a : R)
  (hhigh : ∀ i j x, a ^ 17 ∣ x → I (x * (G i ^ 6 * cofactor D Y (even j) (G i))) = 0)
  (hp : ∀ i, a ∣ pairs Y i)
  (hg : ∀ i, a ∣ G i)
  (hcut : ∀ b : Fin 6 →₀ ℕ, ∑ i, b i = 24 → b ≠ shape →
    I ((jac D Y).det * ∏ i, G i ^ b i) = 0)

theorem combine_factor (v : List R) (h : ∀ i ∈ v, a ∣ i) : a ^ 7 ∣ combine v := by
  induction v with
  | nil => simp [combine]
  | cons i v ih =>
    have hv : ∀ z ∈ v, a ∣ z := fun z hz => h z (List.mem_cons_of_mem _ hz)
    rw [combine]
    apply dvd_add _ (ih hv)
    obtain ⟨x, hx⟩ := h i (List.mem_cons_self ..)
    have ha : a ∣ v.sum := List.dvd_sum hv
    obtain ⟨y, hy⟩ := ha
    refine ⟨pair x y, ?_⟩
    rw [hx, hy, pair, pair]
    ring

theorem divided_factor {n : ℕ} (v : Fin n → R) (h : ∀ i, a ∣ v i) :
    a ^ 7 ∣ divided v := by
  apply combine_factor
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact h i

theorem prod_factor (b : Fin 4 →₀ ℕ) (h : ∀ i, a ∣ pairs Y i) :
    a ^ (∑ i, b i) ∣ ∏ i, pairs Y i ^ b i := by
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => pow_dvd_pow_of_dvd (h i) _)

def gap : R := divided G - divided (pairs Y)

include hf hhigh in
theorem diff_gap (j : Fin 4) (x : R) (hx : a ^ 17 ∣ x) :
    I (x * cofactor D Y (even j) (gap Y G)) = I (x * ((jac D Y).det * pairs Y j ^ 7)) := by
  have hz : I (x * ∑ i, G i ^ 6 * cofactor D Y (even j) (G i)) = 0 := by
    rw [Finset.mul_sum, map_sum]
    exact Finset.sum_eq_zero fun i _ => hhigh i j x hx
  rw [gap, map_sub, diff_divided, derivative, sum_pairs, hf, sub_sub_sub_cancel_left,
    mul_sub, map_sub, hz, sub_zero]

variable [CharP S 7] (hI : ∀ i x, I (D i x) = 0) (hc : ∀ i j, Function.Commute (D i) (D j))

include hc hI in
theorem vanish (j : Fin 4) (b : Fin 4 →₀ ℕ) (hb : b j < 6) (x : R)
    (hx : I ((∏ i, pairs Y i ^ b i) * cofactor D Y (even j) x) = 0) :
    I (x * (jac D Y).det * ∏ i, pairs Y i ^ b i) = 0 := by
  have hu : IsUnit ((↑(b j) : S) + 1) := by
    rw [← Nat.cast_succ, CharP.isUnit_natCast_iff (by decide : Nat.Prime 7)]
    omega
  have h := parts D I hI hc Y (even j) (x * ∏ i, pairs Y i ^ b i)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, diff_monomial,
    map_add, map_add, hx, add_zero] at h
  let z := x * (jac D Y).det * ∏ i, pairs Y i ^ b i
  have h1 : x * (∏ i, pairs Y i ^ b i) * (jac D Y).det = z := by unfold z; ring
  have h2 : x * (↑(b j) * (jac D Y).det * ∏ i, pairs Y i ^ b i) = (b j : R) * z := by
    unfold z
    ring
  rw [h1, h2, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, add_comm, ← add_one_mul] at h
  exact hu.mul_right_eq_zero.mp h

variable [CharP R 7]

include hc hI hf hp hg hhigh in
theorem vanish_powers (j : Fin 4) (b : Fin 4 →₀ ℕ) (hb : b j < 6) (m : ℕ) (c : R)
    (h0 : cofactor D Y (even j) c = 0)
    (hu : ℕ) (ht : (∑ i, b i) + hu + 7*m = 24) (hd : a ^ hu ∣ c) :
    I (c * gap Y G ^ m * (jac D Y).det * ∏ i, pairs Y i ^ b i) = 0 := by
  induction m generalizing c hu with
  | zero =>
    rw [pow_zero, mul_one]
    apply vanish D Y I hI hc j b hb
    rw [h0, mul_zero, map_zero]
  | succ m ih =>
    apply vanish D Y I hI hc j b hb
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, h0, mul_zero, add_zero,
      Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel]
    simp only [← mul_assoc]
    rw [diff_gap D Y I G hf a hhigh]
    · refine (congrArg I ?_).trans (ih (c * (↑(m+1) : R) * pairs Y j ^ 7) ?_
        (hu + 7) (by omega) ?_)
      · ring
      · simp only [Derivation.leibniz, h0, Derivation.map_natCast, Power.Closed.seventh,
          smul_zero, add_zero]
      · rw [pow_add]
        exact mul_dvd_mul (dvd_mul_of_dvd_left hd _) (pow_dvd_pow_of_dvd (hp j) _)
    · have hw : a ^ 7 ∣ gap Y G :=
        dvd_sub (divided_factor _ _ hg) (divided_factor _ _ hp)
      rw [show 17 = (∑ i, b i) + hu + 7*m by omega, pow_add, pow_add, pow_mul]
      exact mul_dvd_mul (dvd_mul_of_dvd_left (mul_dvd_mul (prod_factor _ _ _ hp) hd) _)
        (pow_dvd_pow_of_dvd hw m)

theorem exists_greater {n : ℕ} (a b : Fin n →₀ ℕ) (ht : ∑ i, a i ≤ ∑ i, b i)
    (h : a ≠ b) : ∃ i, a i < b i := by
  by_contra! hn
  apply h
  ext i
  exact le_antisymm (le_of_not_gt fun hi =>
    ht.not_gt (Finset.sum_lt_sum (fun j _ => hn j) ⟨i, Finset.mem_univ _, hi⟩)) (hn i)

include hc hI hf hp hg hhigh in
theorem low (m : ℕ) (hm : m < 3) (k : ℕ) (hk : m+k=3) :
    I (gap Y G ^ k * (jac D Y).det * (divided (pairs Y) ^ m * (∑ i, pairs Y i)^3)) = 0 := by
  rw [Carry.integrate]
  refine Finset.sum_eq_zero fun b hb => ?_
  have ht : ∑ i, b i < ∑ i, balanced i := by rw [weight b hb, balanced_sum]; omega
  obtain ⟨j, hj⟩ := exists_greater b balanced ht.le (fun h => ht.ne (h ▸ rfl))
  have hz := vanish_powers D Y I G hf a hhigh hp hg hI hc j b hj k 1 (Derivation.map_one_eq_zero _)
    0 (by have := weight b hb; omega) (by simp)
  rw [one_mul] at hz
  rw [hz, mul_zero]

omit [CharP R 7] in
include hc hI in
theorem top :
    I ((jac D Y).det * (divided (pairs Y) ^ 3 * (∑ i, pairs Y i)^3)) =
      6 * I ((jac D Y).det * ∏ i, Y i ^ 6) := by
  rw [integrate_one I (pairs Y) _ balanced, prod_pairs, balanced_mod]
  intro b ht hb
  obtain ⟨j, hj⟩ := exists_greater b balanced (by rw [ht, balanced_sum]) hb
  have hz := vanish D Y I hI hc j b hj 1 (by rw [Derivation.map_one_eq_zero, mul_zero, map_zero])
  rwa [one_mul] at hz

omit [CharP R 7] in
include hcut in
theorem diagonal :
    I ((jac D Y).det * (divided G ^ 3 * (∑ i, G i)^3)) =
      5 * I ((jac D Y).det * ∏ i, G i ^ shape i) := by
  rw [integrate_one I G _ shape hcut, shape_mod]

include hc hI hf hp hg hhigh hcut in
theorem compare :
    5 * I ((jac D Y).det * ∏ i, G i ^ shape i) =
      6 * I ((jac D Y).det * ∏ i, Y i ^ 6) := by
  rw [← diagonal D Y I G hcut, ← top D Y I hI hc, ← hf, ← sum_pairs]
  let F := ∑ i, pairs Y i
  let V := divided (pairs Y)
  let W := gap Y G
  let J := (jac D Y).det
  have he : J * (divided G ^ 3 * F ^ 3) =
      J * (V ^ 3 * F ^ 3) + 3 • (W ^ 1 * J * (V ^ 2 * F ^ 3)) +
      3 • (W ^ 2 * J * (V ^ 1 * F ^ 3)) + W ^ 3 * J * (V ^ 0 * F ^ 3) := by
    have hu : divided G = V + W := (add_sub_cancel _ _).symm
    rw [hu, nsmul_eq_mul, nsmul_eq_mul]
    ring
  have hz := low D Y I G hf a hhigh hp hg hI hc
  rw [he, map_add, map_add, map_add, map_nsmul, map_nsmul,
    hz 2 (by decide) 1 rfl, hz 1 (by decide) 2 rfl, hz 0 (by decide) 3 rfl,
    smul_zero, add_zero, add_zero, add_zero]

end
end Power.Pairs

import Proposal.PfCartEight
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# A divided seventh power

The polynomial is integral over the integers. Its differentiation rule
therefore survives reduction modulo seven. The coefficient calculation
uses the ordinary multinomial theorem before reducing the coefficients.

Adapted from the corresponding PowerCarry module of short-power-five.
Prepared with OpenAI Codex assistance.
-/

namespace Power.Carry
open MvPolynomial
noncomputable section

variable {A B : Type*} [CommRing A] [CommRing B]

def pair (a b : A) : A :=
  a*b^6 + 3*a^2*b^5 + 5*a^3*b^4 + 5*a^4*b^3 + 3*a^5*b^2 + a^6*b

def combine : List A → A
  | [] => 0
  | a :: l => pair a l.sum + combine l

theorem pair_mul (a b : A) : 7 * pair a b = (a + b)^7 - a^7 - b^7 := by
  unfold pair
  ring

theorem pair_deriv (d : Derivation ℤ A A) (a b : A) :
    d (pair a b) = (a + b)^6 * d (a + b) - a^6 * d a - b^6 * d b := by
  have h3 : d 3 = 0 := d.map_natCast 3
  simp only [pair, Derivation.leibniz, Derivation.leibniz_pow, map_add, smul_eq_mul, nsmul_eq_mul,
    h3, show d 5 = 0 from d.map_natCast 5, Nat.reduceSub]
  ring

theorem scaled (l : List A) : 7 * combine l = l.sum^7 - (l.map (·^7)).sum := by
  induction l with
  | nil => simp [combine]
  | cons a l ih =>
    simp only [combine, List.map_cons, List.sum_cons, mul_add, pair_mul, ih]
    abel

theorem deriv (d : Derivation ℤ A A) (l : List A) :
    d (combine l) = l.sum^6 * d l.sum - (l.map fun x => x^6 * d x).sum := by
  induction l with
  | nil => simp [combine]
  | cons a l ih =>
    simp only [combine, List.map_cons, List.sum_cons, map_add, pair_deriv, ih]
    abel

theorem natural (φ : A →+* B) (l : List A) :
    φ (combine l) = combine (l.map φ) := by
  induction l with
  | nil => simp [combine]
  | cons a l ih => simp only [combine, List.map_cons, map_add, ih, pair, map_mul, map_pow,
      map_ofNat, map_list_sum]

variable {n : ℕ}

def divided (v : Fin n → A) := combine (List.ofFn v)

theorem scaled_divided (v : Fin n → A) :
    7 * divided v = (∑ i, v i)^7 - ∑ i, v i ^ 7 := by
  simpa only [List.sum_ofFn, List.map_ofFn, Function.comp_def, divided] using scaled (List.ofFn v)

theorem derivative (d : Derivation ℤ A A) (v : Fin n → A) :
    d (divided v) = (∑ i, v i)^6 * d (∑ i, v i) - ∑ i, v i ^ 6 * d (v i) := by
  simpa only [List.sum_ofFn, List.map_ofFn, Function.comp_def, divided] using deriv d (List.ofFn v)

abbrev Form (n : ℕ) := MvPolynomial (Fin n) ℤ

def layer (n m : ℕ) : Form n := (divided X)^m * (∑ i, X i)^3

theorem evaluate (v : Fin n → A) (m : ℕ) :
    eval₂Hom (Int.castRingHom A) v (layer n m) = (divided v)^m * (∑ i, v i)^3 := by
  simp only [layer, map_mul, map_pow, divided, natural, List.map_ofFn, map_sum, Function.comp_def,
    eval₂Hom_X']

theorem homogeneous_sum (n : ℕ) : IsHomogeneous (∑ i, X i : Form n) 1 :=
  IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_X _ i)

theorem homogeneous (n : ℕ) : IsHomogeneous (divided X : Form n) 7 := by
  have hs : IsHomogeneous (∑ i, X i ^ 7 : Form n) 7 :=
    IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_X_pow i 7)
  have hh : IsHomogeneous (7 * divided X : Form n) 7 := by
    rw [scaled_divided]
    exact (homogeneousSubmodule (Fin n) ℤ 7).sub_mem ((homogeneous_sum n).pow 7) hs
  intro d hd
  exact hh (by simpa only [show (7 : Form n) = C (7 : ℤ) by rw [map_ofNat], coeff_C_mul]
    using mul_ne_zero (by decide : (7 : ℤ) ≠ 0) hd)

theorem pure_layer (n m : ℕ) : IsHomogeneous (layer n m) (7*m + 3) :=
  ((homogeneous n).pow m).mul ((homogeneous_sum n).pow 3)

theorem small_coeff {α : Type*} [CommRing α] (p : MvPolynomial (Fin n) α)
    (d : Fin n →₀ ℕ) (i : Fin n) {k : ℕ} (h : d i < k) : (X i ^ k * p).coeff d = 0 := by
  rw [X_pow_eq_monomial, coeff_monomial_mul', ite_eq_right]
  exact fun he => h.not_ge (Finsupp.single_le_iff.mp he)

theorem scaled_layer (n : ℕ) : ∃ p : Form n,
    (∑ i, X i : Form n)^24 = C (7^3 : ℤ) * layer n 3 + (∑ i, X i^7) * p := by
  let F := (∑ i, X i : Form n)
  let H := (∑ i, X i^7 : Form n)
  refine ⟨(3 * F^14 - 3 * F^7 * H + H^2) * F^3, ?_⟩
  rw [layer, map_pow, map_ofNat, ← mul_assoc, ← mul_pow, scaled_divided]
  dsimp [F,H]
  ring

theorem coefficient (d : Fin n →₀ ℕ) (hd : ∀ i, d i < 7) (ht : ∑ i, d i = 24) :
    7^3 * (layer n 3).coeff d = (Nat.multinomial Finset.univ (fun i => d i) : ℤ) := by
  obtain ⟨p, hp⟩ := scaled_layer n
  have hz : ((∑ i, X i^7) * p).coeff d = 0 := by
    rw [Finset.sum_mul, coeff_sum]
    exact Finset.sum_eq_zero fun i _ => small_coeff p d i (hd i)
  have he := congrArg (fun P : Form n => P.coeff d) hp
  have ca (u v : Form n) : (u + v).coeff d = u.coeff d + v.coeff d := rfl
  have fe := Finsupp.sum_fintype d (fun _ r => r) (fun _ => rfl)
  simp only [coeff_sum_X_pow_of_fintype, fe, ht, ite_true, ca, coeff_C_mul, hz, add_zero] at he
  rw [Finsupp.multinomial_of_support_subset (Finset.subset_univ d.support)]
  exact he.symm

theorem weight {m : ℕ} (b : Fin n →₀ ℕ) (hb : b ∈ (layer n m).support) :
    ∑ i, b i = 7*m + 3 := by
  rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
  exact pure_layer n m (mem_support_iff.mp hb)

theorem expand (v : Fin n → A) (m : ℕ) :
    divided v ^ m * (∑ i, v i)^3 =
      ∑ b ∈ (layer n m).support, ((layer n m).coeff b : A) * ∏ i, v i ^ b i := by
  rw [← evaluate v m]
  have h := congrArg (eval₂Hom (Int.castRingHom A) v) (as_sum (layer n m))
  rw [map_sum] at h
  refine h.trans (Finset.sum_congr rfl fun b _ => ?_)
  rw [eval₂Hom_monomial, Finsupp.prod_fintype b (fun i k => v i ^ k) (fun _ => pow_zero _)]
  rfl

theorem integrate (I : A →+ B) (v : Fin n → A) (m : ℕ) (x : A) :
    I (x * (divided v ^ m * (∑ i, v i)^3)) =
      ∑ b ∈ (layer n m).support, ((layer n m).coeff b : B) * I (x * ∏ i, v i ^ b i) := by
  rw [expand, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_left_comm, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]

theorem integrate_one (I : A →+ B) (v : Fin n → A) (x : A) (a : Fin n →₀ ℕ)
    (h : ∀ b : Fin n →₀ ℕ, ∑ i, b i = 24 → b ≠ a → I (x * ∏ i, v i ^ b i) = 0) :
    I (x * (divided v ^ 3 * (∑ i, v i)^3)) =
      ((layer n 3).coeff a : B) * I (x * ∏ i, v i ^ a i) := by
  rw [integrate, Finset.sum_eq_single a]
  · intro b hb hba
    rw [h b (weight b hb) hba, mul_zero]
  · intro ha
    rw [notMem_support_iff.mp ha, Int.cast_zero, zero_mul]

def shape : Fin 6 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![5,2,5,5,2,5]

def balanced : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => 6)

theorem shape_sum : ∑ i, shape i = 24 := by
  simp only [Fin.sum_univ_succ]
  rfl

theorem balanced_sum : ∑ i, balanced i = 24 := by
  simp only [Fin.sum_univ_succ]
  rfl

theorem shape_bound (i : Fin 6) : shape i < 6 := by
  fin_cases i <;> decide +kernel

theorem shape_number : (layer 6 3).coeff shape = 2180853911808 := by
  have h := coefficient shape (fun i => (shape_bound i).trans (by decide)) shape_sum
  rw [Nat.multinomial, shape_sum] at h
  simp only [Fin.prod_univ_succ] at h
  exact mul_left_cancel₀ (by decide : (7 : ℤ)^3 ≠ 0) (h.trans (by decide +kernel))

theorem balanced_number : (layer 4 3).coeff balanced = 6731030592 := by
  have h := coefficient balanced (fun _ => show 6 < 7 by decide) balanced_sum
  rw [Nat.multinomial, balanced_sum] at h
  simp only [Fin.prod_univ_succ] at h
  exact mul_left_cancel₀ (by decide : (7 : ℤ)^3 ≠ 0) (h.trans (by decide +kernel))

theorem shape_mod [CharP B 7] : ((layer 6 3).coeff shape : B) = 5 := by
  rw [shape_number, ← Int.cast_ofNat (R := B) 5, CharP.intCast_eq_intCast B 7]
  decide +kernel

theorem balanced_mod [CharP B 7] : ((layer 4 3).coeff balanced : B) = 6 := by
  rw [balanced_number, ← Int.cast_ofNat (R := B) 6, CharP.intCast_eq_intCast B 7]
  decide +kernel

end
end Power.Carry

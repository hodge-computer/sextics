import HodgeComputer.Constructions.Cartier.PowerHasse
import HodgeComputer.Constructions.Cartier.PowerGauss
import HodgeComputer.Constructions.DoubleOctic.Differential

/-!
# Divided derivatives in a regular system of parameters

At each order we subtract a derivation with the same values on the original
variables. The product rule puts the resulting error in the subring. Passing
from one system of coordinates to the other only requires the inverse
Jacobian at first order.
-/

namespace Power.Place
open Power.Hasse DoubleOctic.Differential MvPolynomial
noncomputable section

variable {σ L S : Type*} [Field L] [CommRing S] [IsDomain S]
    [Algebra (MvPolynomial σ ℚ) L]

@[simp] theorem fromInt_C (a : ℤ) : fromInt σ L (C a) = (a : L) := by
  rw [show C (σ := σ) a = (a : MvPolynomial σ ℤ) from map_intCast C a, map_intCast]

@[simp] theorem fromInt_X (i : σ) : fromInt σ L (X i) = variableAt L i := by
  simp only [fromInt, RingHom.comp_apply, MvPolynomial.algebraMap_def, MvPolynomial.map_X,
    variableAt]

variable (v : MvPolynomial σ ℤ →+* S)
local notation "B" => ringAt (fromInt σ L) v

theorem var_mem (i : σ) : variableAt L i ∈ B := by
  rw [← fromInt_X]
  exact regular _ _ _

variable [IsFractionRing (MvPolynomial σ ℚ) L]

theorem partial_reg (g : L → L) (hg : ∀ a : ℤ, g a = 0)
    (ha : ∀ x y, g (x + y) = g x + g y)
    (hm : ∀ x ∈ B, ∀ y ∈ B, g (x * y) - x * g y - y * g x ∈ B)
    (hx : ∀ i : σ, g (variableAt L i) ∈ B) : ∀ x ∈ B, g x ∈ B := by
  have aux (p : MvPolynomial σ ℤ) : g (fromInt σ L p) ∈ B := by
    induction p using MvPolynomial.induction_on with
    | C c => rw [fromInt_C, hg]; exact (B).zero_mem
    | add p q hp hq => rw [map_add, ha]; exact (B).add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, fromInt_X]
      have hr := regular (fromInt σ L) v p
      have ht := var_mem (L := L) v i
      have h := (B).add_mem ((B).add_mem (hm _ hr _ ht) ((B).mul_mem ht hp)) ((B).mul_mem hr (hx i))
      rwa [sub_add_cancel, sub_add_cancel] at h
  intro x hx'
  obtain ⟨a,b,hb,he⟩ := hx'
  have h := hm x ⟨a,b,hb,he⟩ _ (regular _ _ b)
  rw [he] at h
  have h' := (B).sub_mem ((B).sub_mem (aux a) ((B).mul_mem (show x ∈ B from ⟨a,b,hb,he⟩) (aux b))) h
  rw [sub_sub_cancel] at h'
  have hr := (B).mul_mem (reg_inv (fromInt_injective σ L) hb) h'
  rwa [inv_mul_cancel_left₀ (d_ne (fromInt_injective σ L) hb)] at hr

theorem int_zero (d : Derivation ℤ L L) (n : ℤ) : d n = 0 := by
  simp

theorem stable_first (d : Derivation ℤ L L) (hx : ∀ i : σ, d (variableAt L i) ∈ B) :
    ∀ x ∈ B, d x ∈ B := by
  refine partial_reg v d (int_zero d) (map_add d) ?_ hx
  intro x _ y _
  rw [d.leibniz, smul_eq_mul, smul_eq_mul, add_sub_cancel_left, sub_self]
  exact (B).zero_mem

theorem unique (d : Derivation ℤ L L) (hd : ∀ i : σ, d (variableAt L i) = 0) (x : L) :
    d x = 0 := by
  have h (p : MvPolynomial σ ℤ) : d (fromInt σ L p) = 0 := by
    induction p using MvPolynomial.induction_on with
    | C c => rw [fromInt_C, int_zero]
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | mul_X p i hp => rw [map_mul, fromInt_X, d.leibniz, hp, hd, smul_zero, smul_zero, add_zero]
  obtain ⟨a,b,hb,he⟩ := represent σ L x
  have h' := h a
  rw [← he, d.leibniz, h, smul_zero, zero_add, smul_eq_mul] at h'
  exact (mul_eq_zero.mp h').resolve_left (fun hn => hb ((map_eq_zero_iff _
    (fromInt_injective σ L)).mp hn))

variable [CharZero L]

omit [IsFractionRing (MvPolynomial σ ℚ) L] in
private theorem product_error (d : Derivation ℤ L L) (n : ℕ)
    (hi : ∀ k ≤ n, ∀ x ∈ B, h d k x ∈ B) (x : L) (hx : x ∈ B) (y : L) (hy : y ∈ B) :
    h d (n + 1) (x * y) - x * h d (n + 1) y - y * h d (n + 1) x ∈ B := by
  rw [h_mul, Finset.Nat.sum_antidiagonal_succ, h_origin, add_sub_cancel_left]
  cases n with
  | zero =>
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, h_origin, mul_comm y, sub_self]
    exact (B).zero_mem
  | succ n =>
    rw [Finset.Nat.sum_antidiagonal_succ', h_origin, mul_comm y, add_sub_cancel_left]
    apply (B).sum_mem
    intro ij hij
    have h := Finset.mem_antidiagonal.mp hij
    exact (B).mul_mem (hi _ (by omega) x hx) (hi _ (by omega) y hy)

/-- An integral inverse differential suffices to preserve all divided
iterates of a coordinate derivation. -/
theorem stable {ι : Type*} (y : ι → L) (hy : ∀ i, y i ∈ B)
    (inv : ∀ δ : Derivation ℤ L L, (∀ i, δ (y i) ∈ B) → ∀ j : σ, δ (variableAt L j) ∈ B)
    (d : Derivation ℤ L L) (hd : ∀ i, d (y i) = 0 ∨ d (y i) = 1) : Stable d B := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact fun _ hx => hx
    | succ n =>
      let δ := along (fun i : σ => h d (n + 1) (variableAt L i))
      have he (x : L) (hx : x ∈ B) : h d (n + 1) x - δ x ∈ B := by
        refine partial_reg v (fun z => h d (n + 1) z - δ z) ?_ ?_ ?_ ?_ x hx
        · intro a
          rw [h_const d (int_zero d a), int_zero, sub_zero]
        · intro a b
          rw [h_add, map_add]
          ring
        · intro a ha b hb
          rw [δ.leibniz, smul_eq_mul, smul_eq_mul, show
            h d (n+1) (a*b) - (a * δ b + b * δ a) - a * (h d (n+1) b - δ b) -
              b * (h d (n+1) a - δ a) =
              h d (n+1) (a*b) - a * h d (n+1) b - b * h d (n+1) a by ring]
          exact product_error v d n (fun i hi => ih i (Nat.lt_succ_of_le hi)) a ha b hb
        · intro i
          dsimp [δ]
          rw [along_X, sub_self]
          exact (B).zero_mem
      have hi (i : ι) : h d (n + 1) (y i) ∈ B := by
        rcases hd i with h0 | h1
        · rw [h_const d h0]; exact (B).zero_mem
        · cases n with
          | zero => rw [h_one, h1]; exact (B).one_mem
          | succ n => rw [h_succ, h1, h_const d (by simp), zero_div]; exact (B).zero_mem
      have hj := inv δ (fun i => by
        have ha := (B).sub_mem (hi i) (he _ (hy i))
        rwa [sub_sub_cancel] at ha)
      intro x hx
      have ha := (B).add_mem (he x hx) (stable_first v δ hj x hx)
      rwa [sub_add_cancel] at ha

end
end Power.Place

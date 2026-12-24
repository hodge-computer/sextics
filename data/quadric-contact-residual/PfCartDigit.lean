import Proposal.PfCartSchur

/-!
# Signed coefficient extraction by a single integer substitution

Enclose an integral polynomial between two nonnegative polynomials, using
the sum of their masses at one. Keep an extra bit so rounding recovers
the signed quotient at any specified digit. This variant of polynomial
packing only needs one coefficient.
Prepared with OpenAI Codex assistance.
-/

set_option autoImplicit false

namespace PfaffianCurrent.Pivot.Digit
open Polynomial
noncomputable section

abbrev lift := Polynomial.mapRingHom (Nat.castRingHom ℤ)

def Bound (p : ℤ[X]) (m : ℕ) : Prop :=
  ∃ a b : ℕ[X], p = lift a - lift b ∧ a.eval 1 + b.eval 1 ≤ m

variable {p q : ℤ[X]} {m n : ℕ}

theorem Bound.mono (hp : Bound p m) (h : m ≤ n) : Bound p n := by
  obtain ⟨a,b,ha,hb⟩ := hp
  exact ⟨a,b,ha,hb.trans h⟩

theorem Bound.add (hp : Bound p m) (hq : Bound q n) : Bound (p+q) (m+n) := by
  obtain ⟨a,b,rfl,hm⟩ := hp
  obtain ⟨c,d,rfl,hn⟩ := hq
  refine ⟨a+c,b+d,by rw [map_add,map_add]; abel, ?_⟩
  rw [eval_add, eval_add]
  omega

theorem Bound.neg (hp : Bound p m) : Bound (-p) m := by
  obtain ⟨a,b,rfl,hm⟩ := hp
  exact ⟨b,a,neg_sub _ _,by omega⟩

theorem Bound.sub (hp : Bound p m) (hq : Bound q n) : Bound (p-q) (m+n) :=
  sub_eq_add_neg p q ▸ hp.add hq.neg

theorem Bound.mul (hp : Bound p m) (hq : Bound q n) : Bound (p*q) (m*n) := by
  obtain ⟨a,b,rfl,hm⟩ := hp
  obtain ⟨c,d,rfl,hn⟩ := hq
  refine ⟨a*c+b*d,a*d+b*c,by simp only [map_add, map_mul]; ring, ?_⟩
  simp only [eval_add,eval_mul]
  refine le_trans ?_ (Nat.mul_le_mul hm hn)
  exact le_of_eq (by ring)

theorem zero : Bound 0 0 := ⟨0,0,by simp,by simp⟩
theorem one : Bound 1 1 := ⟨1,0,by simp,by simp⟩
theorem var : Bound X 1 := ⟨X,0,by simp [lift],by simp⟩
theorem integer (z : ℤ) : Bound (z : ℤ[X]) z.natAbs := by
  cases z with
  | ofNat n => exact ⟨n,0,by simp,by simp⟩
  | negSucc n => exact ⟨0, (n+1 : ℕ), by simp, by simp⟩

theorem Bound.pow (hp : Bound p m) (k : ℕ) : Bound (p^k) (m^k) := by
  induction k with
  | zero => simpa using one
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul hp

theorem Bound.sum {ι : Type*} (s : Finset ι) (f : ι → ℤ[X])
    (h : ∀ i, Bound (f i) m) : Bound (∑ i ∈ s, f i) (s.card*m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, add_mul, one_mul, add_comm _ m]
    exact (h a).add ih

theorem Bound.prod {ι : Type*} (s : Finset ι) (f : ι → ℤ[X])
    (h : ∀ i, Bound (f i) m) : Bound (∏ i ∈ s, f i) (m^s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact (h a).mul ih

theorem Bound.det (A : Matrix (Fin 8) (Fin 8) ℤ[X]) (h : ∀ i j, Bound (A i j) m) :
    Bound A.det (40320*m^8) := by
  rw [Matrix.det_apply']
  have hc : Fintype.card (Equiv.Perm (Fin 8)) = 40320 := by
    rw [Fintype.card_perm, Fintype.card_fin]; decide
  rw [← hc, ← Finset.card_univ]
  apply Bound.sum
  intro σ
  have hu : Bound (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℤ[X]) 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ|hσ
    · simpa [hσ] using one
    · simpa [hσ] using one.neg
  have hv := Bound.prod Finset.univ (fun i => A (σ i) i) (fun i => h (σ i) i)
  simpa using hu.mul hv

theorem split_eval {R : Type*} [CommRing R] (f : R[X]) (x : R) :
    f.eval x = f.coeff 0 + f.divX.eval x * x := by
  have h := congrArg (Polynomial.eval x) f.divX_mul_X_add
  rw [eval_add,eval_mul,eval_C,eval_X,add_comm] at h
  exact h.symm

theorem mass (f : ℕ[X]) : f.eval 1 = f.coeff 0 + f.divX.eval 1 := by
  have h := congrArg (Polynomial.eval 1) f.divX_mul_X_add
  rw [eval_add,eval_mul,eval_C,eval_X,mul_one,add_comm] at h
  exact h.symm

theorem Bound.step (h : Bound p m) : -(m : ℤ) ≤ p.coeff 0 ∧ p.coeff 0 ≤ m ∧ Bound p.divX m := by
  obtain ⟨a,b,rfl,hm⟩ := h
  rw [mass a, mass b] at hm
  have eq (i : ℕ) : (lift a - lift b).coeff i = (a.coeff i : ℤ) - b.coeff i := by
    simp [lift, coeff_map]
  rw [eq]
  refine ⟨by omega, by omega, a.divX,b.divX, ?_, by omega⟩
  ext i
  rw [coeff_divX, eq]
  simp [lift, coeff_map, coeff_divX]

def digit (B : ℤ) (k : ℕ) (z : ℤ) : ℤ :=
  ((2*z + B^k) / (2*B^k) + B/2) % B - B/2

theorem lower (B : ℤ) (hb : 2*(m:ℤ)+1 < B) (k : ℕ) (h : Bound p m) :
    ∃ f : ℤ[X], Bound f m ∧ f.coeff 0 = p.coeff k ∧
    -B^k < 2*(p.eval B - f.eval B * B^k) ∧ 2*(p.eval B - f.eval B * B^k) < B^k := by
  induction k generalizing p with
  | zero => exact ⟨p,h,rfl,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨h₁,h₂,h₃⟩ := h.step
    obtain ⟨f,hf,hc,hl,hr⟩ := ih h₃
    refine ⟨f,hf,by rw [hc, coeff_divX], ?_⟩
    have he : 2*(p.eval B - f.eval B * B^(k+1)) =
        2*p.coeff 0 + 2*(p.divX.eval B - f.eval B * B^k)*B := by
      rw [split_eval p, pow_succ]
      ring
    rw [he, pow_succ]
    have hh := mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt hl) (show 0 ≤ B by omega)
    have hj := mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt hr) (show 0 ≤ B by omega)
    rw [add_mul, one_mul, neg_mul] at hh
    rw [add_mul, one_mul] at hj
    omega

theorem digit_eq (B : ℤ) (hb : 2*(m:ℤ)+1 < B) (k : ℕ) (h : Bound p m) :
    digit B k (p.eval B) = p.coeff k := by
  obtain ⟨f,hf,hc,hl,hr⟩ := lower B hb k h
  obtain ⟨h₁,h₂,_⟩ := hf.step
  have hp : 0 < B := by omega
  have hd : (2*p.eval B + B^k) / (2*B^k) = f.eval B := by
    rw [Int.ediv_eq_iff_of_pos (by positivity)]
    constructor <;> linarith
  rw [digit, hd, split_eval, ← hc, add_right_comm, Int.add_mul_emod_self_right,
    Int.emod_eq_of_lt (by omega) (by omega)]
  omega

end
end PfaffianCurrent.Pivot.Digit

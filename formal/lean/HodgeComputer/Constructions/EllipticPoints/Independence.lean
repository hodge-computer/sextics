import HodgeComputer.Constructions.EllipticPoints.Basic

/-!
# Independence in the even part of elliptic Hermite reduction

At a pole of order n > 0 the operator on y times a rational function has
order n + 1 off the branch locus and order n on the branch locus. Thus it
cannot have just simple poles off the branch locus and no other poles.
At infinity the top coefficient is multiplied by 3 + 2n and shifted by two.
-/

noncomputable section
namespace EllipticPoints
open RatFunc
open scoped Polynomial

variable {K : Type} [Field K] [CharZero K]
local notation "R" => RatFunc K
local notation "ι" => algebraMap K[X] (RatFunc K)
local notation "∂" => Polynomial.derivative

namespace Pole

omit [CharZero K] in
private theorem coord_ne (t : K) : (X : R) - C t ≠ 0 := by
  simpa only [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C] using
    RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero t)

private theorem dx_poly (dx : Derivation ℚ R R)
    (hX : dx X = 1) (hC : ∀ a : K, dx (C a) = 0) (p : K[X]) :
    dx (ι p) = ι (∂ p) := by
  induction p using Polynomial.induction_on with
  | C a => simp [hC]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, Polynomial.derivative_mul, Polynomial.derivative_X, map_mul,
      Derivation.leibniz, RatFunc.algebraMap_X, hX, ih]
    simp only [smul_eq_mul, map_add, map_mul, map_one, RatFunc.algebraMap_X]
    ring

variable {t A B : K} {f g : RatFunc K}

section
omit [CharZero K]
/-- A rational function takes a specified value at a point, with no pole there. -/
def Value (t : K) (f : R) (a : K) : Prop :=
  ∃ p q : K[X], q.eval t ≠ 0 ∧ f * ι q = ι p ∧ p.eval t = a * q.eval t

theorem Value.unique (ha : Value t f A) (hb : Value t f B) : A = B := by
  obtain ⟨p, q, hq, hf, hp⟩ := ha
  obtain ⟨u, v, hv, hg, hu⟩ := hb
  have h : p * v = u * q := by
    apply RatFunc.algebraMap_injective K
    rw [map_mul, map_mul, ← hf, ← hg]
    ring
  have ev := congrArg (Polynomial.eval t) h
  rw [Polynomial.eval_mul, Polynomial.eval_mul, hp, hu] at ev
  apply mul_right_cancel₀ (mul_ne_zero hq hv)
  linear_combination ev

private theorem Value.poly (t : K) (p : K[X]) : Value t (ι p) (p.eval t) :=
  ⟨p, 1, by simp, by simp, by simp⟩

theorem Value.coord (t : K) : Value t X t := by
  simpa using Value.poly t Polynomial.X

theorem Value.const (t a : K) : Value t (C a) a := by
  simpa using Value.poly t (Polynomial.C a)

private theorem Value.nat (t : K) (n : ℕ) : Value t n n := by
  simpa using Value.const t (n : K)

theorem Value.add (ha : Value t f A) (hb : Value t g B) : Value t (f + g) (A + B) := by
  obtain ⟨p, q, hq, hf, hp⟩ := ha
  obtain ⟨u, v, hv, hg, hu⟩ := hb
  refine ⟨p * v + u * q, q * v, ?_, ?_, ?_⟩
  · rw [Polynomial.eval_mul]; exact mul_ne_zero hq hv
  · rw [map_add, map_mul, map_mul, map_mul, ← hf, ← hg]
    ring
  · simp only [Polynomial.eval_mul, Polynomial.eval_add, hp, hu]
    ring

theorem Value.sub (ha : Value t f A) (hb : Value t g B) : Value t (f - g) (A - B) := by
  obtain ⟨p, q, hq, hf, hp⟩ := ha
  obtain ⟨u, v, hv, hg, hu⟩ := hb
  refine ⟨p * v - u * q, q * v, ?_, ?_, ?_⟩
  · rw [Polynomial.eval_mul]; exact mul_ne_zero hq hv
  · rw [map_sub, map_mul, map_mul, map_mul, ← hf, ← hg]
    ring
  · simp only [Polynomial.eval_mul, Polynomial.eval_sub, hp, hu]
    ring

theorem Value.mul (ha : Value t f A) (hb : Value t g B) : Value t (f * g) (A * B) := by
  obtain ⟨p, q, hq, hf, hp⟩ := ha
  obtain ⟨u, v, hv, hg, hu⟩ := hb
  refine ⟨p * u, q * v, ?_, ?_, ?_⟩
  · rw [Polynomial.eval_mul]; exact mul_ne_zero hq hv
  · rw [map_mul, map_mul, ← hf, ← hg]
    ring
  · simp only [Polynomial.eval_mul, hp, hu]
    ring

theorem Value.pow (ha : Value t f A) (n : ℕ) : Value t (f^n) (A^n) := by
  induction n with
  | zero => simpa using Value.const t 1
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul ha

private theorem Value.div (ha : Value t f A) (hb : Value t g B) (hB : B ≠ 0) :
    Value t (f / g) (A / B) := by
  obtain ⟨p, q, hq, hf, hp⟩ := ha
  obtain ⟨u, v, hv, hg, hu⟩ := hb
  have h₁ : u.eval t ≠ 0 := by rw [hu]; exact mul_ne_zero hB hv
  have h₂ : g ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hg
    have := (RatFunc.algebraMap_injective K) (hg.symm.trans (map_zero ι).symm)
    simp [this] at h₁
  refine ⟨p * v, q * u, ?_, ?_, ?_⟩
  · rw [Polynomial.eval_mul]; exact mul_ne_zero hq h₁
  · rw [map_mul, map_mul, ← hf, ← hg]
    field_simp
  · rw [Polynomial.eval_mul, Polynomial.eval_mul, hp, hu]
    field_simp

private theorem Value.sum {s : Finset K} {F : K → R} {a : K → K}
    (h : ∀ j ∈ s, Value t (F j) (a j)) : Value t (∑ j ∈ s, F j) (∑ j ∈ s, a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Value.const t 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

end

theorem Value.deriv (ha : Value t f A) (dx : Derivation ℚ R R)
    (hX : dx X = 1) (hC : ∀ a : K, dx (C a) = 0) : ∃ b, Value t (dx f) b := by
  obtain ⟨p, q, hq, hf, _⟩ := ha
  have h := congrArg dx hf
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, dx_poly dx hX hC, dx_poly dx hX hC] at h
  have hf' : dx f * ι (q ^ 2) = ι (∂ p * q - p * ∂ q) := by
    rw [map_pow, map_sub, map_mul, map_mul, ← hf]
    linear_combination ι q * h
  have hq' : (q ^ 2).eval t ≠ 0 := by rw [Polynomial.eval_pow]; exact pow_ne_zero _ hq
  exact ⟨_, _, _, hq', hf', (div_mul_cancel₀ _ hq').symm⟩

section
omit [CharZero K]

private theorem Value.uniformizer (t : K) : Value t (X - C t) 0 := by
  simpa using (Value.coord t).sub (Value.const t t)

private theorem Value.simple [DecidableEq K] (t a b : K) (s : Finset K) (c : K → K) :
    Value t ((X - C t) * (C a + C b * X + ∑ j ∈ s, C (c j) / (X - C j)))
      (if t ∈ s then c t else 0) := by
  have hl := (Value.uniformizer t).mul
    ((Value.const t a).add ((Value.const t b).mul (Value.coord t)))
  have hr : Value t (∑ j ∈ s, (X - C t) * (C (c j) / (X - C j)))
      (∑ j ∈ s, if t = j then c j else 0) := by
    refine Value.sum fun j _ ↦ ?_
    by_cases h : t = j
    · subst j
      rw [ite_eq_left rfl, mul_div_cancel₀ _ (coord_ne t)]
      exact Value.const _ _
    · rw [ite_eq_right h]
      simpa only [zero_mul] using (Value.uniformizer t).mul
        ((Value.const t (c j)).div ((Value.coord t).sub (Value.const t j)) (sub_ne_zero.mpr h))
  rw [mul_add, Finset.mul_sum]
  simpa using hl.add hr

private theorem Value.off (t a b : K) (s : Finset K) (c : K → K) (ht : t ∉ s) :
    ∃ u, Value t (C a + C b * X + ∑ j ∈ s, C (c j) / (X - C j)) u := by
  have hl := (Value.const t a).add ((Value.const t b).mul (Value.coord t))
  have hr : Value t (∑ j ∈ s, C (c j) / (X - C j)) (∑ j ∈ s, c j / (t - j)) := by
    refine Value.sum fun j hj ↦ ?_
    exact (Value.const t (c j)).div ((Value.coord t).sub (Value.const t j))
      (sub_ne_zero.mpr (by rintro rfl; contradiction))
  exact ⟨_, hl.add hr⟩

theorem pole_unit (h : R) (t : K) (ht : h.denom.IsRoot t) :
    ∃ n : ℕ, 0 < n ∧ ∃ u ≠ 0, Value t ((X - C t)^n * h) u := by
  obtain ⟨q, hq, hq'⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ h.denom_ne_zero t
  have hv : q.eval t ≠ 0 := mt Polynomial.dvd_iff_isRoot.mpr hq'
  have hu : h.num.eval t ≠ 0 := by
    have hp := h.isCoprime_num_denom.map (Polynomial.evalRingHom t)
    change IsCoprime (h.num.eval t) (h.denom.eval t) at hp
    change h.denom.eval t = 0 at ht
    rw [ht] at hp
    exact (hp.isUnit_of_dvd (dvd_zero _)).ne_zero
  refine ⟨_, (Polynomial.rootMultiplicity_pos h.denom_ne_zero).mpr ht,
    _, div_ne_zero hu hv, h.num, q, hv, ?_, (div_mul_cancel₀ _ hv).symm⟩
  have hh := (div_eq_iff (RatFunc.algebraMap_ne_zero h.denom_ne_zero)).mp h.num_div_denom
  rw [hq, map_mul, map_pow, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C] at hh
  rw [hh]
  ring

end

theorem Value.scaled_deriv (dx : Derivation ℚ R R)
    (hX : dx X = 1) (hC : ∀ a : K, dx (C a) = 0)
    (n : ℕ) (hn : 0 < n) (ha : Value t ((X - C t)^n * f) A) :
    Value t ((X - C t)^(n+1) * dx f) (-(n : K) * A) := by
  obtain ⟨v, hv⟩ := ha.deriv dx hX hC
  have hder : (X - C t)^(n+1) * dx f =
      (X - C t) * dx ((X - C t)^n * f) - (n : R) * ((X - C t)^n * f) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [Derivation.leibniz, Derivation.leibniz_pow, map_sub, hX, hC, sub_zero, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, nsmul_eq_mul, Nat.succ_sub_one, pow_succ, pow_succ]
    ring
  rw [hder]
  simpa only [zero_mul, zero_sub, neg_mul] using ((Value.uniformizer t).mul hv).sub ((Value.nat t n).mul ha)

private theorem no_pole (dx : Derivation ℚ R R)
    (hX : dx X = 1) (hC : ∀ a : K, dx (C a) = 0)
    (h : R) (a b : K) (s : Finset K) (c : K → K)
    (hs : ∀ j ∈ s, j^3 + 1 ≠ 0)
    (he : op dx h = C a + C b * X + ∑ j ∈ s, C (c j) / (X - C j))
    (t : K) (ht : h.denom.IsRoot t) : False := by
  classical
  obtain ⟨n, hn, u, hu, hv⟩ := pole_unit h t ht
  have hd := Value.scaled_deriv dx hX hC n hn hv
  have v2 : Value t 2 2 := by simpa using Value.nat t 2
  have v3 : Value t 3 3 := by simpa using Value.nat t 3
  have vx := Value.coord t
  have hfirst := (v3.mul (vx.pow 2)).mul hv
  have hz : Value t ((X - C t)^n) 0 := by
    simpa [zero_pow hn.ne'] using (Value.uniformizer t).pow n
  by_cases hbr : t^3 + 1 = 0
  · have ht' : t ∉ s := fun hts ↦ hs t hts hbr
    obtain ⟨_, hr⟩ := Value.off t a b s c ht'
    rw [← he] at hr
    have ht0 : t ≠ 0 := by rintro rfl; simp at hbr
    have hfac : (X : R)^3 + 1 = (X - C t) * (X^2 + X * C t + C t^2) := by
      have hh := congrArg (RatFunc.C (K := K)) hbr
      rw [map_add, map_pow, map_zero, map_one] at hh
      linear_combination hh
    have hscale : (X - C t)^n * op dx h =
        3 * X^2 * ((X - C t)^n * h) +
        2 * (X^2 + X * C t + C t^2) * ((X - C t)^(n+1) * dx h) := by
      rw [op, hfac, pow_succ]
      ring
    have hright := hz.mul hr
    rw [hscale, zero_mul] at hright
    have vt := Value.const t t
    have hleft := hfirst.add ((v2.mul (((vx.pow 2).add (vx.mul vt)).add (vt.pow 2))).mul hd)
    have hneq : 1 - 2 * (n : K) ≠ 0 := by
      apply sub_ne_zero.mpr
      intro eq
      norm_cast at eq
      omega
    apply mul_ne_zero (mul_ne_zero (mul_ne_zero (show (3 : K) ≠ 0 by norm_num)
      (pow_ne_zero 2 ht0)) hneq) hu
    linear_combination hleft.unique hright
  · have hr := Value.simple t a b s c
    rw [← he] at hr
    have v1 : Value t 1 1 := by simpa using Value.const t 1
    have hscale : (X - C t)^n * ((X - C t) * op dx h) =
        (X - C t) * (3 * X^2 * ((X - C t)^n * h)) +
        2 * (X^3 + 1) * ((X - C t)^(n+1) * dx h) := by
      rw [op, pow_succ]
      ring
    have hright := hz.mul hr
    rw [hscale, zero_mul] at hright
    have hleft := ((Value.uniformizer t).mul hfirst).add ((v2.mul ((vx.pow 3).add v1)).mul hd)
    have heq := hleft.unique hright
    rw [zero_mul, zero_add] at heq
    exact mul_ne_zero (mul_ne_zero (by norm_num) hbr)
      (mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne')) hu) heq

open Polynomial in
private theorem no_affine (p : K[X]) (a b : K)
    (he : Polynomial.C 3 * (Polynomial.X^2 * p) +
      Polynomial.C 2 * (Polynomial.X^2 * (Polynomial.X * ∂ p) + ∂ p) =
      Polynomial.C a + Polynomial.C b * Polynomial.X) :
    a = 0 ∧ b = 0 := by
  have hp : p = 0 := by
    by_contra hp
    have hcoeff (n : ℕ) : (Polynomial.X * ∂ p).coeff n = p.coeff n * n := by
      cases n with
      | zero => simp
      | succ n => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]
    have ht := congrArg (fun q : K[X] ↦ q.coeff (p.natDegree + 2)) he
    have hp' : (∂ p).coeff (p.natDegree + 2) = 0 := by
      rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow_mul, hcoeff, hp',
      coeff_C, coeff_X, show p.natDegree + 2 ≠ 0 by omega, show 1 ≠ p.natDegree + 2 by omega,
      ite_false, coeff_natDegree] at ht
    have hne : (3 : K) + 2 * p.natDegree ≠ 0 := by
      exact_mod_cast (show 3 + 2 * p.natDegree ≠ 0 by omega)
    apply mul_ne_zero hne (leadingCoeff_ne_zero.mpr hp)
    linear_combination ht
  subst p
  have h0 := congrArg (fun q : K[X] ↦ q.coeff 0) he
  have h1 := congrArg (fun q : K[X] ↦ q.coeff 1) he
  exact ⟨by simpa using h0.symm, by simpa using h1.symm⟩

end Pole

open Pole in
/-- Uniqueness of the affine and non-branch simple-pole terms modulo the even
elliptic derivative. No choice of square roots for the pole coordinates is needed. -/
theorem independent [IsAlgClosed K] (dx : Derivation ℚ R R)
    (hX : dx X = 1) (hC : ∀ a : K, dx (C a) = 0)
    (h : R) (a b : K) (s : Finset K) (c : K → K)
    (hs : ∀ t ∈ s, t^3 + 1 ≠ 0)
    (he : op dx h = C a + C b * X + ∑ t ∈ s, C (c t) / (X - C t)) :
    a = 0 ∧ b = 0 ∧ ∀ t ∈ s, c t = 0 := by
  classical
  have hden : h.denom = 1 := by
    apply h.monic_denom.natDegree_eq_zero.mp
    apply Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr
    by_contra hdeg
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root h.denom (ne_of_not_le hdeg)
    exact no_pole dx hX hC h a b s c hs he t ht
  have hh : ι h.num = h := by simpa [hden] using h.num_div_denom
  let p := h.num
  let q : K[X] := Polynomial.C 3 * (Polynomial.X^2 * p) +
    Polynomial.C 2 * (Polynomial.X^2 * (Polynomial.X * ∂ p) + ∂ p)
  have hop : ι q = op dx h := by
    change ι p = h at hh
    rw [op, ← hh, dx_poly dx hX hC]
    simp only [q, map_add, map_mul, map_pow, RatFunc.algebraMap_X,
      map_ofNat]
    ring
  have hc : ∀ t ∈ s, c t = 0 := by
    intro t ht
    have hv := Value.simple t a b s c
    rw [ite_eq_left ht, ← he, ← hop] at hv
    simpa using hv.unique ((Value.uniformizer t).mul (Value.poly t q))
  have hz : (∑ t ∈ s, C (c t) / (X - C t)) = 0 :=
    Finset.sum_eq_zero fun t ht ↦ by rw [hc t ht, map_zero, zero_div]
  rw [hz, add_zero] at he
  have hab := no_affine p a b (by
    apply RatFunc.algebraMap_injective K
    change ι q = _
    rw [hop, he, map_add, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_C,
      RatFunc.algebraMap_X])
  exact ⟨hab.1, hab.2, hc⟩

end EllipticPoints

import Proposal.PfCartDet
import Mathlib.RingTheory.MvPolynomial.Expand

/-!
# Coefficient extraction by six spatial derivatives

After six derivatives in each variable the coefficient at a multiple
of seven is obtained from the coefficient six steps higher in each
variable. There are six spatial variables, so the signs cancel.

Adapted from the corresponding PowerExtract module of short-power-five.
Prepared with OpenAI Codex assistance.
-/

namespace Power.Extract
open MvPolynomial DoubleOctic.Directions DoubleOctic.Homotopy Power.Eight Power.CartierDet
noncomputable section

abbrev Exp := Fin 6 →₀ ℕ
abbrev Poly (K : Type*) [CommRing K] := MvPolynomial (Fin 6) K

def shifted (a : Exp) (l : List (Fin 6)) : Exp :=
  Finsupp.equivFunOnFinite.symm fun i => 7 * a i + if i ∈ l then 6 else 0

theorem shifted_apply (a : Exp) (l : List (Fin 6)) (i : Fin 6) :
    shifted a l i = 7 * a i + if i ∈ l then 6 else 0 := rfl

theorem shifted_nil (a : Exp) : shifted a [] = (7 : ℕ) • a := by
  ext
  simp [shifted_apply, Finsupp.smul_apply, smul_eq_mul]

theorem shifted_cons (a : Exp) (l : List (Fin 6)) (i : Fin 6) (hi : i ∉ l) :
    shifted a (i::l) = shifted a l + Finsupp.single i 6 := by
  ext j
  by_cases h : j = i
  · simp [shifted_apply, h, hi]
  · simp [shifted_apply, h, Finsupp.single_eq_of_ne h]

variable {K : Type*} [CommRing K] (d e : Derivation ℤ K K)

/-- The coefficient formula of DoubleOctic.Projection over a commutative ring. -/
theorem vertical_coeff (a : Exp) (p : Poly K) : (vertical d p).coeff a = d (p.coeff a) := by
  induction p using MvPolynomial.induction_on' with
  | monomial b c =>
    have h : vertical d (monomial b (1 : K)) = 0 := by
      have hm := vertical_map_zero (K := ℤ) d (fun n => d.map_algebraMap n) (monomial b 1)
      rwa [map_monomial, map_one] at hm
    have hv : vertical d (monomial b c) = monomial b (d c) := by
      rw [show monomial b c = C c * monomial b 1 by rw [C_mul_monomial, mul_one],
        Derivation.leibniz, vertical_C, h, smul_zero, zero_add, smul_eq_mul, mul_comm,
        C_mul_monomial, mul_one]
    rw [hv]
    by_cases h : b = a <;> simp [coeff_monomial, h]
  | add p q hp hq =>
    rw [map_add]
    change (vertical d p).coeff a + (vertical d q).coeff a = d (p.coeff a + q.coeff a)
    rw [map_add, hp, hq]

theorem vertical_iter (a : Exp) (p : Poly K) (n : ℕ) :
    (((vertical d)^[n]) p).coeff a = (d^[n]) (p.coeff a) := by
  have hs : Function.Semiconj (fun q : Poly K => q.coeff a) (vertical d) d := vertical_coeff d a
  exact hs.iterate_right n p

variable [CharP K 7]

omit [CharP K 7] in
theorem partial_coeff (i : Fin 6) (m : Exp) (p : Poly K) :
    (partialD K i p).coeff m = p.coeff (m + Finsupp.single i 1) * ((m i : K) + 1) :=
  coeff_pderiv _ _

theorem partial_six (i : Fin 6) (m : Exp) (h : (m i : K) = 0) (p : Poly K) :
    (((partialD K i)^[6]) p).coeff m = -p.coeff (m + Finsupp.single i 6) := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, partial_coeff,
    Finsupp.add_apply, Finsupp.single_eq_same, Nat.cast_add, h, Nat.cast_one,
    add_assoc, ← Finsupp.single_add, Nat.reduceAdd]
  grind only

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem frobenius_coeff (p : Poly K) (a : Exp) :
    (p^7).coeff ((7 : ℕ) • a) = (p.coeff a)^7 := by
  rw [← map_frobenius_expand 7, coeff_map, coeff_expand_smul 7 (by decide), frobenius_def]

def axes (l : List (Fin 6)) : List (Fin 8) := l.map fun i => i.castSucc.castSucc

def order : List (Fin 8) := Fin.last 7 :: (Fin.last 6).castSucc :: axes (List.finRange 6)

theorem order_nodup : order.Nodup := by decide +kernel
theorem order_mem : ∀ i, i ∈ order := by decide +kernel

theorem spatial (l : List (Fin 6)) (hn : l.Nodup) (p : Poly K) (a : Exp) :
    (sweep (eight d e) (axes l) p).coeff ((7 : ℕ) • a) =
      (-1 : K)^l.length * p.coeff (shifted a l) := by
  induction l generalizing p with
  | nil =>
    change p.coeff _ = _
    rw [shifted_nil, List.length_nil, pow_zero, one_mul]
  | cons i l ih =>
    rw [List.nodup_cons] at hn
    have hz : (shifted a l i : K) = 0 := by
      simp only [shifted_apply, hn.1, ite_false, add_zero, Nat.cast_mul, CharP.cast_eq_zero K 7,
        zero_mul]
    have hh := sweep_cons (eight d e) i.castSucc.castSucc (axes l) p
    rw [eight_spatial] at hh
    change (sweep (eight d e) (i.castSucc.castSucc :: axes l) p).coeff _ = _
    rw [hh, ih hn.2]
    refine (congrArg ((-1 : K)^l.length * ·) (partial_six i _ hz p)).trans ?_
    rw [shifted_cons _ _ _ hn.1, List.length_cons, pow_succ,
      mul_neg_one, neg_mul, mul_neg]

variable (hd : ∀ x, (d^[7]) x = 0) (he : ∀ x, (e^[7]) x = 0)

include hd he in
theorem eight_nil (i : Fin 8) (p : Poly K) : ((eight d e i)^[7]) p = 0 := by
  cases i using Fin.lastCases
  · rw [eight_second]
    ext a
    rw [vertical_iter, he]
    rfl
  rename_i i
  cases i using Fin.lastCases
  · rw [eight_first]
    ext a
    rw [vertical_iter, hd]
    rfl
  rename_i i
  rw [eight_spatial]
  induction p using MvPolynomial.induction_on with
  | C c => simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
      partialD_C, map_zero]
  | add p q hp hq => exact seventh_add (partialD K i) hp hq
  | mul_X p j hp =>
    have hx : partialD K i (partialD K i (X j)) = 0 := by simp [apply_ite]
    exact seventh_mul hx hp

attribute [local irreducible] sweep

def integral (a : Exp) : Poly K →+ K :=
  (coeffAddMonoidHom ((7 : ℕ) • a)).comp (sweep (eight d e) order)

omit [CharP K 7] in
theorem integral_def (a : Exp) (p : Poly K) :
    integral d e a p = (sweep (eight d e) order p).coeff ((7 : ℕ) • a) := by
  unfold integral
  rw [AddMonoidHom.comp_apply]
  rw [coeffAddMonoidHom_apply]

theorem integral_apply (a : Exp) (p : Poly K) :
    integral d e a p = (d^[6]) ((e^[6]) (p.coeff (shifted a (List.finRange 6)))) := by
  have h := sweep_cons (eight d e) (Fin.last 7)
    ((Fin.last 6).castSucc :: axes (List.finRange 6)) p
  rw [eight_second] at h
  have h' := sweep_cons (eight d e) (Fin.last 6).castSucc
    (axes (List.finRange 6)) (((vertical e)^[6]) p)
  rw [eight_first] at h'
  rw [integral_def, order, h]
  refine (congrArg (fun q : Poly K => q.coeff ((7 : ℕ) • a)) h').trans ?_
  rw [spatial _ _ _ (List.nodup_finRange _), show (List.finRange 6).length = 6 from rfl,
    show (-1 : K)^6 = 1 by ring, one_mul]
  let z := shifted a (List.finRange 6)
  let q := ((vertical e)^[6]) p
  have hd' := vertical_iter d z q 6
  have he' := vertical_iter e z p 6
  exact hd'.trans (congrArg (d^[6]) he')

variable (hc : Function.Commute d e)

include hc hd he in
theorem exactness (a : Exp) (i : Fin 8) (p : Poly K) :
    integral d e a (eight d e i p) = 0 := by
  have h := sweep_exact (eight d e) (eight_commute hc) (eight_nil d e hd he) order
    (order_mem i) p
  rw [integral_def]
  exact congrArg (fun q : Poly K => q.coeff ((7 : ℕ) • a)) h

include hc hd he in
theorem extract (a : Exp) (Y : Fin 8 → Poly K) :
    integral d e a ((jac (eight d e) Y).det * ∏ i, Y i ^ 6) =
      ((jac (eight d e) Y).det.coeff a)^7 := by
  have h := determinant (eight d e) (eight_commute hc) (eight_nil d e hd he)
    order order_nodup order_mem Y
  rw [show order.length = 8 by rfl, show (-1 : Poly K)^8 = 1 by ring, one_mul] at h
  rw [mul_comm, integral_def]
  exact (congrArg (fun q : Poly K => q.coeff ((7 : ℕ) • a)) h).trans (frobenius_coeff _ _)

end
end Power.Extract

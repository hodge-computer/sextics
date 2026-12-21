import HodgeTarget
import HodgeComputer.Constructions.ResidueCalculus.HypersurfaceDomain
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Proposal.KleinCross
import HodgeComputer.Constructions.DoubleOctic.Lift

/-!
# Primality from a plane section

Set X₀ = 1 and Y = 0, keeping X₁ and X₂. The resulting polynomial
is Eisenstein in X₁ at the prime X₂. It retains degree six on the line
X₁ = X₂. Thus a factor that specializes to a unit was constant already.
The plane section and degree checks are due to fqlx.
Prepared with OpenAI Codex.
-/

namespace KleinPlane

noncomputable section
open scoped Polynomial
open HodgeSubmission

section Restriction
open MvPolynomial

variable {k S ι : Type*} [Field k] [CommRing S]

theorem degree_bound (f : MvPolynomial ι k →+* k[X])
    (hc : ∀ a, f (C a) = Polynomial.C a)
    (hx : ∀ i, (f (X i)).natDegree ≤ 1) (p : MvPolynomial ι k) :
    (f p).natDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [monomial_eq, map_mul, hc, Finsupp.prod, map_prod]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have h : Finsupp.degree m ≤ p.totalDegree := le_totalDegree hm
  rw [Finsupp.degree_apply] at h
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) h
  rw [map_pow, Polynomial.natDegree_pow]
  simpa only [mul_one] using Nat.mul_le_mul_left (m i) (hx i)

theorem unit_lifts (f : MvPolynomial ι k →+* k[X])
    (hc : ∀ a, f (C a) = Polynomial.C a)
    (hx : ∀ i, (f (X i)).natDegree ≤ 1) {p q : MvPolynomial ι k}
    (hn : p*q ≠ 0) (hd : (f (p*q)).natDegree = (p*q).totalDegree)
    (hu : IsUnit (f p)) : IsUnit p := by
  have hp := left_ne_zero_of_mul hn
  rw [map_mul, totalDegree_mul_of_isDomain hp (right_ne_zero_of_mul hn)] at hd
  have h := Polynomial.natDegree_mul_le (p := f p) (q := f q)
  rw [hd, Polynomial.natDegree_eq_zero_of_isUnit hu, zero_add] at h
  have hq := degree_bound f hc hx q
  have he := totalDegree_eq_zero_iff_eq_C.mp (show p.totalDegree = 0 by omega)
  have h0 : p.coeff 0 ≠ 0 := fun h => hp (he.trans (by rw [h, map_zero]))
  exact he.symm ▸ (isUnit_iff_ne_zero.mpr h0).map C

theorem prime_of_section (g : MvPolynomial ι k →+* S) (h : S →+* k[X])
    (hc : ∀ a, (h.comp g) (C a) = Polynomial.C a)
    (hx : ∀ i, ((h.comp g) (X i)).natDegree ≤ 1) (p : MvPolynomial ι k)
    (hir : Irreducible (g p)) (hd : ((h.comp g) p).natDegree = p.totalDegree) :
    Prime p := by
  have hn : p ≠ 0 := fun he => hir.ne_zero (by rw [he, map_zero])
  apply Irreducible.prime
  refine ⟨fun hu => hir.not_isUnit (hu.map g), ?_⟩
  intro a b he
  rcases hir.isUnit_or_isUnit (show g p = g a * g b by rw [he, map_mul]) with ha | hb
  · left
    rw [he] at hn hd
    exact unit_lifts _ hc hx hn hd (ha.map h)
  · right
    rw [he, mul_comm] at hn hd
    exact unit_lifts _ hc hx hn hd (hb.map h)

end Restriction

open Polynomial

def sectionF : ℂ[X][X] :=
  X^5 - C (5*X^2)*X^2 + C (X^5)*X + C X

theorem section_irreducible : Irreducible sectionF := by
  let P : Ideal ℂ[X] := Ideal.span {X}
  have hP : P.IsPrime := (Ideal.span_singleton_prime (by simp)).mpr prime_X
  have hm : sectionF.Monic := by unfold sectionF; monicity <;> norm_num
  have hd : sectionF.natDegree = 5 := by unfold sectionF; compute_degree <;> norm_num
  apply IsEisensteinAt.irreducible _ hP hm.isPrimitive (by rw [hd]; decide)
  apply hm.isEisensteinAt_of_mem_of_notMem hP.ne_top
  · intro n hn
    rw [hd] at hn
    apply Ideal.mem_span_singleton.mpr
    simp only [sectionF, coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X,
      coeff_X_pow, coeff_C]
    interval_cases n <;> norm_num [X_dvd_iff]
  · intro h
    have hx : (X : ℂ[X])^2 ∣ X := by
      simpa [P, Ideal.span_singleton_pow, Ideal.mem_span_singleton, sectionF,
        coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X_pow] using h
    have hz := X_pow_dvd_iff.mp hx 1 (by decide)
    simp at hz

def plane : MvPolynomial (Fin 6) ℂ →+* ℂ[X][X] :=
  MvPolynomial.eval₂Hom (C.comp C) ![1, X, C X, 0, 0, 0]

theorem plane_eq : plane F = sectionF := by
  simp [plane, F, sectionF, map_ofNat]
  ring

theorem prime (hh : F.IsHomogeneous 6) : Prime F := by
  have hir : Irreducible (plane F) := plane_eq.symm ▸ section_irreducible
  have hn : F ≠ 0 := fun h => hir.ne_zero (by rw [h, map_zero])
  apply prime_of_section plane (evalRingHom X) _ _ F hir
  · rw [hh.totalDegree hn, RingHom.comp_apply, plane_eq]
    simp [sectionF]
    compute_degree <;> norm_num
  · intro a
    simp [plane]
  · intro i
    fin_cases i <;> simp [plane]

end
end KleinPlane

/-!
## Identification with the protected target

Use the generated HodgeTarget module. The sextic expression is
definitionally the protected polynomial and the numerator is Q times the quartic difference.
The degree check for expressions gives ordinary homogeneity in the
polynomial ring, with h a scalar.
-/

namespace KleinInput

open MvPolynomial DoubleOctic.Legal KleinRadix KleinTangent PolynomialEncoding.SignedExpressions
open HodgeSubmission

noncomputable section

def args (h : ℂ) : ℕ → R
  | 0 => C h
  | 1 => X 5
  | i+2 => if hi : i < 5 then X (⟨i, by omega⟩ : Fin 6) else 0

def form (h : ℂ) (e : E) := ringEval (args h) e

theorem sextic (h : ℂ) : form h KleinAngular.F = F := by
  rfl

theorem quad (h : ℂ) : form h KleinAngular.Q = X 0*X 3 + X 1*X 4 + X 2*X 5 := rfl

theorem quartic (h : ℂ) : form h KleinCross.mark =
    (X 0^3 * X 1 + X 1^3 * X 2 + X 2^3 * X 0) -
    (X 3^3 * X 4 + X 4^3 * X 5 + X 5^3 * X 3) := rfl

theorem source (h : ℂ) : A = form h KleinAngular.Q * form h KleinCross.mark := by
  rw [quad, quartic, A]
  ring

theorem homogeneous (h : ℂ) {e : E} {n : ℕ} (hd : grade e = some n) :
    (form h e).IsHomogeneous n := by
  unfold form
  induction e generalizing n with
  | var i =>
    match i with
    | 0 => simp [grade] at hd; rw [← hd]; exact isHomogeneous_C _ _
    | 1 => simp [grade] at hd; rw [← hd]; exact isHomogeneous_X _ _
    | j+2 =>
      simp [grade] at hd
      rw [← hd, ringEval, args]
      split
      · exact isHomogeneous_X _ _
      · exact isHomogeneous_zero _ _ _
  | num j | intCast j =>
    simp [grade] at hd
    rw [← hd, ringEval, ← map_intCast (C (σ := Fin 6) (R := ℂ))]
    exact isHomogeneous_C _ _
  | natCast j =>
    simp [grade] at hd
    rw [← hd, ringEval, ← C_eq_natCast]
    exact isHomogeneous_C _ _
  | neg a ha => exact (ha hd).neg
  | add a b ha hb | sub a b ha hb =>
    rw [grade] at hd
    split at hd
    · next hh =>
        first
        | exact (ha hd).add (hb (hh ▸ hd))
        | exact (ha hd).sub (hb (hh ▸ hd))
    · cases hd
  | mul a b ha hb =>
    rw [grade] at hd
    cases h₁ : grade a with
    | none => simp [h₁] at hd
    | some i =>
      cases h₂ : grade b with
      | none => simp [h₁,h₂] at hd
      | some j =>
        simp [h₁,h₂] at hd
        rw [← hd]
        exact (ha h₁).mul (hb h₂)
  | pow a i ha =>
    rw [grade] at hd
    cases h₁ : grade a with
    | none => simp [h₁] at hd
    | some j =>
      simp [h₁] at hd
      rw [← hd]
      exact (ha h₁).pow i

theorem degree_F : F.IsHomogeneous 6 := by
  rw [← sextic 0]
  exact homogeneous _ (by decide +kernel)

theorem degree_A : A.IsHomogeneous 6 := by
  rw [source 0]
  exact (homogeneous 0 (e := KleinAngular.Q) (n := 2) (by decide +kernel)).mul
    (homogeneous 0 (e := KleinCross.mark) (n := 4) (by decide +kernel))

theorem prime_F : Prime F := KleinPlane.prime degree_F

theorem map_form {K : Type*} [CommRing K] (f : R →+* K) (h : ℂ) (e : E) :
    f (form h e) = ringEval (f ∘ args h) e := by
  unfold form
  induction e <;> simp only [ringEval, map_add, map_neg, map_sub, map_mul, map_pow,
    map_intCast, map_natCast, Function.comp_apply, *]

end
end KleinInput

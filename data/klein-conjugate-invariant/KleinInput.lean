import Proposal.KleinPlane
import Proposal.KleinCriterion

/-!
# Identification with the protected target

Use the generated HodgeTarget module. The sextic expression is
definitionally the protected polynomial and the numerator is Q³.
The degree check for expressions gives ordinary homogeneity in the
polynomial ring, with h a scalar.
Prepared with OpenAI Codex.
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

theorem source (h : ℂ) : A = form h KleinAngular.Q ^ 3 := by
  rw [quad, A]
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
  exact (homogeneous 0 (e := KleinAngular.Q) (n := 2) (by decide +kernel)).pow 3

theorem prime_F : Prime F := KleinPlane.prime degree_F

theorem map_form {K : Type*} [CommRing K] (f : R →+* K) (h : ℂ) (e : E) :
    f (form h e) = ringEval (f ∘ args h) e := by
  unfold form
  induction e <;> simp only [ringEval, map_add, map_neg, map_sub, map_mul, map_pow,
    map_intCast, map_natCast, Function.comp_apply, *]

end
end KleinInput

import HodgeTarget
import HodgeComputer.Constructions.ResidueCalculus.HypersurfaceDomain
import HodgeComputer.Constructions.DoubleOctic.Legal
import Mathlib.Tactic.FinCases

/-!
# The triple-deck sextic

The restriction to Y = 0 is Fermat. Take X₀ as the monic direction
and specialize X₁,X₂ to T + 1 and i for the Eisenstein test. This
adapts the off-paired argument of fqlx to the protected polynomial.
Prepared with OpenAI Codex.
-/

namespace DeckInput

open MvPolynomial HodgeSubmission ResidueCalculus
noncomputable section

theorem degree_F : F.IsHomogeneous 6 := by
  have c : (5 : MvPolynomial (Fin 6) ℂ).IsHomogeneous 0 := by
    simpa only [map_ofNat] using isHomogeneous_C (σ := Fin 6) (5 : ℂ)
  have m (i j k : Fin 6) (r s t : ℕ) (h : 0 + r + s + t + 0 = 6) :
      (5 * X i ^ r * X j ^ s * X k ^ t * C (1/7 : ℂ)).IsHomogeneous 6 :=
    by
      simpa only [h] using ((((c.mul (isHomogeneous_X_pow i r)).mul
        (isHomogeneous_X_pow j s)).mul (isHomogeneous_X_pow k t)).mul
        (isHomogeneous_C (Fin 6) (1/7 : ℂ)))
  have n (i j k : Fin 6) (s t : ℕ) (h : 0 + 1 + s + t + 0 = 6) :
      (5 * X i * X j ^ s * X k ^ t * C (1/7 : ℂ)).IsHomogeneous 6 := by
    simpa only [pow_one] using m i j k 1 s t h
  have b (i j k : Fin 6) :
      (5 * X i ^ 2 * X j * X k ^ 3 * C (1/7 : ℂ)).IsHomogeneous 6 := by
    simpa only [pow_one] using m i j k 2 1 3 rfl
  have d : (5 * X 0 * X 1 * X 3 ^ 4 * C (σ := Fin 6) (1/7 : ℂ)).IsHomogeneous 6 := by
    simpa only [pow_one] using n 0 1 3 1 4 rfl
  have f (i : Fin 6) : (X (R := ℂ) i ^ 6).IsHomogeneous 6 := isHomogeneous_X_pow _ _
  exact ((((((((((f 0).add (b 0 3 5)).add (n 0 1 3 3 2 rfl)).add d).add
    (n 0 2 3 3 2 rfl)).add (f 1)).add (b 1 3 4)).add (f 2)).add (f 3)).add (f 4)).add (f 5)

theorem degree_A : A.IsHomogeneous 6 :=
  (isHomogeneous_X_pow 0 3).mul (isHomogeneous_X_pow 3 3)

theorem sixth_I : Complex.I ^ 6 = -1 := by
  rw [show 6 = 2 * 3 by rfl, pow_mul, Complex.I_sq]
  norm_num

private abbrev B := MvPolynomial (Fin 5) ℂ

private def quad : B := 5 * X 2 * X 4 ^ 3 * C (1/7)

private def lin : B :=
  5*X 0^3*X 2^2*C (1/7) + 5*X 0*X 2^4*C (1/7) + 5*X 1^3*X 2^2*C (1/7)

private def rest : B :=
  X 0^6 + 5*X 0^2*X 2*X 3^3*C (1/7) + X 1^6 + X 2^6 + X 3^6 + X 4^6

section Univariate

open Polynomial hiding X C
local notation "T" => Polynomial.X (R := B)

private def outer : Polynomial B :=
  T ^ 6 + (Polynomial.C quad * T ^ 2 + (Polynomial.C lin * T ^ 1 + Polynomial.C rest))

private theorem univariate : finSuccEquiv ℂ 5 F = outer := by
  have he : Fin.cases T (fun j => Polynomial.C (X j)) =
      ![T, Polynomial.C (X 0), Polynomial.C (X 1),
        Polynomial.C (X 2), Polynomial.C (X 3), Polynomial.C (X 4)] := by
    funext i
    fin_cases i <;> rfl
  have hc : Polynomial.C (5 : B) = 5 := map_ofNat _ _
  simp [F, outer, lin, quad, rest, finSuccEquiv_apply, he, hc]
  ring

private theorem monic : outer.Monic := by
  apply monic_X_pow_add
  apply lt_of_le_of_lt (degree_add_le _ _)
  apply max_lt
  · exact lt_of_le_of_lt (degree_C_mul_X_pow_le 2 _) (by decide)
  apply lt_of_le_of_lt (degree_add_le _ _)
  apply max_lt
  · exact lt_of_le_of_lt (degree_C_mul_X_pow_le 1 _) (by decide)
  · exact lt_of_le_of_lt degree_C_le (by decide)

theorem prime_F : Prime F := by
  let φ : B →+* Polynomial ℂ := MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X + 1, Polynomial.C Complex.I, 0, 0, 0]
  apply Irreducible.prime
  apply (MulEquiv.irreducible_iff (finSuccEquiv ℂ 5)).mp
  rw [univariate]
  apply monic.irreducible_of_irreducible_map φ
  convert irreducible_sixth_add_shifted_sixth (R := ℂ) using 1
  simp [outer, lin, quad, rest, φ, ← map_pow, sixth_I, sub_eq_add_neg]

end Univariate

end
end DeckInput

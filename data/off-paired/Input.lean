import HodgeTarget
import HodgeComputer.Constructions.ResidueCalculus.HypersurfaceDomain
import HodgeComputer.Constructions.DoubleOctic.Legal

/-!
# The off-paired sextic

The two couplings involving the first variable have degree at most three
in it. Setting the second variable to zero kills all the mixed terms,
so the shared Eisenstein specialization applies.
Prepared with OpenAI Codex and Lean Beam.
-/

noncomputable section

namespace OffPaired

open HodgeSubmission MvPolynomial

theorem degree_F : F.IsHomogeneous 6 := by
  have m (i j k l : Fin 6) :
      (X i ^ 3 * X j * X k * X l * C (1 / 2 : ℂ)).IsHomogeneous 6 :=
    ((((isHomogeneous_X_pow i 3).mul (isHomogeneous_X ℂ j)).mul
      (isHomogeneous_X ℂ k)).mul (isHomogeneous_X ℂ l)).mul (isHomogeneous_C _ _)
  have n : (X 0 ^ 2 * X 1 * X 2 * X 3 * X 5 * C (σ := Fin 6) (1 / 3 : ℂ)).IsHomogeneous 6 :=
    (((((isHomogeneous_X_pow 0 2).mul (isHomogeneous_X ℂ 1)).mul
      (isHomogeneous_X ℂ 2)).mul (isHomogeneous_X ℂ 3)).mul
      (isHomogeneous_X ℂ 5)).mul (isHomogeneous_C _ _)
  have h (i : Fin 6) : (X (R := ℂ) i ^ 6).IsHomogeneous 6 := isHomogeneous_X_pow _ _
  exact ((((((((h 0).add (m 0 1 3 4)).add n).add (h 1)).add
    (m 1 2 4 5)).add (h 2)).add (h 3)).add (h 4)).add (h 5)

theorem degree_A : A.IsHomogeneous 6 :=
  (isHomogeneous_X_pow 0 3).mul (isHomogeneous_X_pow 3 3)

theorem sixth_I : Complex.I ^ 6 = -1 := by
  rw [show 6 = 2 * 3 by rfl, pow_mul, Complex.I_sq]
  norm_num

private abbrev B := MvPolynomial (Fin 5) ℂ

private def cubic : B := X 0 * X 2 * X 3 * C (1/2)

private def quad : B := X 0 * X 1 * X 2 * X 4 * C (1/3)

private def rest : B :=
  X 0 ^ 6 + X 0 ^ 3 * X 1 * X 3 * X 4 * C (1/2) +
    X 1 ^ 6 + X 2 ^ 6 + X 3 ^ 6 + X 4 ^ 6

section Univariate

open ResidueCalculus
open Polynomial hiding X C
local notation "T" => Polynomial.X (R := B)

private def outer : Polynomial B :=
  T ^ 6 + (Polynomial.C cubic * T ^ 3 + (Polynomial.C quad * T ^ 2 + Polynomial.C rest))

private theorem univariate : finSuccEquiv ℂ 5 F = outer := by
  have he : Fin.cases T (fun j => Polynomial.C (X j)) =
      ![T, Polynomial.C (X 0), Polynomial.C (X 1),
        Polynomial.C (X 2), Polynomial.C (X 3), Polynomial.C (X 4)] := by
    funext i
    fin_cases i <;> rfl
  simp [F, outer, cubic, quad, rest, finSuccEquiv_apply, he]
  ring

private theorem monic : outer.Monic := by
  apply monic_X_pow_add
  apply lt_of_le_of_lt (degree_add_le _ _)
  apply max_lt
  · exact lt_of_le_of_lt (degree_C_mul_X_pow_le 3 _) (by decide)
  apply lt_of_le_of_lt (degree_add_le _ _)
  apply max_lt
  · exact lt_of_le_of_lt (degree_C_mul_X_pow_le 2 _) (by decide)
  · exact lt_of_le_of_lt degree_C_le (by decide)

theorem prime_F : Prime F := by
  apply Irreducible.prime
  apply (MulEquiv.irreducible_iff (finSuccEquiv ℂ 5)).mp
  rw [univariate]
  apply monic.irreducible_of_irreducible_map (eisensteinSixthSpecialization Complex.I)
  convert irreducible_sixth_add_shifted_sixth (R := ℂ) using 1
  simp [outer, cubic, quad, rest, eisensteinSixthSpecialization,
    ← map_pow, sixth_I, sub_eq_add_neg]

end Univariate

/-- The point (1,0,0,i,0,0) is smooth with nonzero first partial. -/
theorem transverse : ¬ F ∣ pderiv 0 F := by
  let e := eval ![1, 0, 0, Complex.I, 0, 0]
  have h : e F = 0 := by simp [e, F, sixth_I]
  have g : e (pderiv 0 F) = 6 := by
    simp [e, F, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X]
  rintro ⟨p, hp⟩
  rw [hp, map_mul, h, zero_mul] at g
  norm_num at g

end OffPaired


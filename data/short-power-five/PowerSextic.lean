import HodgeTarget
import HodgeComputer.Constructions.ResidueCalculus.HypersurfaceDomain

/-!
# The sextic with one free coordinate

Use Y₂ as the monic variable. Along the line
\((X₀,X₁,X₂,Y₀,Y₁)=(-3(T+1),0,T+1,-3i,i)\)
the two linear forms in the extra powers vanish and the remaining
constant coefficient has a simple zero at the origin. We apply the
shared Eisenstein criterion for a power plus a constant.
-/

namespace PowerInput
open MvPolynomial HodgeSubmission ResidueCalculus
noncomputable section

theorem degree_A : A.IsHomogeneous 6 :=
  (isHomogeneous_X_pow 0 3).mul (isHomogeneous_X_pow 3 3)

theorem degree_F : F.IsHomogeneous 6 := by
  have c (n : ℕ) : (n : MvPolynomial (Fin 6) ℂ).IsHomogeneous 0 := by
    simpa only [map_natCast] using isHomogeneous_C (Fin 6) (n : ℂ)
  have h (i : Fin 6) := isHomogeneous_X ℂ i
  have hL : (X 0 + 2 * X 1 + 3 * X 2 : MvPolynomial (Fin 6) ℂ).IsHomogeneous 1 := by
    simpa only [Nat.cast_ofNat] using ((h 0).add ((c 2).mul (h 1))).add ((c 3).mul (h 2))
  have hm : (3 * X 4 : MvPolynomial (Fin 6) ℂ).IsHomogeneous 1 := by
    simpa only [Nat.cast_ofNat] using (c 3).mul (h 4)
  have h₅ : (5 : MvPolynomial (Fin 6) ℂ).IsHomogeneous 0 := by
    simpa only [Nat.cast_ofNat] using c 5
  have g (i : Fin 6) := isHomogeneous_X_pow (R := ℂ) i 6
  exact ((((((g 0).add (g 1)).add (g 2)).add (g 3)).add (g 4)).add (g 5)).add
    ((h₅.mul ((((hL.add (h 3)).add hm).pow 6).add (((hL.sub (h 3)).sub hm).pow 6))).mul
      (isHomogeneous_C (Fin 6) (1/823543 : ℂ)))

theorem sixth_I : Complex.I ^ 6 = -1 := by
  rw [show 6 = 2 * 3 by rfl, pow_mul, Complex.I_sq]
  norm_num

private abbrev B := MvPolynomial (Fin 5) ℂ

private def rest : B :=
  X 4 ^ 6 + X 0 ^ 6 + X 1 ^ 6 + X 2 ^ 6 + X 3 ^ 6 +
    5 * ((X 4 + 2*X 0 + 3*X 1 + X 2 + 3*X 3)^6 +
      (X 4 + 2*X 0 + 3*X 1 - X 2 - 3*X 3)^6) * C (1/823543)

private def swap : Fin 6 ≃ Fin 6 := Equiv.swap 0 5

section Univariate
open Polynomial hiding X C
local notation "T" => Polynomial.X (R := B)

private theorem univariate :
    finSuccEquiv ℂ 5 (renameEquiv ℂ swap F) = T ^ 6 + Polynomial.C rest := by
  have he : Fin.cases T (fun j => Polynomial.C (X j)) =
      ![T, Polynomial.C (X 0), Polynomial.C (X 1),
        Polynomial.C (X 2), Polynomial.C (X 3), Polynomial.C (X 4)] := by
    funext i
    fin_cases i <;> rfl
  simp only [F, rest, finSuccEquiv_apply, he, renameEquiv_apply, map_add, map_mul, map_sub,
    map_pow, map_ofNat, rename_C, rename_X, eval₂Hom_X', eval₂Hom_C, RingHom.comp_apply]
  simp [swap, Equiv.swap_apply_def]
  rw [add_comm _ (Polynomial.X ^ 6), add_assoc]

private def line : B →+* Polynomial ℂ :=
  eval₂Hom Polynomial.C ![0, Polynomial.X + 1, -3 * Polynomial.C Complex.I,
    Polynomial.C Complex.I, -3 * (Polynomial.X + 1)]

private theorem line_value :
    line rest = Polynomial.C 730 * ((Polynomial.X + 1)^6 - 1 : Polynomial ℂ) := by
  have hi : Polynomial.C Complex.I ^ 6 = -(1 : Polynomial ℂ) := by
    rw [← map_pow, sixth_I, map_neg, map_one]
  simp only [line, rest, map_pow, map_add, map_sub, map_mul, map_ofNat, eval₂Hom_X', eval₂Hom_C]
  simp [hi]
  have h (q : Polynomial ℂ) : (-(3 * q))^6 = 729 * q^6 := by ring
  rw [h, h, hi]
  ring

theorem prime_F : Prime F := by
  apply Irreducible.prime
  apply (MulEquiv.irreducible_iff (renameEquiv ℂ swap)).mp
  apply (MulEquiv.irreducible_iff (finSuccEquiv ℂ 5)).mp
  rw [univariate]
  apply (monic_X_pow_add_C rest (by decide : 6 ≠ 0)).irreducible_of_irreducible_map line
  rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, line_value]
  apply irreducible_power_add_constant _ _ _ 6 (by decide)
  · rw [Polynomial.coeff_C_mul]
    simp [coeff_X_add_one_pow]
  · rw [Polynomial.coeff_C_mul]
    norm_num [coeff_X_add_one_pow, Polynomial.coeff_one]

end Univariate
end
end PowerInput

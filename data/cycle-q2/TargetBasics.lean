import HodgeTarget
import HodgeComputer.Constructions.ResidueCalculus.HypersurfaceDomain

/-!
# The protected equation and source

The cyclic sextic is shared with `cycle-three`. The univariate specialization
adapts the argument of `hodgepodgeconjecture` in that solution's
`PhysicalField.lean`, using the shared Eisenstein theorem.
-/

noncomputable section
namespace CycleJet
open HodgeSubmission ResidueCalculus Polynomial

local notation "v" => (MvPolynomial.X : Fin 6 → MvPolynomial (Fin 6) ℂ)
local notation "w" => (MvPolynomial.X : Fin 5 → MvPolynomial (Fin 5) ℂ)

theorem F_eq : F =
    v 0^6 + v 1^6 + v 2^6 + v 3^6 + v 4^6 + v 5^6 +
    MvPolynomial.C (1/2) * (v 0^3*v 1*v 3*v 4 + v 1^3*v 2*v 4*v 5 +
      v 2^3*v 0*v 5*v 3) := by
  unfold F
  ring

theorem A_eq : A = v 0^2*v 1^2*v 2^3*v 3^2*v 4^2*v 5 := rfl

theorem F_homogeneous : F.IsHomogeneous 6 := by
  rw [F_eq]
  have hp (i : Fin 6) : (v i^6).IsHomogeneous 6 := MvPolynomial.isHomogeneous_X_pow i 6
  have hc (i j k l : Fin 6) : (v i^3*v j*v k*v l).IsHomogeneous 6 :=
    (((MvPolynomial.isHomogeneous_X_pow i 3).mul (MvPolynomial.isHomogeneous_X ℂ j)).mul
      (MvPolynomial.isHomogeneous_X ℂ k)).mul (MvPolynomial.isHomogeneous_X ℂ l)
  exact (((((hp 0).add (hp 1)).add (hp 2)).add (hp 3)).add (hp 4)).add (hp 5) |>.add
    ((MvPolynomial.isHomogeneous_C (Fin 6) (1/2 : ℂ)).mul
      (((hc 0 1 3 4).add (hc 1 2 4 5)).add (hc 2 0 5 3)))

theorem A_homogeneous : A.IsHomogeneous 12 := by
  have sq (i : Fin 6) : (v i^2).IsHomogeneous 2 := MvPolynomial.isHomogeneous_X_pow i 2
  exact (((((sq 0).mul (sq 1)).mul (MvPolynomial.isHomogeneous_X_pow 2 3)).mul
    (sq 3)).mul (sq 4)).mul (MvPolynomial.isHomogeneous_X ℂ 5)

private def inX₀ : Polynomial (MvPolynomial (Fin 5) ℂ) :=
  X^6 + (C (MvPolynomial.C (1/2)*w 0*w 2*w 3)*X^3 +
    C (MvPolynomial.C (1/2)*w 1^3*w 4*w 2)*X^1 +
    C (w 0^6 + w 1^6 + w 2^6 + w 3^6 + w 4^6 +
      MvPolynomial.C (1/2)*w 0^3*w 1*w 3*w 4))

private theorem inX₀_monic : inX₀.Monic := by
  apply monic_X_pow_add
  apply lt_of_le_of_lt (degree_add_le _ _)
  apply max_lt
  · apply lt_of_le_of_lt (degree_add_le _ _)
    apply max_lt
    · exact lt_of_le_of_lt (degree_C_mul_X_pow_le 3 _) (by decide)
    · exact lt_of_le_of_lt (degree_C_mul_X_pow_le 1 _) (by decide)
  · exact lt_of_le_of_lt degree_C_le (by decide)

theorem F_prime : Prime F := by
  have hchange : MvPolynomial.finSuccEquiv ℂ 5 F = inX₀ := by
    have he : (Fin.cases (X : Polynomial (MvPolynomial (Fin 5) ℂ))
        (fun j => C (MvPolynomial.X j))) =
        ![X, C (w 0), C (w 1), C (w 2), C (w 3), C (w 4)] := by
      funext i
      fin_cases i <;> rfl
    rw [F_eq]
    simp [inX₀, MvPolynomial.finSuccEquiv_apply, he]
    ring
  have hi : Complex.I ^ 6 = -1 := by
    rw [show (6 : ℕ) = 2*3 by decide, pow_mul, Complex.I_sq]
    norm_num
  have hs : inX₀.map (eisensteinSixthSpecialization Complex.I) =
      X^6 + C ((X+1)^6-1) := by
    simp [inX₀, eisensteinSixthSpecialization, ← map_pow, hi, sub_eq_add_neg]
  apply Irreducible.prime
  apply (MulEquiv.irreducible_iff (MvPolynomial.finSuccEquiv ℂ 5)).mp
  rw [hchange]
  apply inX₀_monic.irreducible_of_irreducible_map (eisensteinSixthSpecialization Complex.I)
  rw [hs]
  exact irreducible_sixth_add_shifted_sixth

end CycleJet

import HodgeComputer.Constructions.EllipticPoints.CyclicCover
import HodgeComputer.Constructions.EllipticPoints.Smooth
import HodgeComputer.Constructions.EllipticPoints.Differentiation

/-!
# Reduction of the double pole on the affine chart

Page 2 of Diamond and Burns, *A Moving-Point Criterion for Rational Exactness
on a Skew Sextic*. The common constant and the volume form in b,c,d,e
are suppressed. Only the w derivative survives after wedging by this
four-form. We check the rational identity and its simple-pole coefficient.
-/

noncomputable section
namespace EllipticPoints.Residue
open CyclicCover CyclicCover.Skew RatFunc

variable {F : Type} [Field F] [CharZero F]

/-- Coefficient multiplying dJ/J after the reduction. -/
def coefficient (d w : F) : F := -(5 * d^3) / (36 * w^11)

theorem coefficient_eq (d w : F) : coefficient d w = -phi d w / 6 := by
  unfold coefficient phi
  ring

/-- Reduction in the w coordinate, before restricting to the hypersurface. -/
theorem simple_pole (D : Derivation ℚ F F) (d w J : F) (hd : D d = 0)
    (hw : D w = 1) (hJ : D J = 6 * w^5) (hw₀ : w ≠ 0) (hJ₀ : J ≠ 0) :
    d^3 / J^2 + D (d^3 / (6 * w^5 * J)) = coefficient d w * (D J / J) := by
  have h6 : D 6 = 0 := by simpa using D.map_natCast 6
  simp only [coefficient, D.leibniz_div, D.leibniz, D.leibniz_pow, hd, hw, hJ, h6,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub]
  field_simp
  ring

/-- The ambient variable is free. In particular the denominator is nonzero
here, even though J vanishes on the cover. -/
def J : RatFunc Base := X^6 - C G

/-- The corrected homogeneous equation on the affine chart is −7J.
The factor 7 clears the coefficients in Smooth.F. -/
theorem chart (χ : RatFunc Base) (hχ : χ^6 = -1) :
    Smooth.F false 1 (C (z 0)) (C (z 1)) (C (z 2)) (C (z 3)) (χ * X) = -7 * J := by
  simp only [Smooth.F, Bool.false_eq_true, ↓reduceIte, mul_pow χ X, hχ, J, G, map_add, map_mul,
    map_sub, map_pow, map_div₀, map_ofNat, map_one]
  ring

def dw := liftD (K := Base) 0 1

theorem dw_J : dw J = 6 * X^5 := by
  rw [dw, J, map_sub, Derivation.leibniz_pow, liftD_X, liftD_C]
  norm_num

theorem J_ne : J ≠ 0 := by
  intro h
  have he := dw_J
  rw [h, map_zero] at he
  exact (mul_ne_zero (by norm_num) (pow_ne_zero 5 X_ne_zero)) he.symm

/-- The selected affine sextic with the ordered volume form suppressed. -/
theorem ambient :
    (C (z 2))^3 / J^2 + dw ((C (z 2))^3 / (6 * X^5 * J)) =
      coefficient (C (z 2)) X * (dw J / J) :=
  simple_pole dw _ _ _ (by simp [dw]) (liftD_X _ _) dw_J X_ne_zero J_ne

/-- The denominator of the reduced coefficient remains nonzero after
substitution of the actual sixth root, and its value is minus Φ/6. -/
theorem on_cover :
    w^6 - algebraMap Base Cover G = 0 ∧ (36 : Cover) * w^11 ≠ 0 ∧
    coefficient (algebraMap Base Cover (z 2)) w =
      -phi (algebraMap Base Cover (z 2)) w / 6 := by
  have hw : w ≠ 0 := by
    intro h
    exact G_ne (by simpa [h] using w_pow.symm)
  exact ⟨sub_eq_zero.mpr w_pow, mul_ne_zero (by norm_num) (pow_ne_zero _ hw),
    coefficient_eq _ _⟩

end EllipticPoints.Residue

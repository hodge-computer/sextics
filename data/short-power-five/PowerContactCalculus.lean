import Proposal.PowerContact
import HodgeComputer.Constructions.DoubleOctic.Directions

/-!
# Differentiating the two coefficient blocks

Each constituent of the contacts is linear in the free coefficients. The
only nonlinear terms in their derivatives come from the displayed products,
the powers of the moving section, and the power transferred between blocks.
-/

namespace Power.Contact
open MvPolynomial Power.Labels DoubleOctic.Directions
noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S] (v u : Params R)

section Maps
variable (f : R →+* S)

theorem map_line (x y : R) :
    f (line v x y) = line (f ∘ v) (f x) (f y) := by
  simp only [line, map_add, map_mul, Function.comp_apply]

theorem map_ell (x y : R) :
    f (ell v x y) = ell (f ∘ v) (f x) (f y) := by
  simp only [ell, map_add, map_mul, Function.comp_apply]

theorem map_psi (x y z : R) :
    f (psi v x y z) = psi (f ∘ v) (f x) (f y) (f z) := by
  simp only [psi, map_add, map_mul, map_pow, Function.comp_apply]

theorem map_cubic (x y : R) :
    f (cubic v x y) = cubic (f ∘ v) (f x) (f y) := by
  simp only [cubic, map_add, map_mul, map_pow, Function.comp_apply]

theorem map_quad (x y : R) :
    f (quad v x y) = quad (f ∘ v) (f x) (f y) := by
  simp only [quad, map_add, map_mul, map_pow, Function.comp_apply]

theorem map_low (x y : R) :
    f (low v x y) = low (f ∘ v) (f x) (f y) := by
  simp only [low, map_add, map_mul, map_pow, Function.comp_apply]

theorem map_mid (x y : R) :
    f (mid v x y) = mid (f ∘ v) (f x) (f y) := by
  simp only [mid, map_add, map_mul, map_pow, Function.comp_apply]

theorem map_other (x y : R) :
    f (other v x y) = other (f ∘ v) (f x) (f y) := by
  simp only [other, map_add, map_mul, map_pow, Function.comp_apply]

theorem map_evenPart (x y z : R) :
    f (evenPart v x y z) = evenPart (f ∘ v) (f x) (f y) (f z) := by
  simp only [evenPart, map_low, map_mid, map_add, map_mul, map_pow, Function.comp_apply]

theorem map_first (x y z : R) :
    f (first v x y z) = first (f ∘ v) (f x) (f y) (f z) := by
  simp only [first, map_line, map_psi, map_cubic, map_ell, map_sub, map_ofNat, map_add, map_mul, map_pow, Function.comp_apply]

theorem map_second (x y z : R) :
    f (second v x y z) = second (f ∘ v) (f x) (f y) (f z) := by
  simp only [second, map_quad, map_evenPart, map_other, map_sub, map_ofNat, map_add, map_mul, map_pow, Function.comp_apply]

theorem map_dFirst (x y z : R) :
    f (dFirst v u x y z) = dFirst (f ∘ v) (f ∘ u) (f x) (f y) (f z) := by
  simp only [dFirst, map_line, map_psi, map_cubic, map_ell, map_neg, map_sub, map_ofNat, map_add, map_mul, map_pow, Function.comp_apply]

theorem map_dSecond (x y z : R) :
    f (dSecond v u x y z) = dSecond (f ∘ v) (f ∘ u) (f x) (f y) (f z) := by
  simp only [dSecond, map_quad, map_evenPart, map_other, map_neg, map_sub, map_ofNat, map_add, map_mul, map_pow, Function.comp_apply]

theorem map_dA : MvPolynomial.map f (dA v u) = dA (f ∘ v) (f ∘ u) := by
  rw [dA, map_dFirst, dA]
  congr 1
  · funext i
    simp
  · funext i
    simp
  all_goals rw [map_X]

theorem map_dB : MvPolynomial.map f (dB v u) = dB (f ∘ v) (f ∘ u) := by
  rw [dB, map_dSecond, dB]
  congr 1
  · funext i
    simp
  · funext i
    simp
  all_goals rw [map_X]

theorem map_delta (i : Base) : f (delta v u i) = delta (f ∘ v) (f ∘ u) i := by
  rcases i with a | b | c
  · rw [delta, ← coeff_map, map_dA, delta]
  · rw [delta, ← coeff_map, map_dB, delta]
  · rfl

end Maps

section Differentiation
variable {k : Type*} [CommRing k] [Algebra k R] (d : Derivation k R R)

theorem deriv_line {x y : R} (hx : d x = 0) (hy : d y = 0) :
    d (line v x y) = line (d ∘ v) x y := by
  simp [line, Derivation.leibniz, hx, hy, mul_comm]

theorem deriv_ell {x y : R} (hx : d x = 0) (hy : d y = 0) :
    d (ell v x y) = ell (d ∘ v) x y := by
  simp [ell, Derivation.leibniz, hx, hy, mul_comm]

theorem deriv_psi {x y z : R} (hx : d x = 0) (hy : d y = 0) (hz : d z = 0) :
    d (psi v x y z) = psi (d ∘ v) x y z := by
  simp [psi, Derivation.leibniz, Derivation.leibniz_pow, hx, hy, hz, mul_comm]

theorem deriv_cubic {x y : R} (hx : d x = 0) (hy : d y = 0) :
    d (cubic v x y) = cubic (d ∘ v) x y := by
  simp [cubic, Derivation.leibniz, Derivation.leibniz_pow, hx, hy, mul_comm]

theorem deriv_quad {x y : R} (hx : d x = 0) (hy : d y = 0) :
    d (quad v x y) = quad (d ∘ v) x y := by
  simp [quad, Derivation.leibniz, Derivation.leibniz_pow, hx, hy, mul_comm]

theorem deriv_low {x y : R} (hx : d x = 0) (hy : d y = 0) :
    d (low v x y) = low (d ∘ v) x y := by
  simp [low, Derivation.leibniz, Derivation.leibniz_pow, hx, hy, mul_comm]

theorem deriv_mid {x y : R} (hx : d x = 0) (hy : d y = 0) :
    d (mid v x y) = mid (d ∘ v) x y := by
  simp [mid, Derivation.leibniz, Derivation.leibniz_pow, hx, hy, mul_comm]

theorem deriv_other {x y : R} (hx : d x = 0) (hy : d y = 0) :
    d (other v x y) = other (d ∘ v) x y := by
  simp [other, Derivation.leibniz, Derivation.leibniz_pow, hx, hy, mul_comm]

theorem deriv_evenPart {x y z : R} (hx : d x = 0) (hy : d y = 0) (hz : d z = 0) :
    d (evenPart v x y z) = evenPart (d ∘ v) x y z := by
  simp [evenPart, low, mid, Derivation.leibniz, Derivation.leibniz_pow, hx, hy, hz, mul_comm]

theorem deriv_first {x y z : R} (hx : d x = 0) (hy : d y = 0) (hz : d z = 0) :
    d (first v x y z) = dFirst v (d ∘ v) x y z := by
  simp only [first, dFirst, map_sub, map_add, d.leibniz, d.leibniz_pow,
    deriv_line v d hx hy, deriv_cubic v d hx hy, deriv_ell v d hx hy, deriv_psi v d hx hy hz,
    hx, hz, smul_eq_mul, nsmul_eq_mul, Function.comp_apply]
  rw [show d 30 = 0 from d.map_natCast 30]
  simp
  ring

theorem deriv_second {x y z : R} (hx : d x = 0) (hy : d y = 0) (hz : d z = 0) :
    d (second v x y z) = dSecond v (d ∘ v) x y z := by
  simp only [second, dSecond, map_sub, map_add, d.leibniz, d.leibniz_pow,
    deriv_quad v d hx hy, deriv_other v d hx hy, deriv_evenPart v d hx hy hz,
    hz, smul_eq_mul, nsmul_eq_mul, Function.comp_apply]
  rw [show d 30 = 0 from d.map_natCast 30]
  simp
  ring

end Differentiation
section Coefficients
variable (d : Derivation ℤ R R)

theorem deriv_A : vertical d (A v) = dA v (d ∘ v) := by
  have he : (vertical (σ := Fin 3) d) ∘ (C ∘ v) = C ∘ (d ∘ v) := by
    funext i
    simp
  rw [A, map_sub, deriv_first _ _ (vertical_X d _) (vertical_X d _) (vertical_X d _), he, dA]
  simp [Derivation.leibniz_pow]

theorem deriv_B : vertical d (B v) = dB v (d ∘ v) := by
  have he : (vertical (σ := Fin 3) d) ∘ (C ∘ v) = C ∘ (d ∘ v) := by
    funext i
    simp
  rw [B, map_sub, deriv_second _ _ (vertical_X d _) (vertical_X d _) (vertical_X d _), he, dB]
  simp [Derivation.leibniz_pow]

theorem vertical_coeff {σ : Type*} (p : MvPolynomial σ R) (a : σ →₀ ℕ) :
    d (p.coeff a) = (vertical d p).coeff a := by
  classical
  induction p using MvPolynomial.induction_on generalizing a with
  | C c => simp [coeff_C, apply_ite d]
  | mul_X p i ih =>
    rw [Derivation.leibniz, vertical_X, smul_zero, zero_add, smul_eq_mul, mul_comm (X i),
      coeff_mul_X', coeff_mul_X']
    split
    · apply ih
    · apply map_zero
  | add p q hp hq =>
    rw [map_add]
    change d (p.coeff a + q.coeff a) = (vertical d p).coeff a + (vertical d q).coeff a
    rw [map_add, hp, hq]

theorem deriv_params (i : Base) : d (params v i) = delta v (d ∘ v) i := by
  rcases i with a | b | c
  · rw [params, vertical_coeff, deriv_A, delta]
  · rw [params, vertical_coeff, deriv_B, delta]
  · rfl

end Coefficients
end
end Power.Contact

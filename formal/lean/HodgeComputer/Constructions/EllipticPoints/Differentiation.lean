import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.RingTheory.Derivation.Lie
import HodgeComputer.Constructions.FiniteAlgebra.FractionDerivation

/-!
# Derivations of the parameter line

A derivation on the base field extends uniquely to rational functions once
its value on the coordinate is fixed. The extension fixing the coordinate
commutes with differentiation in that coordinate.
-/

noncomputable section
namespace EllipticPoints
open RatFunc QuadricContactFraction

variable {K : Type} [Field K] [CharZero K]

private def coeffDer (d : Derivation ℚ K K) : Derivation ℚ (Polynomial K) (Polynomial K) :=
  PolynomialModule.equivPolynomialSelf.compDer d.mapCoeffs

/-- Differentiate coefficients by `d` and the coordinate by `u`. -/
def liftD (d : Derivation ℚ K K) (u : RatFunc K) :
    Derivation ℚ (RatFunc K) (RatFunc K) :=
  extend (coeffDer d) + u • extend (P := Polynomial K) ((Polynomial.derivative' (R := K)).restrictScalars ℚ)

@[simp] theorem liftD_C (d : Derivation ℚ K K) (u : RatFunc K) (a : K) :
    liftD d u (C a) = C (d a) := by
  have h : coeffDer d (Polynomial.C a) = Polynomial.C (d a) := by
    change PolynomialModule.equivPolynomialSelf (d.mapCoeffs (Polynomial.C a)) = _
    simp
  rw [← algebraMap_C, liftD, add_apply, smul_apply,
    extend_map, extend_map, h]
  simp

@[simp] theorem liftD_X (d : Derivation ℚ K K) (u : RatFunc K) :
    liftD d u X = u := by
  have h : coeffDer d Polynomial.X = 0 := by
    change PolynomialModule.equivPolynomialSelf (d.mapCoeffs Polynomial.X) = _
    simp
  rw [← algebraMap_X, liftD, add_apply, smul_apply,
    extend_map, extend_map, h]
  simp

variable {F : Type} [Field F] [CharZero F]

/-- To intertwine two derivations along a field map, it suffices to verify
compatibility on constants and the coordinate. -/
theorem derivation_intertwines (φ : RatFunc K →+* F)
    (D : Derivation ℚ (RatFunc K) (RatFunc K)) (E : Derivation ℚ F F)
    (hC : ∀ a : K, E (φ (C a)) = φ (D (C a))) (hX : E (φ X) = φ (D X))
    (f : RatFunc K) : E (φ f) = φ (D f) := by
  have poly (p : Polynomial K) :
      E (φ (algebraMap (Polynomial K) (RatFunc K) p)) =
        φ (D (algebraMap (Polynomial K) (RatFunc K) p)) := by
    induction p using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, ha, hb]
    | monomial n a =>
      simp only [algebraMap_monomial, map_mul, map_pow, Derivation.leibniz,
        smul_eq_mul, Derivation.leibniz_pow, hC, hX, map_add, map_nsmul]
  induction f using RatFunc.induction_on with
  | f p q _ =>
    simp only [map_div₀, Derivation.leibniz_div, smul_eq_mul, poly, map_mul,
      map_inv₀, map_pow, map_sub]

/-- A derivation of rational functions is fixed by its values on constants and `X`. -/
theorem derivation_ext {D E : Derivation ℚ (RatFunc K) (RatFunc K)}
    (hC : ∀ a : K, D (C a) = E (C a)) (hX : D X = E X) : D = E :=
  Derivation.ext (derivation_intertwines (RingHom.id _) E D hC hX)

/-- Uniqueness of the prescribed lift. -/
theorem liftD_unique (d : Derivation ℚ K K) (u : RatFunc K)
    (D : Derivation ℚ (RatFunc K) (RatFunc K))
    (hC : ∀ a : K, D (C a) = C (d a)) (hX : D X = u) : D = liftD d u :=
  derivation_ext (fun a => (hC a).trans (liftD_C d u a).symm) (hX.trans (liftD_X d u).symm)

/-- The base lift and the coordinate derivative commute. -/
theorem commute_dx (d : Derivation ℚ K K) :
    Function.Commute (liftD d 0) (liftD (0 : Derivation ℚ K K) 1) := by
  have h : ⁅liftD d 0, liftD (0 : Derivation ℚ K K) 1⁆ = 0 := by
    apply derivation_ext <;> simp [Derivation.commutator_apply]
  intro f
  apply sub_eq_zero.mp
  exact DFunLike.congr_fun h f

/-- Coefficient extension along a differential field embedding commutes with
the lift when the coordinate and its prescribed derivative are preserved. -/
theorem liftD_map (φ : K →+* F) (ψ : RatFunc K →+* RatFunc F)
    (d : Derivation ℚ K K) (e : Derivation ℚ F F) (u : RatFunc K) (v : RatFunc F)
    (hd : ∀ a, e (φ a) = φ (d a))
    (hC : ∀ a, ψ (C a) = C (φ a)) (hX : ψ X = X) (hu : ψ u = v)
    (f : RatFunc K) : liftD e v (ψ f) = ψ (liftD d u f) := by
  apply derivation_intertwines
  · intro a
    rw [hC, liftD_C, liftD_C, hC, hd]
  · rw [hX, liftD_X, liftD_X, hu]

end EllipticPoints

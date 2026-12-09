import Proposal.CubicHighestSlotSeparation

/-!
# Detect a native Laurent coefficient by a regular complementary monomial

SOURCE-ONLY: this new module has not yet been elaborated or kernel checked.

The functional below is the original moving-cubic residueTrace.  Multiplying
the highest occupied power-basis slot by the complementary power of the cubic
root and a polynomial base monomial reads one specified Laurent coefficient.
The proof uses the actual localization map, so it does not replace the native
residue by a separate coordinate pairing.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2TorusCubicTrace

open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (vertexCoefficient)
open CycleQ2SeedQuotientFiniteFree (Base)
open CycleQ2SeedCechLocalization

variable {R : Type} [CommRing R] [Nontrivial R]
    (φ : CoeffRing →+* R) (i : Fin 4) (h : IsUnit (φ vertexCoefficient))
    (S : Finset (Fin 3))

/-- This is a polynomial monomial inside the actual coefficient localization.
Its nonnegative exponents make the base coefficient regular on the chart. -/
def positiveBaseMonomial (b : Fin 3 →₀ ℕ) : Coefficients (R := R) S :=
  algebraMap (Base R) (Coefficients (R := R) S) (MvPolynomial.monomial b 1)

theorem positiveBaseMonomial_laurent (b : Fin 3 →₀ ℕ) :
    localizationToLaurent R S (positiveBaseMonomial (R := R) S b) =
      T R (castExponent b) := by
  rw [positiveBaseMonomial, localizationToLaurent_algebraMap,
    baseToLaurent_monomial]
  rfl

/-- The original residue of a regular monomial times a complementary root
power is precisely the selected coefficient of the original Laurent image. -/
theorem residueTrace_positive_complement (x : Cubic φ i h S) (j : Fin 3)
    (hx : ∀ l : Fin 3, j.val < l.val → (powerBasis φ i h S).repr x l = 0)
    (b : Fin 3 →₀ ℕ) :
    residueTrace φ i h S
        ((algebraMap (Coefficients (R := R) S) (Cubic φ i h S)
            (positiveBaseMonomial (R := R) S b) *
          (root φ i h S)^(2 - j.val)) * x) =
      (localizationToLaurent R S ((powerBasis φ i h S).repr x j)).coeff
        (fun q => -1 - (b q : ℤ)) := by
  change (localizationToLaurent R S
      (topCoefficient φ i h S
        ((algebraMap (Coefficients (R := R) S) (Cubic φ i h S)
            (positiveBaseMonomial (R := R) S b) *
          (root φ i h S)^(2 - j.val)) * x))).coeff (fun _ => -1) = _
  rw [native_top_scalar_complementaryPower φ i h S _ x j hx,
    map_mul, positiveBaseMonomial_laurent]
  rw [mul_comm, coeff_mul_T]
  rfl

end CycleQ2TorusCubicTrace

#print axioms CycleQ2TorusCubicTrace.residueTrace_positive_complement

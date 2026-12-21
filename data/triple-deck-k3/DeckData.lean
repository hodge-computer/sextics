import HodgeComputer.Constructions.ResidueCalculus.FiniteDifferentials
import HodgeComputer.Constructions.ResidueCalculus.PolynomialCalculus
import HodgeComputer.Verify

/-!
# The degree-twelve pencil

The coordinates, in order, are qx, qy, qa, q³, p³, with h = qr/p² held fixed.
The pencil and the source have degree twelve for weights (2,2,2,3,3).
-/

namespace DeckData
open MvPolynomial ResidueCalculus
noncomputable section

abbrev Line := MvPolynomial Unit ℂ
abbrev k := FractionRing Line
abbrev P := MvPolynomial (Fin 5) k
abbrev B := FractionRing P

def h : k := algebraMap Line k (X ())

def H : P :=
  let x := X (0 : Fin 5)
  let y := X (1 : Fin 5)
  let a := X (2 : Fin 5)
  let U := X (3 : Fin 5)
  let V := X (4 : Fin 5)
  (x^6 + y^6 + a^6 + U^4 + U^2 * V^2 + C h^6 * V^4) +
    C (5/7 : k) * (x*y^3*a^2 + x*y*a^4 + x*a^2*U*V + y^2*a*U^2 + C h^3*x^2*a*V^2)

def A : P := X 0 ^ 3 * X 2 ^ 3

def spatial (K F : Type*) [Field K] [Field F]
    [Algebra (MvPolynomial (Fin 5) K) F] [IsFractionRing (MvPolynomial (Fin 5) K) F]
    (i : Fin 5) : Derivation ℤ F F :=
  extendRingDerivation (integerPartial (R := K) i)

abbrev dx := spatial k B

/-- Rational exactness in the five spatial variables of the pencil. -/
def Exact : Prop :=
  ∃ w : Fin 5 → B, (∑ i, dx i (w i)) = algebraMap P B A / (algebraMap P B H)^2

end
end DeckData

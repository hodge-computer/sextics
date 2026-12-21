import Proposal.PowerGrading
import Mathlib.Algebra.Field.ZMod

/-!
# The moving contact

The first tritangent factor has a moving line and cubic. The second
uses a quadratic in the common coordinate. The two auxiliary parameters
vary the linear section and the allocation of the common sixth power.
-/

namespace Power.Contact

open MvPolynomial Power.Labels
noncomputable section

abbrev Axis := Base ⊕ Fin 2

abbrev Params (R : Type*) := Fin 47 → R

def center : Params ℤ :=
  ![1, 1, 1, 6, 1, 5, 3, 3, 5, 1, 1, 4, 6, 4, 1, 1,
    3, 3, 1, 1, 2, 1, 1, 1, 1, 4, 0, 1, 0, 1, 0, 4,
    1, 0, 1, 0, 2, 1, 0, 4, 1, 0, 1, 0, 2, 0, 0]

def tvec : Params ℤ :=
  ![4, 1, 3, 1, 6, 1, 0, 5, 5, 5, 2, 3, 4, 0, 4, 5,
    6, 4, 3, 1, 3, 2, 4, 1, 0, 0, 0, 0, 6, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def kvec : Params ℤ :=
  ![1, 1, 0, 0, 6, 2, 4, 4, 2, 6, 5, 6, 2, 6, 5, 4,
    5, 5, 4, 3, 6, 3, 2, 2, 1, 0, 0, 0, 0, 5, 0, 6,
    2, 0, 2, 0, 4, 4, 0, 2, 6, 0, 0, 0, 0, 0, 1]

variable {R : Type*} [CommRing R] (v u : Params R)

def line (x y : R) : R := v 0 * x + v 1 * y

def ell (x y : R) : R := v 2 * x + v 3 * y

def psi (x y z : R) : R :=
  v 4 * x^5 + v 5 * x^4 * y + v 6 * x^3 * y^2 +
    v 7 * x^2 * y^3 + v 8 * x * y^4 + v 9 * y^5 +
    v 10 * x^4 * z + v 11 * x^3 * y * z + v 12 * x^2 * y^2 * z +
    v 13 * x * y^3 * z + v 14 * y^4 * z + v 15 * x^3 * z^2 +
    v 16 * x^2 * y * z^2 + v 17 * x * y^2 * z^2 + v 18 * y^3 * z^2 +
    v 19 * x^2 * z^3 + v 20 * x * y * z^3 + v 21 * y^2 * z^3 +
    v 22 * x * z^4 + v 23 * y * z^4 + v 24 * z^5

def cubic (x y : R) : R :=
  v 25 * x^3 + v 26 * x^2 * y + v 27 * x * y^2 +
    v 28 * y^3

def quad (x y : R) : R :=
  v 29 * x^2 + v 30 * x * y + v 31 * y^2

def low (x y : R) : R :=
  v 32 * x^4 + v 33 * x^3 * y + v 34 * x^2 * y^2 +
    v 35 * x * y^3 + v 36 * y^4

def mid (x y : R) : R :=
  v 37 * x^2 + v 38 * x * y + v 39 * y^2

def other (x y : R) : R :=
  v 41 * x^3 + v 42 * x^2 * y + v 43 * x * y^2 +
    v 44 * y^3

def evenPart (x y z : R) : R :=
  low v x y + mid v x y * z^2 + v 40 * z^4

def first (x y z : R) : R :=
  (z - line v x y) * psi v x y z + 30 * cubic v x y ^ 2 -
    ell v x y ^ 6 - v 45 * x^4 * ell v x y ^ 2 - v 46 * z^6

def second (x y z : R) : R :=
  (z^2 - quad v x y) * evenPart v x y z - 30 * other v x y ^ 2 + v 46 * z^6

def dFirst (x y z : R) : R :=
  -line u x y * psi v x y z + (z - line v x y) * psi u x y z +
    60 * cubic v x y * cubic u x y - 6 * ell v x y ^ 5 * ell u x y -
    u 45 * x^4 * ell v x y ^ 2 - 2 * v 45 * x^4 * ell v x y * ell u x y - u 46 * z^6

def dSecond (x y z : R) : R :=
  -quad u x y * evenPart v x y z + (z^2 - quad v x y) * evenPart u x y z -
    60 * other v x y * other u x y + u 46 * z^6

abbrev Ternary (R : Type*) [CommRing R] := MvPolynomial (Fin 3) R

def A : Ternary R :=
  first (C ∘ v) (X 0) (X 1) (X 2) - (X 0 ^ 6 + X 1 ^ 6 + X 2 ^ 6)

def B : Ternary R :=
  second (C ∘ v) (X 0) (X 1) (X 2) - (X 0 ^ 6 + X 1 ^ 6)

def dA : Ternary R := dFirst (C ∘ v) (C ∘ u) (X 0) (X 1) (X 2)

def dB : Ternary R := dSecond (C ∘ v) (C ∘ u) (X 0) (X 1) (X 2)

def params : Base → R
  | .inl i => (A v).coeff i.val
  | .inr (.inl i) => (B v).coeff i.val
  | .inr (.inr _) => v 45

def delta : Base → R
  | .inl i => (dA v u).coeff i.val
  | .inr (.inl i) => (dB v u).coeff i.val
  | .inr (.inr _) => u 45

end
end Power.Contact

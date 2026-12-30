import HodgeComputer.Constructions.EllipticPoints.Basic

/-!
# Coordinate statements for the moving-point criterion

The index type selects the base derivations. Components of (m−1)-forms
are recorded in the basis obtained by contracting the coordinate volume.
-/

noncomputable section
namespace EllipticPoints
open RatFunc
variable {K : Type} [Field K] [CharZero K] {I : Type} [Fintype I]

/-- The even part of (16). A primitive is given by y h and the sᵢ. -/
def EvenExact (dx : Derivation ℚ (RatFunc K) (RatFunc K))
    (B : I → Derivation ℚ (RatFunc K) (RatFunc K)) (f : K) : Prop :=
  ∃ (h : RatFunc K) (s : I → RatFunc K), C f = op dx h + ∑ i, B i (s i)

/-- The moving-point identity (19) in contraction coordinates. The finite
set labels terms, so repetitions of either coordinate are allowed. -/
def Moving (d : I → Derivation ℚ K K) (f : K) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (a y : J → K) (v : I → K) (w : J → I → K),
    (∀ j, y j ^ 2 = a j ^ 3 + 1) ∧ (∀ j, y j ≠ 0) ∧
    (∀ j, ∑ i, d i (w j i) = 0) ∧
    f = (∑ i, d i (v i)) + ∑ j, a j / (2 * y j) * ∑ i, w j i * d i (a j)

/-- A family of base derivations and their extensions fixing the elliptic
coordinate, together with differentiation in that coordinate. -/
structure Frame (d : I → Derivation ℚ K K)
    (dx : Derivation ℚ (RatFunc K) (RatFunc K))
    (B : I → Derivation ℚ (RatFunc K) (RatFunc K)) : Prop where
  x : dx X = 1
  c : ∀ a, dx (C a) = 0
  bx : ∀ i, B i X = 0
  bc : ∀ i a, B i (C a) = C (d i a)
  comm : ∀ i, Function.Commute (B i) dx

end EllipticPoints

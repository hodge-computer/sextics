import HodgeComputer.Constructions.DoubleOctic.Twist
import HodgeComputer.Constructions.TwistedDeRham.Specialization

/-!
# Rational functions along a specialization line

Thin specialization of `HodgeComputer.Constructions.TwistedDeRham.Specialization`
to twist `α = 1/2` for `DoubleOctic`.
-/

namespace DoubleOctic.Line

open Polynomial DoubleOctic.Homotopy DoubleOctic.Twist ResidueCalculus
noncomputable section

export TwistedDeRham.Specialization (At At.polynomial At.add At.mul At.inv At.div At.neg At.sub
  At.nat At.int At.rat At.pow At.sum At.zero At.unique At.differentiate At.spatial At.parameter
  unit s space time time_s space_s commute at_s regularize)

variable {B L : Type*} [Field B] [Field L] [Algebra B[X] L] [IsFractionRing B[X] L]
variable {x H : L} {b h : B}

theorem space_eq_extend (D : Derivation ℤ B B) :
    space B L D = extendRingDerivation (extend D) := by
  have heq : coefficientPolynomialDerivation D = extend D := by
    ext p n
    rfl
  rw [space, heq]

theorem At.twisted [CharZero B] (hx : At x b) (hH : At H h) (hh : h ≠ 0) (D : Derivation ℤ B B) :
    At (op H (space B L D) x) (op h D b) :=
  TwistedDeRham.Specialization.At.twisted (1 / 2 : ℚ) hx hH hh D

theorem At.twisted_time [CharZero B] (hx : At x b) (hH : At H h) (hh : h ≠ 0) :
    ∃ c : B, At (op H (time B L) x) c :=
  TwistedDeRham.Specialization.At.twisted_time (1 / 2 : ℚ) hx hH hh

end
end DoubleOctic.Line

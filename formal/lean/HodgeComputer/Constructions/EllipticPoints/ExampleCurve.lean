import HodgeComputer.Constructions.EllipticPoints.Criterion
import HodgeComputer.Constructions.EllipticPoints.Independence
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The differential xω in the example of §11

For the first elliptic curve in (26), xω would be exact precisely if x
were in the image of the vector field dual to ω. Its nonzero x coefficient
in the even normal form rules this out.
-/

noncomputable section
namespace EllipticPoints.ExampleCurve

abbrev E := Elliptic ℂ

def D : Derivation ℚ E E := Elliptic.vertical (coord ℂ) (liftD_X _ _)

theorem dx : D Elliptic.x = 2 * Elliptic.y :=
  Elliptic.vertical_x _ _

theorem ny : (Elliptic.y : E) ≠ 0 := by
  intro h
  exact one_ne_zero (congrArg QuadraticAlgebra.im h)

theorem nonexact (h : E) : D h ≠ Elliptic.x := by
  intro he
  have hX : op (coord ℂ) h.im = RatFunc.X := congrArg QuadraticAlgebra.re he
  have hi := independent (coord ℂ) (liftD_X _ _) (fun a => by simp [coord])
    h.im 0 1 ∅ (fun _ => 0) (by simp) (by simpa using hX)
  exact one_ne_zero hi.2.1

end EllipticPoints.ExampleCurve

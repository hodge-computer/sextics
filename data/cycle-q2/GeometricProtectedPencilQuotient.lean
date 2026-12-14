import HodgeTarget
import Proposal.GeometricPencilDoubleCover

/-! Coordinate rings for the paired-sign quotient of the protected pencil in Chapter 3D.5. -/
noncomputable section

namespace CycleQ2ProtectedPencilQuotient

open CycleQ2PencilDoubleCover MvPolynomial
variable {R : Type} [CommRing R] [Algebra ℂ R]

/-- Restrict to Z5 = l Z2, keeping the pencil parameter in the coefficient ring. -/
def restrictFamily (l : R) : HodgeComputer.AmbientPoly 5 →ₐ[ℂ] Pol R :=
  aeval ![X 0, X 1, X 4, X 2, X 3, C l * X 4]

def equation (l : R) : Pol R :=
  X 0 ^ 6 + X 1 ^ 6 + X 2 ^ 6 + X 3 ^ 6 + C (1 + l ^ 6) * X 4 ^ 3 +
    C (algebraMap ℂ R (1 / 2)) * (X 0 ^ 3 * X 1 * X 2 * X 3 +
      C l * X 1 ^ 3 * X 3 * X 4 + C l * X 0 * X 2 * X 4 ^ 2)

def numerator (l : R) : Pol R :=
  C l * X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2 * X 3 ^ 2 * X 4 ^ 2

theorem restrict_F (l : R) :
    restrictFamily l HodgeSubmission.F = squareLast (equation l) := by
  simp [restrictFamily, HodgeSubmission.F, squareLast, equation]
  ring

theorem restrict_A (l : R) :
    restrictFamily l HodgeSubmission.A = squareLast (numerator l) := by
  simp [restrictFamily, HodgeSubmission.A, squareLast, numerator]
  ring

/-- Coordinates on the original cone cut out by the given sextic in this pencil chart. -/
abbrev Original (l : R) := Hyp (restrictFamily l HodgeSubmission.F)

def identifyOriginal (l : R) : Original l ≃ₐ[R] Source (equation l) :=
  Ideal.quotientEquivAlgOfEq R (congrArg (fun p : Pol R => Ideal.span {p}) (restrict_F l))

def pull (l : R) : Hyp (equation l) →ₐ[R] Original l :=
  (identifyOriginal l).symm.toAlgHom.comp (inclusion _)

def pairedSign (l : R) : Original l →ₐ[R] Original l :=
  (identifyOriginal l).symm.toAlgHom.comp ((involution _).comp (identifyOriginal l).toAlgHom)

theorem fixed_iff_unique_pull (l : R) (z : Original l) :
    pairedSign l z = z ↔ ∃! a : Hyp (equation l), pull l a = z := by
  let _ : Invertible (2 : R) := IsUnit.invertible
    (by simpa only [map_ofNat] using (isUnit_of_invertible (2 : ℂ)).map (algebraMap ℂ R))
  simpa [pairedSign, pull, AlgEquiv.symm_apply_eq] using fixed_iff (equation l) (identifyOriginal l z)

end CycleQ2ProtectedPencilQuotient

#print axioms CycleQ2ProtectedPencilQuotient.fixed_iff_unique_pull

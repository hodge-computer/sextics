import HodgeComputer.Constructions.EllipticPoints.GlobalLogMap
import HodgeComputer.Constructions.EllipticPoints.PoleCochain
import HodgeComputer.Constructions.EllipticPoints.FromAmbient

/-!
# The projective Poincaré residue map

This is a map on all classes of the projective complement. The proof
that the given class maps to the explicit global Čech cocycle takes
place before any restriction to the function field.
-/

noncomputable section
namespace EllipticPoints.Projective.AmbientSpace
open HodgeComputer.CechDeRham Forms Poincare
attribute [local instance] MvPolynomial.gradedAlgebra

def residueMap (n : ℕ) :
    H_dR (specBase ℂ O) (cover O) (Int.ofNat (n+2)) →ₗ[ℂ]
      Cohomology (Int.ofNat (n+1)) :=
  (Pole.diagram.global covered (R := O) (s := base) (V := atlas)
      (A := Pole.regular) (B := Pole.punctured) Pole.fromO Pole.resB_fromO n).comp
    (affineClass ℂ O _).symm.toLinearMap

/-- H⁵(ℙ⁵ ∖ X) → H⁴(X). -/
def resX : ComplementH →ₗ[ℂ] Cohomology 4 := residueMap 3

theorem pole_image : resX complementClass = residue := by
  change Pole.diagram.global covered (R := O) (s := base) (V := atlas)
      (A := Pole.regular) (B := Pole.punctured) Pole.fromO Pole.resB_fromO 3
    ((affineClass ℂ O 5).symm (affineClass ℂ O 5 globalClass)) = _
  rw [LinearEquiv.symm_apply_apply]
  exact Pole.diagram.global_of_correction covered (R := O) (s := base) (V := atlas)
      (A := Pole.regular) (B := Pole.punctured) Pole.fromO Pole.resB_fromO
    globalForm Pole.corrections residueData Pole.vertex_law Pole.edge_law global_closed

theorem support_pole : Solvable ↔ CartierSupport (resX complementClass) := by
  rw [pole_image]
  exact criterion

end EllipticPoints.Projective.AmbientSpace

import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.Algebra.Category.Ring.Limits

/-! The unchanged additive structure sheaf, separated from affine derived cohomology. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2GeometricProjectiveHOne
open CategoryTheory AlgebraicGeometry TopologicalSpace
abbrev additiveForget : CommRingCat.{0} ⥤ AddCommGrpCat.{0} :=
  forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat

def structureAdditiveSheaf (X : Scheme.{0}) :
    Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} :=
  (sheafCompose _ additiveForget).obj X.sheaf

end CycleQ2GeometricProjectiveHOne
end

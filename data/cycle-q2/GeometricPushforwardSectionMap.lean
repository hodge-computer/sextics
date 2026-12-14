import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! The semilinear map on sections of a direct image.
Prepared for fqlx with OpenAI ChatGPT assistance. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2LiteralAbelJacobiQPullback

open CategoryTheory Opposite AlgebraicGeometry
variable {X Y : Scheme.{0}} (j : X ⟶ Y) {M : Y.Modules} {N : X.Modules}
  (φ : M ⟶ (Scheme.Modules.pushforward j).obj N)

/-- The section map from the pushforward morphism, with its scalar ring map exposed. -/
def onSections (U : Y.Opens) : M.val.obj (op U) →ₛₗ[(j.app U).hom] N.val.obj (op (j ⁻¹ᵁ U)) where
  toFun := φ.val.app (op U)
  map_add' := (φ.val.app (op U)).hom.map_add
  map_smul' := (φ.val.app (op U)).hom.map_smul

end CycleQ2LiteralAbelJacobiQPullback
end

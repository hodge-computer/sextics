import Proposal.CechFixedH3Dimension
import Proposal.GeometricWeightedSexticAction

/-!
# The original four-coordinate cover and its actual cyclic action

This specializes the public fixed de Rham bound to the weighted sextic
model, using its published coordinate opens and published automorphism.
The geometric bounds on its four fixed columns remain separate proofs.

Prepared with OpenAI ChatGPT assistance. Development elaboration and
independent kernel replay are recorded separately from full verification.
-/

set_option autoImplicit false

noncomputable section
namespace CycleQ2NativeFixedDeRham

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham Module
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold
open CycleQ2GenericOrbitAction

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)
  (h : IsUnit (φ vertexCoefficient)) (z : K) (hz : z ^ 3 = 1)

local instance modelSeparated : (threefold φ).IsSeparated := by
  change (Proj _).IsSeparated
  infer_instance

def coordinateCover : FinAffineCover (threefold φ) where
  m := 4
  open_ := coordinateOpen φ
  isAffine i := IsAffine.of_isIso (coordinateChart φ i).hom
  covers := coordinateOpens_cover φ h

theorem coordinateCover_stable (i : Fin (coordinateCover φ h).m) :
    (coordinateCover φ h).open_ i ≤
      (modelIso φ z hz).hom ⁻¹ᵁ (coordinateCover φ h).open_ i :=
  (model_preimage_coordinate φ z hz i).ge

/-- The actual fixed column on the original ordinary relative form complex. -/
abbrev FixedColumn (p : ℕ) (q : ℤ) :=
  CycleQ2CechFixedH3Dimension.FixedColumn (model_over φ z hz)
    (coordinateCover φ h) (coordinateCover_stable φ h z hz) p q

variable
  [Module.Finite K (FixedColumn φ h z hz 0 3)]
  [Module.Finite K (FixedColumn φ h z hz 1 2)]
  [Module.Finite K (FixedColumn φ h z hz 2 1)]
  [Module.Finite K (FixedColumn φ h z hz 3 0)]

/-- The four actual column bounds imply the exact public fixed H³ bound. -/
theorem fixed_H_dR_three_le_sixty_six (hX : Nonempty (FinAffineCover (threefold φ)))
    (h₀ : finrank K (FixedColumn φ h z hz 0 3) = 0)
    (h₁ : finrank K (FixedColumn φ h z hz 1 2) ≤ 33)
    (h₂ : finrank K (FixedColumn φ h z hz 2 1) ≤ 33)
    (h₃ : finrank K (FixedColumn φ h z hz 3 0) = 0) :
    Module.Finite K (LinearMap.ker (H_dR_pullback (model_over φ z hz) hX hX 3 - LinearMap.id)) ∧
      finrank K (LinearMap.ker (H_dR_pullback (model_over φ z hz) hX hX 3 - LinearMap.id)) ≤ 66 :=
  CycleQ2CechFixedH3Dimension.fixed_H_dR_three_le_sixty_six
    (model_over φ z hz) (coordinateCover φ h) (coordinateCover_stable φ h z hz)
    (model_cube φ z hz) hX h₀ h₁ h₂ h₃

end CycleQ2NativeFixedDeRham
end

#print axioms CycleQ2NativeFixedDeRham.coordinateCover
#print axioms CycleQ2NativeFixedDeRham.fixed_H_dR_three_le_sixty_six

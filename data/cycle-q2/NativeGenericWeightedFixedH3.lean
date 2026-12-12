import Proposal.NativeFixedWeightedH3
import Proposal.NativeGenericPositiveCertificates
import Proposal.NativeGenericJacobianFrameImage
import Proposal.GenericOriginalPrimitiveRoot

/-! # The fixed bound for the original generic weighted sextic and marked root

All certificates here are the original proved generic certificates.
Prepared with OpenAI ChatGPT assistance.
-/
set_option autoImplicit false
noncomputable section
namespace CycleQ2NativeGenericWeightedFixedH3

open AlgebraicGeometry CategoryTheory Module
open HodgeComputer.CechDeRham
open CycleQ2MonicGenericAmbientChart (K)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2GeometricHodgeThreefold (threefold toBase)
open CycleQ2GenericNativeCanonicalTwoHOne (chartGradientUnit vertexUnit)
open CycleQ2NativeGenericJacobianFrameImage (frame_unit)
open CycleQ2GenericOrbitAction (modelIso model_over primitive primitive_root primitive_ne_one)

attribute [local instance 2000] Field.toCommRing

local instance modelSeparated : (threefold coeff).IsSeparated := by
  change (Proj _).IsSeparated
  infer_instance

theorem finite_finrank_le (coverM : Nonempty (FinAffineCover (threefold coeff))) :
    Module.Finite K
      (LinearMap.ker (H_dR_pullback (K := K) (X := threefold coeff) (Y := threefold coeff)
        (sX := toBase coeff) (sY := toBase coeff)
        (f := (modelIso coeff primitive primitive_root.pow_eq_one).hom)
        (model_over coeff primitive primitive_root.pow_eq_one)
        coverM coverM 3 - LinearMap.id)) ∧
      finrank K
        (LinearMap.ker (H_dR_pullback (K := K) (X := threefold coeff) (Y := threefold coeff)
          (sX := toBase coeff) (sY := toBase coeff)
          (f := (modelIso coeff primitive primitive_root.pow_eq_one).hom)
          (model_over coeff primitive primitive_root.pow_eq_one)
          coverM coverM 3 - LinearMap.id)) ≤ 66 :=
  CycleQ2NativeFixedWeightedH3.finite_finrank_le (K := K) coeff vertexUnit chartGradientUnit
    primitive primitive_root.pow_eq_one primitive_ne_one (frame_unit 6 1) coverM

end CycleQ2NativeGenericWeightedFixedH3
end
#print axioms CycleQ2NativeGenericWeightedFixedH3.finite_finrank_le

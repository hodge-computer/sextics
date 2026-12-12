import Proposal.SharedNativeConormalFaces
import Proposal.GenericMonicGradientCertificate

/-!
# Specialization of the actual conormal presentation to the monic generic field

SOURCE-ONLY: elaboration and independent kernel replay are pending.

This file isolates the concrete incidence-field import. The geometric maps
and their local exactness are constructed in the smaller preceding modules.
The original gradientOpen_unit supplies their exact smoothness condition.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2GenericNativeConormalFaces

open AlgebraicGeometry CategoryTheory
open CycleQ2GeometricHodgeThreefold (threefold coordinateOpen)
open CycleQ2HodgeCotangentEulerSheaf (conormalMap)
open CycleQ2NativeRelativeCotangentFrames (nativeForm)
open CycleQ2NativeRelativeConormalExact (conormal_section_injective)
open CycleQ2NativeRelativeConormalFaces (intersection_exact intersection_surjective)
open CycleQ2MonicGenericSmooth (coeff gradientOpen_unit)

/-- All three exactness assertions for the original generic incidence
threefold, on every nonempty standard native Čech face. Smoothness is
discharged by the original generic gradient certificate. -/
theorem intersection_presentation (i : Fin 4) (S : Finset (Fin 4)) (hi : i ∈ S) :
    Function.Injective ((conormalMap coeff).app (S.inf (coordinateOpen coeff))) ∧
      Function.Exact ((conormalMap coeff).app (S.inf (coordinateOpen coeff)))
        (nativeForm coeff i (S.inf (coordinateOpen coeff)) (Finset.inf_le hi)) ∧
      Function.Surjective
        (nativeForm coeff i (S.inf (coordinateOpen coeff)) (Finset.inf_le hi)) := by
  refine ⟨?_, intersection_exact coeff i S hi, intersection_surjective coeff i S hi⟩
  exact conormal_section_injective coeff i (S.inf (coordinateOpen coeff))
    (Finset.inf_le hi)
    (CycleQ2GeometricHodgeThreefold.chartGradient_span coeff gradientOpen_unit i)

end CycleQ2GenericNativeConormalFaces

namespace CycleQ2GenericSharedConormalFaces

open AlgebraicGeometry CategoryTheory
open CycleQ2GeometricHodgeThreefold (coordinateOpen)
open CycleQ2HodgeCotangentEulerSheaf (conormalMap)
open CycleQ2SharedNativeConormalFaces
open CycleQ2MonicGenericSmooth (coeff)

attribute [local instance] CycleQ2NativeRelativeCotangentFrames.sectionsAlgebra
attribute [local instance] CycleQ2SharedNativeConormalFaces.structuralModule

/-- A source-bound presentation of the actual shared generic one-form
section module on each original nonempty Čech face. -/
theorem intersection_presentation (i : Fin 4) (S : Finset (Fin 4)) (hi : i ∈ S) :
    Function.Injective ((conormalMap coeff).app (S.inf (coordinateOpen coeff))) ∧
      Function.Exact ((conormalMap coeff).app (S.inf (coordinateOpen coeff)))
        (nativeToSharedOne coeff i (S.inf (coordinateOpen coeff)) (Finset.inf_le hi)) ∧
      Function.Surjective
        (nativeToSharedOne coeff i (S.inf (coordinateOpen coeff)) (Finset.inf_le hi)) :=
  ⟨(CycleQ2GenericNativeConormalFaces.intersection_presentation i S hi).1,
    shared_intersection_exact coeff i S hi,
    shared_intersection_surjective coeff i S hi⟩

end CycleQ2GenericSharedConormalFaces

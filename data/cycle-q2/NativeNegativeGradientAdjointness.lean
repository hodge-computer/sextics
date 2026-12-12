import Proposal.GeometricHodgeCotangentEulerSheaf
import Proposal.NativePositiveHomogeneousNormal

/-!
# The original negative gradient and complementary multiplication

Multiplication by the actual degree-six polynomial P times a partial
derivative of the original equation is the composite of the corresponding
negative conormal component and multiplication by P. This is an equality
of the original sheaf morphisms O(-6) to O(0), valid over the original
coefficient specialization and on every open. No trace, pairing, or
cohomology correspondence is assumed.

Prepared with OpenAI ChatGPT assistance. Development verification is
recorded separately from protected proposal acceptance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2NativeNegativeGradientAdjointness

open AlgebraicGeometry CategoryTheory MvPolynomial
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2GeometricHodgeThreefold (threefold equation quotient quotient_mem_grade)
open CycleQ2HodgeThreefoldTwist (twist cocycle multiply)
open CycleQ2HodgeTwistRatios (U normalized)
open CycleQ2HodgeAtlasLine (component component_injective)
open CycleQ2HodgeEulerSheaf (partialValue partial_mem multiply_component)
open CycleQ2HodgeCotangentEulerSheaf (normalComponent)
open CycleQ2NativePositiveHomogeneousNormal
  (jacobianProduct_homogeneous normalized_jacobianProduct)

variable {R : Type} [CommRing R] (φ : CoeffRing →+* R)

/-- The genuine section maps agree on every open, by the original
homogeneous coordinates and multiplication in each actual chart. -/
theorem multiply_jacobianProduct_apply (V : (threefold φ).Opens) (j : Fin 5)
    (P : MvPolynomial (Fin 5) R)
    (hP : P.IsWeightedHomogeneous geometricWeight (geometricWeight j))
    (s : Γ(twist φ (-6),V)) :
    (multiply φ (quotient φ (P * pderiv j (equation φ)))
      (quotient_mem_grade φ _ (jacobianProduct_homogeneous φ j P hP))
      (-6) 0 (by norm_num)).app V s =
    (multiply φ (quotient φ P) (quotient_mem_grade φ P hP)
      (-(geometricWeight j : ℤ)) 0 (by simp)).app V
      ((normalComponent φ j).app V s) := by
  apply component_injective (cocycle φ 0) V
  intro i
  have hm : component (cocycle φ (-(geometricWeight j : ℤ))) i V
      ((normalComponent φ j).app V s) =
      normalized φ i (partialValue φ j) (partial_mem φ j) (V ⊓ U φ i) inf_le_right *
        component (cocycle φ (-6)) i V s :=
    multiply_component φ (partialValue φ j) (partial_mem φ j) (-6)
      (-(geometricWeight j : ℤ)) (by fin_cases j <;> decide) i V s
  calc
    _ = normalized φ i (quotient φ (P * pderiv j (equation φ)))
        (quotient_mem_grade φ _ (jacobianProduct_homogeneous φ j P hP))
        (V ⊓ U φ i) inf_le_right * component (cocycle φ (-6)) i V s :=
      multiply_component φ _ _ (-6) 0 (by norm_num) i V s
    _ = normalized φ i (quotient φ P) (quotient_mem_grade φ P hP)
        (V ⊓ U φ i) inf_le_right *
        (normalized φ i (partialValue φ j) (partial_mem φ j)
          (V ⊓ U φ i) inf_le_right * component (cocycle φ (-6)) i V s) := by
      rw [normalized_jacobianProduct φ j P hP]
      ring
    _ = normalized φ i (quotient φ P) (quotient_mem_grade φ P hP)
        (V ⊓ U φ i) inf_le_right *
        component (cocycle φ (-(geometricWeight j : ℤ))) i V
          ((normalComponent φ j).app V s) :=
      congrArg (fun x => normalized φ i (quotient φ P) (quotient_mem_grade φ P hP)
        (V ⊓ U φ i) inf_le_right * x) hm.symm
    _ = _ := (multiply_component φ (quotient φ P) (quotient_mem_grade φ P hP)
      (-(geometricWeight j : ℤ)) 0 (by simp) i V ((normalComponent φ j).app V s)).symm

/-- The actual negative conormal component is adjoint to the original
homogeneous normal generator, before applying any trace or cohomology. -/
theorem multiply_jacobianProduct (j : Fin 5) (P : MvPolynomial (Fin 5) R)
    (hP : P.IsWeightedHomogeneous geometricWeight (geometricWeight j)) :
    multiply φ (quotient φ (P * pderiv j (equation φ)))
      (quotient_mem_grade φ _ (jacobianProduct_homogeneous φ j P hP))
      (-6) 0 (by norm_num) =
    normalComponent φ j ≫
      multiply φ (quotient φ P) (quotient_mem_grade φ P hP)
        (-(geometricWeight j : ℤ)) 0 (by simp) := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro O
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  exact multiply_jacobianProduct_apply φ O.unop j P hP s

end CycleQ2NativeNegativeGradientAdjointness

#print axioms CycleQ2NativeNegativeGradientAdjointness.multiply_jacobianProduct_apply
#print axioms CycleQ2NativeNegativeGradientAdjointness.multiply_jacobianProduct

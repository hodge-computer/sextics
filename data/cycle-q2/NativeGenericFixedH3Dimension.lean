import Proposal.NativeFixedDeRham
import Proposal.SchemeIsoFixedDeRham
import Proposal.GeometricGenericOrbitAction
import Proposal.NativeGenericWeightedFixedH3

/-!
# Transport to the exact generic fixed space used in the submission

The weighted model is related to the incidence ambient fiber by the
published genericHodgeIso. Its original cyclic action is conjugated by
that same isomorphism. The conclusion is the literal fixed kernel on
the incidence fiber, for any cover witness used by the submission.

Prepared with OpenAI ChatGPT assistance. Development elaboration and
independent kernel replay are recorded separately from full verification.
-/

set_option autoImplicit false

noncomputable section
namespace CycleQ2NativeGenericFixedH3Dimension

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham Module
open CycleQ2MonicGenericAmbientChart (K genericCoeff_vertex)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2GeometricHodgeThreefold
open CycleQ2GenericOrbitAction
open CycleQ2GenericHodgeModel (genericHodgeIso genericHodgeIso_over)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient)
open CycleQ2NativeWeightedCover (ambientToField ambient_separated)

local instance modelSeparated : (threefold coeff).IsSeparated := by
  change (Proj _).IsSeparated
  infer_instance

local instance nativeSeparated : genericAmbient.IsSeparated := ambient_separated

theorem vertex_unit : IsUnit (coeff vertexCoefficient) := by
  rw [genericCoeff_vertex]
  exact isUnit_one

abbrev FixedColumn (p : ℕ) (q : ℤ) :=
  CycleQ2NativeFixedDeRham.FixedColumn coeff vertex_unit primitive primitive_root.pow_eq_one p q

theorem action_intertwines :
    genericHodgeIso.hom ≫ generator.hom =
      (modelIso coeff primitive primitive_root.pow_eq_one).hom ≫ genericHodgeIso.hom := by
  change genericHodgeIso.hom ≫ (genericHodgeIso.inv ≫ _ ≫ genericHodgeIso.hom) = _
  rw [Iso.hom_inv_id_assoc]

section Conditional

variable
  [Module.Finite K (FixedColumn 0 3)]
  [Module.Finite K (FixedColumn 1 2)]
  [Module.Finite K (FixedColumn 2 1)]
  [Module.Finite K (FixedColumn 3 0)]

/-- Once the four native geometric column estimates are proved, this gives
the exact finite-dimensional bound requested by hgeometry. -/
theorem fixed_H_dR_three_le_sixty_six (coverT : Nonempty (FinAffineCover genericAmbient))
    (h₀ : finrank K (FixedColumn 0 3) = 0)
    (h₁ : finrank K (FixedColumn 1 2) ≤ 33)
    (h₂ : finrank K (FixedColumn 2 1) ≤ 33)
    (h₃ : finrank K (FixedColumn 3 0) = 0) :
    Module.Finite K (LinearMap.ker (H_dR_pullback generator_over coverT coverT 3 - LinearMap.id)) ∧
      finrank K (LinearMap.ker (H_dR_pullback generator_over coverT coverT 3 - LinearMap.id)) ≤ 66 := by
  let coverM : Nonempty (FinAffineCover (threefold coeff)) :=
    ⟨CycleQ2NativeFixedDeRham.coordinateCover coeff vertex_unit⟩
  obtain ⟨hfinite, hbound⟩ := CycleQ2NativeFixedDeRham.fixed_H_dR_three_le_sixty_six
    coeff vertex_unit primitive primitive_root.pow_eq_one coverM h₀ h₁ h₂ h₃
  let : Module.Finite K
    (LinearMap.ker (H_dR_pullback (model_over coeff primitive primitive_root.pow_eq_one)
      coverM coverM 3 - LinearMap.id)) := hfinite
  exact CycleQ2SchemeIsoFixedDeRham.finite_dimension_transfer genericHodgeIso genericHodgeIso_over
    coverM coverT (model_over coeff primitive primitive_root.pow_eq_one) generator_over
    action_intertwines 3 66 hbound

end Conditional

/-- The exact original fixed kernel, with its geometric column bounds
supplied by the native residue, conormal, and trace constructions. -/
theorem required_fixed_space (coverT : Nonempty (FinAffineCover genericAmbient)) :
    Module.Finite K (LinearMap.ker
      (H_dR_pullback generator_over coverT coverT 3 - LinearMap.id)) ∧
      finrank K (LinearMap.ker
        (H_dR_pullback generator_over coverT coverT 3 - LinearMap.id)) ≤ 66 := by
  let coverM : Nonempty (FinAffineCover (threefold coeff)) :=
    ⟨CycleQ2NativeFixedDeRham.coordinateCover coeff vertex_unit⟩
  obtain ⟨hfinite, hbound⟩ :=
    CycleQ2NativeGenericWeightedFixedH3.finite_finrank_le coverM
  letI : Module.Finite K (LinearMap.ker
    (H_dR_pullback (model_over coeff primitive primitive_root.pow_eq_one)
      coverM coverM 3 - LinearMap.id)) := hfinite
  exact CycleQ2SchemeIsoFixedDeRham.finite_dimension_transfer
    genericHodgeIso genericHodgeIso_over coverM coverT
    (model_over coeff primitive primitive_root.pow_eq_one) generator_over
    action_intertwines 3 66 hbound

end CycleQ2NativeGenericFixedH3Dimension
end

#print axioms CycleQ2NativeGenericFixedH3Dimension.action_intertwines
#print axioms CycleQ2NativeGenericFixedH3Dimension.fixed_H_dR_three_le_sixty_six
#print axioms CycleQ2NativeGenericFixedH3Dimension.required_fixed_space

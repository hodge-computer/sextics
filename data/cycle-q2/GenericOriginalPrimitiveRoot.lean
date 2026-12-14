import Proposal.OriginalComplexCubeRoot
import Proposal.GenericMonicGradientCertificate

/-! The image of the original marked cube root in the original generic field.
Exact dependency extraction. Prepared with OpenAI ChatGPT assistance. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2GenericOrbitAction
open CycleQ2MonicGenericAmbientChart (K)

/-- The image of the primitive root used by the original marked orbit. -/
abbrev primitive : K := algebraMap ℂ K CycleQ2LinkageComponentAlgebra.complexRoot

theorem primitive_root : IsPrimitiveRoot primitive 3 :=
  CycleQ2LinkageComponentAlgebra.complexRoot_primitive.map_of_injective
    (algebraMap ℂ K).injective

theorem primitive_ne_one : primitive ≠ 1 := primitive_root.ne_one (by decide)
end CycleQ2GenericOrbitAction
end
#print axioms CycleQ2GenericOrbitAction.primitive_root
#print axioms CycleQ2GenericOrbitAction.primitive_ne_one

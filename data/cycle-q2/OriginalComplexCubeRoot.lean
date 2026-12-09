import Mathlib.RingTheory.RootsOfUnity.Complex

/-! The original complex cube root and its original primitive-root proof.
Exact dependency extraction. Prepared with OpenAI ChatGPT assistance. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2LinkageComponentAlgebra

def complexRoot : ℂ := Complex.exp (2*(Real.pi:ℂ)*Complex.I/3)

theorem complexRoot_primitive : IsPrimitiveRoot complexRoot 3 :=
  Complex.isPrimitiveRoot_exp 3 (by decide)

end CycleQ2LinkageComponentAlgebra
end
#print axioms CycleQ2LinkageComponentAlgebra.complexRoot_primitive

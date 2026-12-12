import HodgeComputer.Constructions.CechDeRham.Core

/-! A scalar-twisted square on the original complexes induces the same
square on their original quotient cohomology. Prepared with OpenAI
ChatGPT assistance. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2KComplexTwistedNaturality
open HodgeComputer.CechDeRham
universe u v
variable {K : Type u} [CommRing K] {C D : KComplex.{u,v} K}
  (a : KChainMap C C) (b : KChainMap D D) (f : KChainMap C D) (c : K)

/-- The scalar appears only in the actual cochain square. -/
theorem mapH (h : ∀ (n : ℤ) (x : C.obj n), b.f n (f.f n x) = c • f.f n (a.f n x))
    (n : ℤ) (x : C.H n) :
    b.mapH n (f.mapH n x) = c • f.mapH n (a.mapH n x) := by
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    change Submodule.Quotient.mk _ = c • Submodule.Quotient.mk _
    rw [← Submodule.Quotient.mk_smul]
    apply congrArg Submodule.Quotient.mk
    exact Subtype.ext (h n x.val)

end CycleQ2KComplexTwistedNaturality
#print axioms CycleQ2KComplexTwistedNaturality.mapH

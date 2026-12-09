import Mathlib.AlgebraicGeometry.Restrict

/-! Exact pure-foundation extraction from the pinned aa6b96f proposal.
The original public names, statements, definitions and proof bodies are retained.
Only enclosing context and import placement are narrowed. See the extraction
manifest and exact source patches under recovery/pure-foundation-extraction.
Prepared with OpenAI ChatGPT assistance. -/

set_option autoImplicit false
noncomputable section

namespace CycleQ2SmoothRelativeFrames
open AlgebraicGeometry CategoryTheory
variable {F : Type} [Field F] {X : Scheme.{0}}
variable (f : X ⟶ Spec (CommRingCat.of F))

/-- The coefficient algebra on the original sections of an open of a scheme over a field. -/
def sectionCoefficients (V : X.Opens) : F →+* Γ(X, V) :=
  ((Scheme.ΓSpecIso (CommRingCat.of F)).inv ≫ f.appLE ⊤ V
    (by rw [Scheme.Hom.preimage_top]; exact le_top)).hom

end CycleQ2SmoothRelativeFrames

namespace CycleQ2RelativeAffineOverlap
open AlgebraicGeometry CategoryTheory Opposite
open CycleQ2SmoothRelativeFrames
variable {F : Type} [Field F] {X : Scheme.{0}}
variable (f : X ⟶ Spec (CommRingCat.of F))

/-- Restriction of sections over the given base field. -/
def restrict {U V : X.Opens} (h : V ≤ U) :
    letI : Algebra F Γ(X, U) := (sectionCoefficients f U).toAlgebra
    letI : Algebra F Γ(X, V) := (sectionCoefficients f V).toAlgebra
    Γ(X, U) →ₐ[F] Γ(X, V) := by
  letI : Algebra F Γ(X, U) := (sectionCoefficients f U).toAlgebra
  letI : Algebra F Γ(X, V) := (sectionCoefficients f V).toAlgebra
  refine { toRingHom := (X.presheaf.map (homOfLE h).op).hom, commutes' := ?_ }
  intro a
  change (X.presheaf.map (homOfLE h).op) (sectionCoefficients f U a) = sectionCoefficients f V a
  unfold sectionCoefficients
  change (((Scheme.ΓSpecIso _).inv ≫ f.appLE ⊤ U _) ≫ X.presheaf.map (homOfLE h).op) a =
    ((Scheme.ΓSpecIso _).inv ≫ f.appLE ⊤ V _) a
  rw [Category.assoc, Scheme.Hom.appLE_map]

end CycleQ2RelativeAffineOverlap
end

#print axioms CycleQ2RelativeAffineOverlap.restrict

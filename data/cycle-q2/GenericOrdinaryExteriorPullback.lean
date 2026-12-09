import Proposal.GenericSemilinearExterior
import Mathlib.RingTheory.Kaehler.Basic

/-! Exact pure-foundation extraction from the pinned aa6b96f proposal.
The original public names, statements, definitions and proof bodies are retained.
Only enclosing context and import placement are narrowed. See the extraction
manifest and exact source patches under recovery/pure-foundation-extraction.
Prepared with OpenAI ChatGPT assistance. -/

set_option autoImplicit false
noncomputable section

open scoped KaehlerDifferential
namespace CycleQ2WeightedCoordinateExterior
abbrev Form (L W : Type*) [CommRing L] [CommRing W] [Algebra L W] (p : ℕ) := ⋀[W]^p Ω[W⁄L]
end CycleQ2WeightedCoordinateExterior

namespace CycleQ2ExactFrameThreeDeRham
open CycleQ2WeightedCoordinateExterior
open CycleQ2GeometricExteriorSheaf (exteriorMap exteriorMap_wedge)
variable {K A B : Type} [CommRing K] [CommRing A] [CommRing B]
  [Algebra K A] [Algebra K B]

/-- The native ordinary Kähler pullback for any algebra map between charts. -/
def onePullback (φ : A →ₐ[K] B) : Ω[A⁄K] →ₛₗ[φ.toRingHom] Ω[B⁄K] := by
  letI : Algebra A B := φ.toRingHom.toAlgebra
  letI : IsScalarTower K A B := IsScalarTower.of_algHom φ
  let l := KaehlerDifferential.map K K A B
  exact
    { toFun := l
      map_add' := l.map_add
      map_smul' := fun a x => (l.map_smul a x).trans (IsScalarTower.algebraMap_smul B a (l x)).symm }

theorem onePullback_d (φ : A →ₐ[K] B) (a : A) :
    onePullback φ (KaehlerDifferential.D K A a) = KaehlerDifferential.D K B (φ a) := by
  let : Algebra A B := φ.toRingHom.toAlgebra
  let : IsScalarTower K A B := IsScalarTower.of_algHom φ
  exact KaehlerDifferential.map_D K K A B a

def exteriorPullback (φ : A →ₐ[K] B) (p : ℕ) :
    Form K A p →ₛₗ[φ.toRingHom] Form K B p :=
  exteriorMap φ.toRingHom (onePullback φ) p

theorem exteriorPullback_d (φ : A →ₐ[K] B) (p : ℕ) (a : Fin p → A) :
    exteriorPullback φ p (exteriorPower.ιMulti A p (KaehlerDifferential.D K A ∘ a)) =
      exteriorPower.ιMulti B p (KaehlerDifferential.D K B ∘ (φ ∘ a)) := by
  rw [exteriorPullback, exteriorMap_wedge]
  exact congrArg (exteriorPower.ιMulti B p) (funext fun i => onePullback_d φ (a i))

end CycleQ2ExactFrameThreeDeRham

namespace CycleQ2AffineDeRhamFunctorial
open CycleQ2ExactFrameThreeDeRham CycleQ2GeometricExteriorSheaf CycleQ2WeightedCoordinateExterior
variable {K A B C : Type} [CommRing K] [CommRing A] [CommRing B] [CommRing C]
  [Algebra K A] [Algebra K B] [Algebra K C]

theorem onePullback_id (ω : Ω[A⁄K]) :
    onePullback (AlgHom.id K A) ω = ω := by
  have h : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D K A)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  induction h using Submodule.span_induction with
  | mem ω h =>
    obtain ⟨a,rfl⟩ := h
    exact onePullback_d _ a
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add,ha,hb]
  | smul a ω _ h => rw [map_smulₛₗ,h]; rfl

theorem onePullback_comp (f : A →ₐ[K] B) (g : B →ₐ[K] C) (ω : Ω[A⁄K]) :
    onePullback (g.comp f) ω = onePullback g (onePullback f ω) := by
  have h : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D K A)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  induction h using Submodule.span_induction with
  | mem ω h =>
    obtain ⟨a,rfl⟩ := h
    rw [onePullback_d, onePullback_d, onePullback_d]
    rfl
  | zero => simp only [map_zero]
  | add a b _ _ ha hb => simp only [map_add,ha,hb]
  | smul a ω _ h => rw [map_smulₛₗ,map_smulₛₗ,map_smulₛₗ,h]; rfl

theorem exteriorPullback_id (p : ℕ) (ω : Form K A p) :
    exteriorPullback (AlgHom.id K A) p ω = ω :=
  exteriorMap_identity _ _ (fun _ => rfl) onePullback_id p ω

theorem exteriorPullback_comp (f : A →ₐ[K] B) (g : B →ₐ[K] C) (p : ℕ) (ω : Form K A p) :
    exteriorPullback (g.comp f) p ω = exteriorPullback g p (exteriorPullback f p ω) :=
  exteriorMap_composition _ _ _ _ _ _ (fun _ => rfl) (onePullback_comp f g) p ω

end CycleQ2AffineDeRhamFunctorial

namespace CycleQ2CotangentLocalizationTower

open Algebra KaehlerDifferential
open CycleQ2ExactFrameThreeDeRham (onePullback onePullback_d)
open CycleQ2AffineDeRhamFunctorial (onePullback_comp)

variable {k A B C : Type} [CommRing k] [CommRing A] [CommRing B] [CommRing C]
  [Algebra k A] [Algebra k B] [Algebra k C]
  [Algebra A B] [Algebra A C] [Algebra B C]
  [IsScalarTower k A B] [IsScalarTower k B C] [IsScalarTower k A C] [IsScalarTower A B C]

omit [Algebra k C] [Algebra A C] [Algebra B C]
  [IsScalarTower k B C] [IsScalarTower k A C] [IsScalarTower A B C] in
theorem pullback_algebraMap (ω : Ω[A⁄k]) :
    onePullback (IsScalarTower.toAlgHom k A B) ω = KaehlerDifferential.map k k A B ω := by
  have h : ω ∈ Submodule.span A (Set.range (D k A)) := by
    rw [span_range_derivation]
    trivial
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    rw [onePullback_d, KaehlerDifferential.map_D]
    rfl
  | zero => simp only [map_zero]
  | add a b _ _ ha hb => simp only [map_add, ha, hb]
  | smul a b _ hb =>
    rw [map_smulₛₗ, hb, map_smul]
    exact IsScalarTower.algebraMap_smul B a _

theorem map_tower (ω : Ω[A⁄k]) :
    KaehlerDifferential.map k k B C (KaehlerDifferential.map k k A B ω) =
      KaehlerDifferential.map k k A C ω := by
  have h : (IsScalarTower.toAlgHom k B C).comp (IsScalarTower.toAlgHom k A B) =
      IsScalarTower.toAlgHom k A C :=
    AlgHom.ext (fun x => (IsScalarTower.algebraMap_apply A B C x).symm)
  rw [← pullback_algebraMap (A := B) (B := C) (KaehlerDifferential.map k k A B ω),
    ← pullback_algebraMap (A := A) (B := B) ω, ← onePullback_comp, h,
    pullback_algebraMap (A := A) (B := C) ω]

end CycleQ2CotangentLocalizationTower
end

#print axioms CycleQ2AffineDeRhamFunctorial.exteriorPullback_comp
#print axioms CycleQ2CotangentLocalizationTower.map_tower

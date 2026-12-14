import Proposal.GenericSemilinearExterior
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin

/-! Interior multiplication on exterior powers and its naturality. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2LiteralThreefoldResidueContraction
open CycleQ2GeometricExteriorSheaf

section Exterior

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

/-- Interior multiplication, with sign positive in the first slot. -/
def interior (n : ℕ) (v : M →ₗ[R] R) : (⋀[R]^(n+1) M) →ₗ[R] (⋀[R]^n M) :=
  exteriorPower.alternatingMapLinearEquiv <|
    AlternatingMap.alternatizeUncurryFin (v.smulRight (exteriorPower.ιMulti R n))

theorem interior_wedge (n : ℕ) (v : M →ₗ[R] R) (m : Fin (n+1) → M) :
    interior n v (exteriorPower.ιMulti R (n+1) m) =
      ∑ j : Fin (n+1), (-1 : ℤ) ^ (j : ℕ) •
        (v (m j) • exteriorPower.ιMulti R n (j.removeNth m)) := by
  simp [interior, AlternatingMap.alternatizeUncurryFin_apply]

theorem interior_add (n : ℕ) (v w : M →ₗ[R] R) :
    interior n (v+w) = interior n v + interior n w := by
  have h : (v + w).smulRight (exteriorPower.ιMulti R n (M := M)) =
      v.smulRight (exteriorPower.ιMulti R n (M := M)) + w.smulRight (exteriorPower.ιMulti R n (M := M)) := by
    apply LinearMap.ext
    intro x
    simp [add_smul]
  unfold interior
  rw [h, AlternatingMap.alternatizeUncurryFin_add, map_add]

variable {S N : Type} [CommRing S] [AddCommGroup N] [Module S N]

theorem interior_natural (φ : R →+* S) (f : M →ₛₗ[φ] N) (v : M →ₗ[R] R)
    (u : N →ₗ[S] S) (hvu : ∀ x, u (f x) = φ (v x)) (n : ℕ) (ω : ⋀[R]^(n+1) M) :
    interior n u (exteriorMap φ f (n+1) ω) = exteriorMap φ f n (interior n v ω) := by
  have hω : ω ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R (n+1))) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hω using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨m, rfl⟩ := hx
      rw [exteriorMap_wedge, interior_wedge, interior_wedge, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hvu, map_zsmul, map_smulₛₗ, exteriorMap_wedge]
      rfl
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul r x _ hx => simp only [map_smulₛₗ, RingHom.id_apply, hx]

end Exterior

end CycleQ2LiteralThreefoldResidueContraction

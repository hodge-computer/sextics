import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-! Exact extraction of the original semilinear exterior maps and their functoriality. -/

set_option autoImplicit false
noncomputable section
namespace CycleQ2GeometricExteriorSheaf

section SemilinearExterior
variable {R S : Type} [CommRing R] [CommRing S]
  {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N]
  (φ : R →+* S) (f : M →ₛₗ[φ] N) (n : ℕ)

/-- Exterior powers of an actual semilinear restriction map. -/
def exteriorMap : (⋀[R]^n M) →ₛₗ[φ] (⋀[S]^n N) := by
  letI : Algebra R S := φ.toAlgebra
  letI : Module R N := Module.compHom N φ
  letI : Module R (⋀[S]^n N) := Module.compHom (⋀[S]^n N) φ
  letI : IsScalarTower R S N := ⟨fun r s m => mul_smul (φ r) s m⟩
  letI : IsScalarTower R S (⋀[S]^n N) := ⟨fun r s m => mul_smul (φ r) s m⟩
  let l : M →ₗ[R] N :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := f.map_smulₛₗ }
  let w : N [⋀^Fin n]→ₗ[R] (⋀[S]^n N) :=
    { toMultilinearMap :=
        { toFun := exteriorPower.ιMulti S n (M := N)
          map_update_add' v i x y :=
            (exteriorPower.ιMulti S n (M := N)).map_update_add v i x y
          map_update_smul' v i r x := by
            change exteriorPower.ιMulti S n (Function.update v i (φ r • x)) =
              φ r • exteriorPower.ιMulti S n (Function.update v i x)
            exact (exteriorPower.ιMulti S n (M := N)).map_update_smul v i (φ r) x }
      map_eq_zero_of_eq' := (exteriorPower.ιMulti S n (M := N)).map_eq_zero_of_eq' }
  let e := exteriorPower.alternatingMapLinearEquiv (w.compLinearMap l)
  exact
    { toFun := e
      map_add' := e.map_add
      map_smul' := e.map_smul }

@[simp] theorem exteriorMap_wedge (m : Fin n → M) :
    exteriorMap φ f n (exteriorPower.ιMulti R n m) =
      exteriorPower.ιMulti S n (fun i => f (m i)) := by
  simp only [exteriorMap,LinearMap.coe_mk,AddHom.coe_mk,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    AlternatingMap.compLinearMap_apply]
  rfl

end SemilinearExterior

section Functoriality
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  [Module R M] [Module S N] [Module T P]

theorem exteriorMap_identity (φ : R →+* R) (f : M →ₛₗ[φ] M)
    (hφ : ∀ r, φ r = r) (hf : ∀ m, f m = m) (n : ℕ) (ω : ⋀[R]^n M) :
    exteriorMap φ f n ω = ω := by
  have hω : ω ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R n)) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hω using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨a,rfl⟩ := hx
      rw [exteriorMap_wedge]
      exact congrArg (exteriorPower.ιMulti R n) (funext fun i => hf (a i))
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add,hx,hy]
  | smul r x _ hx => rw [map_smulₛₗ,hx,hφ]

theorem exteriorMap_composition (φ : R →+* S) (ψ : S →+* T) (χ : R →+* T)
    (f : M →ₛₗ[φ] N) (g : N →ₛₗ[ψ] P) (k : M →ₛₗ[χ] P)
    (hχ : ∀ r, χ r = ψ (φ r)) (hk : ∀ m, k m = g (f m))
    (n : ℕ) (ω : ⋀[R]^n M) :
    exteriorMap χ k n ω = exteriorMap ψ g n (exteriorMap φ f n ω) := by
  have hω : ω ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R n)) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hω using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨a,rfl⟩ := hx
      rw [exteriorMap_wedge,exteriorMap_wedge,exteriorMap_wedge]
      exact congrArg (exteriorPower.ιMulti T n) (funext fun i => hk (a i))
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add,hx,hy]
  | smul r x _ hx => rw [map_smulₛₗ,map_smulₛₗ,map_smulₛₗ,hx,hχ]

end Functoriality

end CycleQ2GeometricExteriorSheaf
end

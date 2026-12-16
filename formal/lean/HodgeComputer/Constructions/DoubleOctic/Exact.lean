import HodgeComputer.Constructions.DoubleOctic.Trace
import HodgeComputer.Constructions.DoubleOctic.Depth
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The trace on an exact sequence

An endomorphism with a scalar square on a free module has an ordered
trace of five derivatives. Modulo the derivatives of the scalar, this
trace adds on exact sequences of free modules. Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Exact

open LinearMap Module Function DoubleOctic.Trace
noncomputable section

variable {R S M F : Type*} [CommRing R] [CommRing S] [AddCommGroup M] [Module R M]
  [AddCommGroup F] [Module R F] {ι κ ν : Type*}
  [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq ι] [DecidableEq κ] [DecidableEq ν]

/-- The ordered trace can be evaluated in any basis of the same free module. -/
theorem basis_independent (D : Fin 5 → Derivation ℤ R R) (φ : R →+* S)
    (u : End R M) (b : Basis ι R M) (c : Basis κ R M)
    {f : R} (hsq : ∀ x, u (u x) = f • x) (hf : ∀ j, φ (D j f) = 0) :
    φ (value D (toMatrix b b u)) = φ (value D (toMatrix c c u)) := by
  have eq : u ∘ₗ u = f • (LinearMap.id : End R M) := LinearMap.ext hsq
  refine value_change_basis D φ _ _ (toMatrix c b LinearMap.id)
    (toMatrix b c LinearMap.id) ?_ ?_ ?_ (f := f) ?_ hf
  · rw [← toMatrix_comp, LinearMap.id_comp, toMatrix_id]
  · rw [← toMatrix_comp, LinearMap.id_comp, toMatrix_id]
  · rw [← toMatrix_comp, ← toMatrix_comp, LinearMap.id_comp, LinearMap.comp_id]
  · rw [← toMatrix_comp, eq, map_smul, toMatrix_id]

section Split
variable (p : F →ₗ[R] M) (r : M →ₗ[R] F) (hr : ∀ x, p (r x) = x)

def retract (hr : ∀ x, p (r x) = x) : F →ₗ[R] p.ker :=
  (LinearMap.id - r ∘ₗ p).codRestrict p.ker fun x => by
    simp [mem_ker, hr]

@[simp] theorem coe_retract (x : F) : (retract p r hr x : F) = x - r (p x) := rfl

@[simp] theorem retract_incl (x : p.ker) : retract p r hr x = x := by
  apply Subtype.ext
  simp

def split (hr : ∀ x, p (r x) = x) : (p.ker × M) ≃ₗ[R] F where
  toLinearMap := p.ker.subtype.coprod r
  invFun x := (retract p r hr x, p x)
  left_inv := by
    rintro ⟨x, y⟩
    apply Prod.ext
    · apply Subtype.ext
      simp [hr]
    · simp [hr]
  right_inv := by
    intro x
    simp

theorem free_kernel [IsLocalRing R] [Module.Finite R F] [Module.Free R F]
    [Module.Free R M] (hp : Surjective p) :
    Module.Finite R p.ker ∧ Module.Free R p.ker := by
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (range_eq_top.mpr hp)
  have hs' : ∀ x, p (s x) = x := fun x => congrArg (fun g : End R M => g x) hs
  let t := retract p s hs'
  have he : t ∘ₗ p.ker.subtype = LinearMap.id := LinearMap.ext (retract_incl p s hs')
  have hsurj : Surjective t :=
    fun x => ⟨x, congrArg (fun g : End R p.ker => g x) he⟩
  have : Module.Finite R p.ker := Module.Finite.of_surjective t hsurj
  have := Module.Projective.of_split p.ker.subtype t he
  exact ⟨inferInstance, Module.free_of_flat_of_isLocalRing⟩

end Split

def onKernel (p : F →ₗ[R] M) (u : End R F) (v : End R M)
    (h : ∀ x, p (u x) = v (p x)) : End R p.ker :=
  u.restrict (fun x hx => by rw [mem_ker, h, mem_ker.mp hx, map_zero])

private theorem triangular (p : F →ₗ[R] M) (r : M →ₗ[R] F) (hr : ∀ x, p (r x) = x)
    (u : End R F) (v : End R M) (h : ∀ x, p (u x) = v (p x))
    (a : Basis ι R p.ker) (b : Basis κ R M) :
    let c := (a.prod b).map (split p r hr)
    ∃ W, toMatrix c c u = Matrix.fromBlocks (toMatrix a a (onKernel p u v h)) W 0
      (toMatrix b b v) := by
  dsimp only
  refine ⟨toMatrix b a (retract p r hr ∘ₗ u ∘ₗ r), ?_⟩
  ext (i | i) (j | j)
  · have e : retract p r hr (u (a j)) = onKernel p u v h (a j) := by
      apply Subtype.ext
      simp [onKernel, h]
    simp [toMatrix_apply, Basis.map_repr, Basis.prod_apply, split, e]
  · simp [toMatrix_apply, Basis.map_repr, Basis.prod_apply, split]
  · simp [toMatrix_apply, Basis.map_repr, Basis.prod_apply, split, h]
  · simp [toMatrix_apply, Basis.map_repr, Basis.prod_apply, split, h, hr]

/-- Additivity for an equivariant surjection and its kernel. -/
theorem value_exact (D : Fin 5 → Derivation ℤ R R) (φ : R →+* S)
    (p : F →ₗ[R] M) (hp : Surjective p) (u : End R F) (v : End R M)
    (h : ∀ x, p (u x) = v (p x))
    (a : Basis ι R p.ker) (b : Basis κ R M) (c : Basis ν R F)
    {f : R} (hsq : ∀ x, u (u x) = f • x) (hf : ∀ j, φ (D j f) = 0) :
    φ (value D (toMatrix c c u)) =
      φ (value D (toMatrix a a (onKernel p u v h))) + φ (value D (toMatrix b b v)) := by
  have := Module.Free.of_basis b
  obtain ⟨r, hr⟩ := p.exists_rightInverse_of_surjective (range_eq_top.mpr hp)
  have h' : ∀ x, p (r x) = x := fun x => congrArg (fun g : End R M => g x) hr
  obtain ⟨W, hw⟩ := triangular p r h' u v h a b
  rw [basis_independent D φ u c ((a.prod b).map (split p r h')) hsq hf, hw,
    value_upper, map_add]

end
end DoubleOctic.Exact

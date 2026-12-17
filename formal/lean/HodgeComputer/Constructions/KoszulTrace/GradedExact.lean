import HodgeComputer.Constructions.KoszulTrace.Supertrace
import HodgeComputer.Constructions.DoubleOctic.Exact

/-!
# Six-factor supertrace on exact sequences of graded pairs

A graded matrix factorization `(p, q)` on a pair of free modules `(M₊, M₋)`
has a basis-independent six-factor supertrace modulo the derivatives of the
factored scalar `f`, and this supertrace adds across equivariant short exact
sequences of free graded pairs.
-/

set_option autoImplicit false

namespace KoszulTrace.GradedExact

open LinearMap Module Function DoubleOctic.Exact KoszulTrace.Supertrace

noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S]
  {M₁ M₂ F₁ F₂ : Type*}
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  [AddCommGroup F₁] [Module R F₁] [AddCommGroup F₂] [Module R F₂]
  {ι₁ ι₂ κ₁ κ₂ ν₁ ν₂ : Type*}
  [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂] [Fintype ν₁] [Fintype ν₂]
  [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq κ₁] [DecidableEq κ₂]
  [DecidableEq ν₁] [DecidableEq ν₂]

/-- Independence of the six-factor supertrace from the bases of `M₁` and `M₂`. -/
theorem basis_independent (D : Fin 6 → Derivation ℤ R R) (φ : R →+* S)
    (uP : M₂ →ₗ[R] M₁) (uQ : M₁ →ₗ[R] M₂)
    (b₁ : Basis ι₁ R M₁) (b₂ : Basis ι₂ R M₂)
    (c₁ : Basis κ₁ R M₁) (c₂ : Basis κ₂ R M₂)
    {f : R} (hPQ : ∀ x, uP (uQ x) = f • x) (hQP : ∀ x, uQ (uP x) = f • x)
    (hf : ∀ j, φ (D j f) = 0) :
    φ (sval D (toMatrix b₂ b₁ uP) (toMatrix b₁ b₂ uQ)) =
      φ (sval D (toMatrix c₂ c₁ uP) (toMatrix c₁ c₂ uQ)) := by
  have ePQ : uP ∘ₗ uQ = f • (LinearMap.id : End R M₁) := LinearMap.ext hPQ
  have eQP : uQ ∘ₗ uP = f • (LinearMap.id : End R M₂) := LinearMap.ext hQP
  refine sval_change_basis D φ _ _ _ _
    (toMatrix c₁ b₁ LinearMap.id) (toMatrix b₁ c₁ LinearMap.id) ?_ ?_
    (toMatrix c₂ b₂ LinearMap.id) (toMatrix b₂ c₂ LinearMap.id) ?_ ?_
    ?_ ?_ (f := f) ?_ ?_ hf
  · rw [← toMatrix_comp, LinearMap.id_comp, toMatrix_id]
  · rw [← toMatrix_comp, LinearMap.id_comp, toMatrix_id]
  · rw [← toMatrix_comp, LinearMap.id_comp, toMatrix_id]
  · rw [← toMatrix_comp, LinearMap.id_comp, toMatrix_id]
  · rw [← toMatrix_comp, ← toMatrix_comp, LinearMap.id_comp, LinearMap.comp_id]
  · rw [← toMatrix_comp, ← toMatrix_comp, LinearMap.id_comp, LinearMap.comp_id]
  · rw [← toMatrix_comp, ePQ, map_smul, toMatrix_id]
  · rw [← toMatrix_comp, eQP, map_smul, toMatrix_id]

/-- Induced map on kernels for an equivariant pair of linear maps. -/
def onKernelRect (π₁ : F₁ →ₗ[R] M₁) (π₂ : F₂ →ₗ[R] M₂)
    (u : F₂ →ₗ[R] F₁) (v : M₂ →ₗ[R] M₁)
    (h : ∀ x, π₁ (u x) = v (π₂ x)) : π₂.ker →ₗ[R] π₁.ker :=
  (u.comp π₂.ker.subtype).codRestrict π₁.ker fun x => by
    rw [mem_ker, LinearMap.comp_apply, Submodule.coe_subtype, h, mem_ker.mp x.property, map_zero]

@[simp] theorem coe_onKernelRect (π₁ : F₁ →ₗ[R] M₁) (π₂ : F₂ →ₗ[R] M₂)
    (u : F₂ →ₗ[R] F₁) (v : M₂ →ₗ[R] M₁)
    (h : ∀ x, π₁ (u x) = v (π₂ x)) (x : π₂.ker) :
    (onKernelRect π₁ π₂ u v h x : F₁) = u x := rfl

omit [DecidableEq ι₁] [DecidableEq κ₁] in
private theorem triangularRect
    (π₁ : F₁ →ₗ[R] M₁) (r₁ : M₁ →ₗ[R] F₁) (hr₁ : ∀ x, π₁ (r₁ x) = x)
    (π₂ : F₂ →ₗ[R] M₂) (r₂ : M₂ →ₗ[R] F₂) (hr₂ : ∀ x, π₂ (r₂ x) = x)
    (u : F₂ →ₗ[R] F₁) (v : M₂ →ₗ[R] M₁) (h : ∀ x, π₁ (u x) = v (π₂ x))
    (a₁ : Basis ι₁ R π₁.ker) (b₁ : Basis κ₁ R M₁)
    (a₂ : Basis ι₂ R π₂.ker) (b₂ : Basis κ₂ R M₂) :
    let c₁ := (a₁.prod b₁).map (split π₁ r₁ hr₁)
    let c₂ := (a₂.prod b₂).map (split π₂ r₂ hr₂)
    ∃ W, toMatrix c₂ c₁ u =
      Matrix.fromBlocks (toMatrix a₂ a₁ (onKernelRect π₁ π₂ u v h)) W 0
        (toMatrix b₂ b₁ v) := by
  dsimp only
  refine ⟨toMatrix b₂ a₁ (retract π₁ r₁ hr₁ ∘ₗ u ∘ₗ r₂), ?_⟩
  ext (i | i) (j | j)
  · have e : retract π₁ r₁ hr₁ (u (a₂ j)) = onKernelRect π₁ π₂ u v h (a₂ j) := by
      apply Subtype.ext
      simp [onKernelRect, h]
    simp [toMatrix_apply, Basis.map_repr, Basis.prod_apply, split, e]
  · simp [toMatrix_apply, Basis.map_repr, Basis.prod_apply, split]
  · simp [toMatrix_apply, Basis.map_repr, Basis.prod_apply, split, h]
  · simp [toMatrix_apply, Basis.map_repr, Basis.prod_apply, split, h, hr₂]

/-- Additivity of the six-factor supertrace across an equivariant surjection of graded pairs. -/
theorem sval_exact (D : Fin 6 → Derivation ℤ R R) (φ : R →+* S)
    (π₁ : F₁ →ₗ[R] M₁) (hπ₁ : Surjective π₁)
    (π₂ : F₂ →ₗ[R] M₂) (hπ₂ : Surjective π₂)
    (uP : F₂ →ₗ[R] F₁) (uQ : F₁ →ₗ[R] F₂)
    (vP : M₂ →ₗ[R] M₁) (vQ : M₁ →ₗ[R] M₂)
    (hP : ∀ x, π₁ (uP x) = vP (π₂ x)) (hQ : ∀ x, π₂ (uQ x) = vQ (π₁ x))
    (a₁ : Basis ι₁ R π₁.ker) (a₂ : Basis ι₂ R π₂.ker)
    (b₁ : Basis κ₁ R M₁) (b₂ : Basis κ₂ R M₂)
    (c₁ : Basis ν₁ R F₁) (c₂ : Basis ν₂ R F₂)
    {f : R} (hPQ : ∀ x, uP (uQ x) = f • x) (hQP : ∀ x, uQ (uP x) = f • x)
    (hf : ∀ j, φ (D j f) = 0) :
    φ (sval D (toMatrix c₂ c₁ uP) (toMatrix c₁ c₂ uQ)) =
      φ (sval D (toMatrix a₂ a₁ (onKernelRect π₁ π₂ uP vP hP))
                (toMatrix a₁ a₂ (onKernelRect π₂ π₁ uQ vQ hQ))) +
      φ (sval D (toMatrix b₂ b₁ vP) (toMatrix b₁ b₂ vQ)) := by
  have := Module.Free.of_basis b₁
  have := Module.Free.of_basis b₂
  obtain ⟨r₁, hr₁⟩ := π₁.exists_rightInverse_of_surjective (range_eq_top.mpr hπ₁)
  obtain ⟨r₂, hr₂⟩ := π₂.exists_rightInverse_of_surjective (range_eq_top.mpr hπ₂)
  have h₁ : ∀ x, π₁ (r₁ x) = x := fun x => congrArg (fun g : End R M₁ => g x) hr₁
  have h₂ : ∀ x, π₂ (r₂ x) = x := fun x => congrArg (fun g : End R M₂ => g x) hr₂
  obtain ⟨WP, hWP⟩ := triangularRect π₁ r₁ h₁ π₂ r₂ h₂ uP vP hP a₁ b₁ a₂ b₂
  obtain ⟨WQ, hWQ⟩ := triangularRect π₂ r₂ h₂ π₁ r₁ h₁ uQ vQ hQ a₂ b₂ a₁ b₁
  rw [basis_independent D φ uP uQ c₁ c₂ ((a₁.prod b₁).map (split π₁ r₁ h₁))
      ((a₂.prod b₂).map (split π₂ r₂ h₂)) hPQ hQP hf, hWP, hWQ, sval_upper, map_add]

end

end KoszulTrace.GradedExact

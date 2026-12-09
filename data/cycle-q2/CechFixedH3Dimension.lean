import Proposal.FixedBicomplexDimension
import Proposal.GeometricRelativeHodgePullback
import HodgeComputer.Constructions.CechDeRham.Complex

/-!
# The fixed-space bound on the original public de Rham carrier

The bicomplex action below is the original relative-form pullback, with
the identity refinement on an invariant affine cover. Its total map is
the original pullbackChainMap. The public fixed kernel is transported by
the already published H_dR_equiv, with its actual equivariance formula.

Prepared with OpenAI ChatGPT assistance. Development elaboration and
independent kernel replay are recorded separately from full verification.
-/

set_option autoImplicit false

noncomputable section
namespace CycleQ2CechFixedH3Dimension

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Module
open HodgeComputer.CechDeRham CycleQ2FixedBicomplexDimension

universe u
variable {K : Type u} [Field K] [CharZero K] {X : Scheme.{u}} [X.IsSeparated]
  {s : X ⟶ Spec (CommRingCat.of K)} {τ : X ⟶ X}
  (hτs : τ ≫ s = s) (U : FinAffineCover X)
  (hU : ∀ i, U.open_ i ≤ τ ⁻¹ᵁ U.open_ i)

/-- The exact existing action on every ordinary relative Čech term. -/
def action : Morphism (cechDeRhamBicomplex s U) (cechDeRhamBicomplex s U) where
  f := CycleQ2RelativeHodgePullback.pull hτs U.open_ U.open_ id hU
  horizontal p q c := by
    funext α
    exact (deRhamMap_diff
      (secPullback hτs (CycleQ2RelativeHodgePullback.inter_le U.open_ U.open_ id hU α))
      p (c (id ∘ α))).symm
  vertical := CycleQ2RelativeHodgePullback.differential hτs U.open_ U.open_ id hU

omit [CharZero K] [X.IsSeparated] in
theorem totalMap_eq :
    (action hτs U hU).totalMap = pullbackChainMap hτs U U id hU := by
  apply KChainMap.ext
  intro n
  cases n with
  | ofNat n =>
    apply LinearMap.ext
    intro x
    funext p q h α
    rfl
  | negSucc n => rfl

variable (hτ : (τ ≫ τ) ≫ τ = 𝟙 X)

include hτ in
private theorem section_cube (W : X.Opens) (hW : W ≤ τ ⁻¹ᵁ W) :
    (secPullback hτs hW).comp ((secPullback hτs hW).comp (secPullback hτs hW)) =
      AlgHom.id K (Sec s W) := by
  have hτ' : τ ≫ τ ≫ τ = 𝟙 X := by rw [← Category.assoc, hτ]
  have hid (e : W ≤ (τ ≫ τ ≫ τ) ⁻¹ᵁ W) :
      (τ ≫ τ ≫ τ).appLE W W e = 𝟙 Γ(X,W) := by
    rw [CycleQ2RelativeHodgePullback.appLE_of_eq hτ' e (by simp)]
    simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
    change 𝟙 _ ≫ X.presheaf.map (𝟙 (op W)) = _
    rw [X.presheaf.map_id, Category.id_comp]
  ext x
  change (τ.appLE W W hW ≫ τ.appLE W W hW ≫ τ.appLE W W hW).hom x = x
  rw [← Category.assoc, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE, hid]
  rfl

include hτ in
theorem action_cube (p q : ℕ) (x : (cechDeRhamBicomplex s U).obj p q) :
    (action hτs U hU).f p q ((action hτs U hU).f p q
      ((action hτs U hU).f p q x)) = x := by
  let x' : cechObj s U.open_ p q := x
  change (action hτs U hU).f p q ((action hτs U hU).f p q
    ((action hτs U hU).f p q x')) = x'
  funext α
  let e : Sec s (U.inter α) →ₐ[K] Sec s (U.inter α) :=
    secPullback hτs (CycleQ2RelativeHodgePullback.inter_le U.open_ U.open_ id hU α)
  change deRhamMap e p (deRhamMap e p (deRhamMap e p (x' α))) = x' α
  rw [← LinearMap.comp_apply, ← deRhamMap_comp,
    ← LinearMap.comp_apply, ← deRhamMap_comp]
  have hc : (e.comp e).comp e = AlgHom.id K (Sec s (U.inter α)) := by
    exact (section_cube hτs hτ (U.inter α) _)
  rw [hc, deRhamMap_id]
  rfl

abbrev FixedColumn (p : ℕ) (q : ℤ) := FixedColumnH (action hτs U hU) p q

variable (hX : Nonempty (FinAffineCover X))

/-- The literal fixed kernel is transported through the original cover
equivalence, using the published pullback comparison. -/
def publicFixedEquiv (n : ℤ) :
    FixedTotalH (action hτs U hU) n ≃ₗ[K]
      LinearMap.ker (H_dR_pullback hτs hX hX n - LinearMap.id) := by
  refine CycleQ2KComplexPointwiseEquiv.fixedKernelEquiv
    (H_dR_equiv s hX U n) ((action hτs U hU).totalMap.mapH n)
    (H_dR_pullback hτs hX hX n) ?_
  intro x
  rw [H_dR_pullback_eq_pullbackChainMap hτs hX hX U U id hU n]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rw [totalMap_eq]
  rfl

variable
  [Module.Finite K (FixedColumn hτs U hU 0 3)]
  [Module.Finite K (FixedColumn hτs U hU 1 2)]
  [Module.Finite K (FixedColumn hτs U hU 2 1)]
  [Module.Finite K (FixedColumn hτs U hU 3 0)]

include hτ in
/-- The actual four coherent fixed columns bound the original public fixed
H³, for any chosen finite-cover witness used to define that carrier. -/
theorem fixed_H_dR_three_bound :
    Module.Finite K (LinearMap.ker (H_dR_pullback hτs hX hX 3 - LinearMap.id)) ∧
      finrank K (LinearMap.ker (H_dR_pullback hτs hX hX 3 - LinearMap.id)) ≤
        finrank K (FixedColumn hτs U hU 0 3) + finrank K (FixedColumn hτs U hU 1 2) +
        finrank K (FixedColumn hτs U hU 2 1) + finrank K (FixedColumn hτs U hU 3 0) := by
  obtain ⟨hfinite, hbound⟩ := fixed_total_three_bound (action hτs U hU) (action_cube hτs U hU hτ)
  let : Module.Finite K (FixedTotalH (action hτs U hU) 3) := hfinite
  let e := publicFixedEquiv hτs U hU hX 3
  exact ⟨Module.Finite.of_surjective e.toLinearMap e.surjective, e.finrank_eq.symm.trans_le hbound⟩

include hτ in
theorem fixed_H_dR_three_le_sixty_six
    (h₀ : finrank K (FixedColumn hτs U hU 0 3) = 0)
    (h₁ : finrank K (FixedColumn hτs U hU 1 2) ≤ 33)
    (h₂ : finrank K (FixedColumn hτs U hU 2 1) ≤ 33)
    (h₃ : finrank K (FixedColumn hτs U hU 3 0) = 0) :
    Module.Finite K (LinearMap.ker (H_dR_pullback hτs hX hX 3 - LinearMap.id)) ∧
      finrank K (LinearMap.ker (H_dR_pullback hτs hX hX 3 - LinearMap.id)) ≤ 66 := by
  obtain ⟨hfinite, hbound⟩ := fixed_H_dR_three_bound hτs U hU hτ hX
  exact ⟨hfinite, by omega⟩

end CycleQ2CechFixedH3Dimension
end

#print axioms CycleQ2CechFixedH3Dimension.totalMap_eq
#print axioms CycleQ2CechFixedH3Dimension.action_cube
#print axioms CycleQ2CechFixedH3Dimension.fixed_H_dR_three_le_sixty_six

import Proposal.GeometricDoublePoleCech

/-! # Fixed double-pole classes under a cover-preserving scheme map -/

noncomputable section
namespace CycleQ2InvariantResidueSections

open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham
open CycleQ2DoublePoleCech

universe u
variable {K : Type u} [CommRing K] {T : Scheme.{u}} [T.IsSeparated]
  (s : T ⟶ Spec (CommRingCat.of K)) (V : FinAffineCover T)
  (f : T ⟶ T) (hf : f ≫ s = s) (hs : ∀ i, V.open_ i ≤ f ⁻¹ᵁ V.open_ i)

include hs in
omit [T.IsSeparated] in
theorem inter_maps {q : ℕ} (α : Fin (q+1) → Fin V.m) :
    V.inter α ≤ f ⁻¹ᵁ V.inter α := by
  intro x hx
  rw [Scheme.Hom.mem_preimage]
  simp only [FinAffineCover.inter, mem_opensInter] at hx ⊢
  exact fun k => hs (α k) (hx k)

/-- Only the Čech simplices of dimensions zero and one occur in this class. -/
theorem fixed_of_vertices_edges (hT : Nonempty (FinAffineCover T))
    (r : cechObj s V.open_ 3 0) (q : cechObj s V.open_ 2 1)
    (hdr : cechDeRhamDH s V 3 0 r = 0)
    (hrq : cechDeRhamDH s V 2 1 q = cechDiff s V.open_ 3 0 r)
    (hface : cechDiff s V.open_ 2 1 q = 0)
    (hv : ∀ α : Fin 1 → Fin V.m,
      deRhamMap (secPullback hf (inter_maps V f hs α)) 3 (r α) = r α)
    (he : ∀ α : Fin 2 → Fin V.m,
      deRhamMap (secPullback hf (inter_maps V f hs α)) 2 (q α) = q α) :
    H_dR_pullback hf hT hT 3 (globalClass s V hT r q hdr hrq hface) =
      globalClass s V hT r q hdr hrq hface := by
  have hc : (pullbackChainMap hf V V id hs).f 3 (cochain s V r q) =
      cochain s V r q := by
    funext p k h α
    have hh : p + k = 3 := h.down
    have cases : (p = 0 ∧ k = 3) ∨ (p = 1 ∧ k = 2) ∨
        (p = 2 ∧ k = 1) ∨ (p = 3 ∧ k = 0) := by omega
    rcases cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · change deRhamMap _ 0 (0 + 0) = 0 + 0
      simp
    · change deRhamMap _ 1 (0 + 0) = 0 + 0
      simp
    · change deRhamMap _ 2 (0 + q α) = 0 + q α
      simpa only [zero_add] using he α
    · change deRhamMap _ 3 (r α + 0) = r α + 0
      simpa only [add_zero] using hv α
  rw [H_dR_pullback_eq_pullbackChainMap hf hT hT V V id hs]
  simp only [globalClass, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  congr 1
  have eqClass {a b : (cechDeRhamComplex s V).obj 3}
      (ha : (cechDeRhamComplex s V).d 3 a = 0) (hb : (cechDeRhamComplex s V).d 3 b = 0)
      (h : a = b) : (cechDeRhamComplex s V).mkH 3 a ha = (cechDeRhamComplex s V).mkH 3 b hb := by
    subst b
    rfl
  exact eqClass _ _ hc

omit [T.IsSeparated] in
/-- A local equation transformed by a unit preserves its nonvanishing open. -/
theorem principal_stable (U : T.Opens) (hU : U ≤ f ⁻¹ᵁ U)
    (x : Γ(T, U)) (u : Γ(T, U)ˣ) (hx : f.appLE U U hU x = (u : Γ(T, U)) * x) :
    T.basicOpen x ≤ f ⁻¹ᵁ T.basicOpen x := by
  have h := Scheme.basicOpen_appLE f U U hU x
  rw [hx, Scheme.basicOpen_mul, T.basicOpen_of_isUnit u.isUnit,
    inf_eq_right.mpr (T.basicOpen_le x)] at h
  exact h.le.trans inf_le_right

/-- Fixedness transports along a morphism intertwining the two actions. -/
theorem fixed_pullback {X : Scheme.{u}} [X.IsSeparated]
    (sx : X ⟶ Spec (CommRingCat.of K)) (p : X ⟶ T) (hp : p ≫ s = sx)
    (a : X ⟶ X) (ha : a ≫ sx = sx) (hcomm : a ≫ p = p ≫ f)
    (hX : Nonempty (FinAffineCover X)) (hT : Nonempty (FinAffineCover T)) (n : ℤ)
    (x : H_dR s hT n) (hx : H_dR_pullback hf hT hT n x = x) :
    H_dR_pullback ha hX hX n (H_dR_pullback hp hX hT n x) =
      H_dR_pullback hp hX hT n x := by
  have h : (H_dR_pullback ha hX hX n).comp (H_dR_pullback hp hX hT n) =
      (H_dR_pullback hp hX hT n).comp (H_dR_pullback hf hT hT n) := by
    rw [← H_dR_pullback_comp ha hp hX hX hT n, ← H_dR_pullback_comp hp hf hX hT hT n]
    simp only [hcomm]
  simpa only [LinearMap.comp_apply, hx] using LinearMap.congr_fun h x

end CycleQ2InvariantResidueSections
end

#print axioms CycleQ2InvariantResidueSections.fixed_of_vertices_edges
#print axioms CycleQ2InvariantResidueSections.principal_stable
#print axioms CycleQ2InvariantResidueSections.fixed_pullback

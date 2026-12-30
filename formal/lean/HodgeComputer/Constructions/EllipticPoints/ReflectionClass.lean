import HodgeComputer.Constructions.EllipticPoints.ReflectionSections

/-!
# Invariance of the global algebraic de Rham class

An endomorphism fixing every open of an affine cover and both parts of
the residue cocycle fixes the corresponding class. The reflection has
these properties on the gradient cover.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham

namespace EllipticPoints.Cech.ResidueSections
variable {K : Type} [CommRing K] {T : Scheme} {s : T ⟶ Spec (CommRingCat.of K)}
  {V : FinAffineCover T} (r : ResidueSections s V) {f : T ⟶ T} (hf : f ≫ s = s)
  (hV : ∀ i, V.open_ i ≤ f ⁻¹ᵁ V.open_ i)
  (hv : ∀ (i) (U : T.Opens) (hi : U ≤ V.open_ i) (h : U ≤ f ⁻¹ᵁ U),
    deRhamMap (secPullback hf h) 4 (r.vertex i U hi) = r.vertex i U hi)
  (he : ∀ (i j) (U : T.Opens) (hi : U ≤ V.open_ i) (hj : U ≤ V.open_ j) (h : U ≤ f ⁻¹ᵁ U),
    deRhamMap (secPullback hf h) 3 (r.edge i j U hi hj) = r.edge i j U hi hj)

include hV in
theorem stable_inter {n : ℕ} (α : Fin (n + 1) → Fin V.m) : V.inter α ≤ f ⁻¹ᵁ V.inter α := by
  intro x hx
  rw [Scheme.Hom.mem_preimage]
  simp only [FinAffineCover.inter, mem_opensInter] at hx ⊢
  exact fun k => hV (α k) (hx k)

include hv he in
theorem fixed_cochain :
    (pullbackChainMap hf V V id hV).f 4 (cochain s V r.vertices r.edges) =
      cochain s V r.vertices r.edges := by
  funext p k h α
  have hh : p + k = 4 := h.down
  have cases : (p = 0 ∧ k = 4) ∨ (p = 1 ∧ k = 3) ∨ (p = 2 ∧ k = 2) ∨
      (p = 3 ∧ k = 1) ∨ (p = 4 ∧ k = 0) := by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · change deRhamMap _ 0 (0 + 0) = 0 + 0
    simp
  · change deRhamMap _ 1 (0 + 0) = 0 + 0
    simp
  · change deRhamMap _ 2 (0 + 0) = 0 + 0
    simp
  · change deRhamMap _ 3 (0 + r.edges α) = 0 + r.edges α
    rw [zero_add]
    exact he (α 0) (α 1) _ _ _ (stable_inter hV α)
  · change deRhamMap _ 4 (r.vertices α + 0) = r.vertices α + 0
    rw [add_zero]
    exact hv (α 0) _ _ (stable_inter hV α)

include hV hv he in
theorem fixed_class [T.IsSeparated] (hT : Nonempty (FinAffineCover T)) :
    H_dR_pullback hf hT hT 4 (r.cohomologyClass hT) = r.cohomologyClass hT := by
  rw [H_dR_pullback_eq_pullbackChainMap hf hT hT V V id hV]
  simp only [cohomologyClass,globalClass,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  congr 1
  have eqClass {x y : (cechDeRhamComplex s V).obj 4}
      (hx : (cechDeRhamComplex s V).d 4 x = 0) (hy : (cechDeRhamComplex s V).d 4 y = 0)
      (h : x = y) : (cechDeRhamComplex s V).mkH 4 x hx = (cechDeRhamComplex s V).mkH 4 y hy := by
    subst y
    rfl
  exact eqClass _ _ (fixed_cochain r hf hV hv he)

end EllipticPoints.Cech.ResidueSections

namespace EllipticPoints.Projective.Reflection

theorem fixed_residue : H_dR_pullback overBase covered covered 4 residue = residue :=
  residueData.fixed_class overBase (fun i => (stable_atlas i).ge)
    (fun _ _ hu h => pull_vertex (frame_le hu) hu h)
    (fun _ _ _ hu hv h => pull_edge (frame_le hu) hu hv h) covered

end EllipticPoints.Projective.Reflection

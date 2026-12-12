import HodgeComputer.Constructions.CechDeRham.Complex

/-!
# Linear functionals on a corner of the Čech–de Rham complex

Fix a finite affine cover, a form degree `p + 1` and one ordered intersection of `q + 2`
charts. A linear map on the `(p + 1)`-forms of that intersection which kills exact forms and
the forms restricted from each of its `q + 2` faces vanishes on total coboundaries. It
therefore defines a linear map on the cohomology of the total complex in degree
`(p + 1) + (q + 1)`, and on `H_dR` by cover independence.

Residue and trace functionals on top cohomology are of this form: on a scheme of dimension
`d` covered by `d + 1` charts one takes `p + 1 = d`, `q + 1 = d` and a residue on the full
intersection. No vanishing of forms above the dimension is used, because only the two
components of a coboundary that land in the chosen corner enter.

A corner functional transports along a morphism `f : X ⟶ Y` and a refinement of covers
(`CornerFunctional.comap`): a form on the corner downstairs is pulled back and evaluated on the
corner upstairs. The induced map on `H_dR` is the original one composed with pullback
(`CornerFunctional.comap_onH_dR`), so a trace defined on one scheme can be evaluated on an
isomorphic one.

Prepared for `fqlx` with AI assistance (Claude).
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeComputer.CechDeRham

universe u w

variable {K : Type u} [CommRing K] {X : Scheme.{u}}

/-- A linear map on the `(p + 1)`-forms of one ordered intersection of `q + 2` charts that
kills exact forms and all forms restricted from the faces of the intersection. -/
structure CornerFunctional (sX : X ⟶ Spec (CommRingCat.of K)) (U : FinAffineCover X)
    (p q : ℕ) (N : Type w) [AddCommGroup N] [Module K N] where
  /-- The charts whose intersection carries the functional. -/
  index : Fin (q + 2) → Fin U.m
  /-- The functional on the forms of the intersection. -/
  toLinearMap : deRhamSec sX (U.inter index) (p + 1) →ₗ[K] N
  /-- Exact forms are killed. -/
  exact : ∀ η : deRhamSec sX (U.inter index) p,
    toLinearMap (deRhamDiff K (Sec sX (U.inter index)) p η) = 0
  /-- Forms restricted from a face of the intersection are killed. -/
  face : ∀ (k : Fin (q + 2)) (θ : deRhamSec sX (U.inter (index ∘ k.succAbove)) (p + 1)),
    toLinearMap (deRhamSecRes sX (opensInter_le_face U.open_ index k) (p + 1) θ) = 0

namespace CornerFunctional

variable {sX : X ⟶ Spec (CommRingCat.of K)} {U : FinAffineCover X} {p q : ℕ}
variable {N : Type w} [AddCommGroup N] [Module K N] (F : CornerFunctional sX U p q N)

/-- Evaluation of the functional on the corner component of a total cochain. -/
def onCochains (n : ℕ) (h : p + 1 + (q + 1) = n + 1) :
    (cechDeRhamBicomplex sX U).totObj (n + 1) →ₗ[K] N where
  toFun x := F.toLinearMap (x (p + 1) (q + 1) ⟨h⟩ F.index)
  map_add' _ _ := map_add F.toLinearMap _ _
  map_smul' r _ := map_smul F.toLinearMap r _

theorem onCochains_apply (n : ℕ) (h : p + 1 + (q + 1) = n + 1)
    (x : (cechDeRhamBicomplex sX U).totObj (n + 1)) :
    F.onCochains n h x = F.toLinearMap (x (p + 1) (q + 1) ⟨h⟩ F.index) :=
  rfl

/-- The functional vanishes on total coboundaries. -/
theorem onCochains_totD (n : ℕ) (h : p + 1 + (q + 1) = n + 1)
    (y : (cechDeRhamBicomplex sX U).totObj n) :
    F.onCochains n h ((cechDeRhamBicomplex sX U).totD n y) = 0 := by
  change F.toLinearMap
    (deRhamDiff K (Sec sX (U.inter F.index)) p
        (y p (q + 1) ⟨by omega⟩ F.index) +
      (-1 : ℤ) ^ (p + 1) • ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
        deRhamSecRes sX (opensInter_le_face U.open_ F.index k) (p + 1)
          (y (p + 1) q ⟨by omega⟩ (F.index ∘ k.succAbove))) = 0
  rw [map_add, F.exact, zero_add, map_zsmul, map_sum]
  simp only [map_zsmul, F.face, smul_zero, Finset.sum_const_zero]

/-- The induced linear map on the cohomology of the total complex of the cover. -/
def onH (n : ℕ) (h : p + 1 + (q + 1) = n + 1) :
    (cechDeRhamComplex sX U).H (Int.ofNat (n + 1)) →ₗ[K] N :=
  Submodule.liftQ _
    ((F.onCochains n h).comp ((cechDeRhamComplex sX U).cycles (Int.ofNat (n + 1))).subtype)
    (by
      rintro ⟨x, hx⟩ hb
      obtain ⟨y, rfl⟩ :=
        ((cechDeRhamComplex sX U).mem_boundaries_succ_iff (Int.ofNat n) x).mp hb
      exact F.onCochains_totD n h y)

theorem onH_mkH (n : ℕ) (h : p + 1 + (q + 1) = n + 1)
    (x : (cechDeRhamBicomplex sX U).totObj (n + 1))
    (hx : (cechDeRhamComplex sX U).d (Int.ofNat (n + 1)) x = 0) :
    F.onH n h ((cechDeRhamComplex sX U).mkH (Int.ofNat (n + 1)) x hx) =
      F.toLinearMap (x (p + 1) (q + 1) ⟨h⟩ F.index) :=
  rfl

/-- The induced linear map on the cover-independent de Rham cohomology. -/
def onH_dR [X.IsSeparated] (hX : Nonempty (FinAffineCover X)) (n : ℕ)
    (h : p + 1 + (q + 1) = n + 1) : H_dR sX hX (Int.ofNat (n + 1)) →ₗ[K] N :=
  (F.onH n h).comp (H_dR_equiv sX hX U (Int.ofNat (n + 1))).symm.toLinearMap

theorem onH_dR_equiv [X.IsSeparated] (hX : Nonempty (FinAffineCover X)) (n : ℕ)
    (h : p + 1 + (q + 1) = n + 1) (z : (cechDeRhamComplex sX U).H (Int.ofNat (n + 1))) :
    F.onH_dR hX n h (H_dR_equiv sX hX U (Int.ofNat (n + 1)) z) = F.onH n h z := by
  change F.onH n h ((H_dR_equiv sX hX U (Int.ofNat (n + 1))).symm
    (H_dR_equiv sX hX U (Int.ofNat (n + 1)) z)) = F.onH n h z
  rw [LinearEquiv.symm_apply_apply]

section Comap

variable {Y : Scheme.{u}} {sY : Y ⟶ Spec (CommRingCat.of K)} {f : X ⟶ Y}

private lemma secRes_comp_secPullback_aux {X' X₀ : Scheme.{u}}
    {sX' : X' ⟶ Spec (CommRingCat.of K)} {sX₀ : X₀ ⟶ Spec (CommRingCat.of K)}
    {g : X' ⟶ X₀} (hg : g ≫ sX₀ = sX') {U₁ U₂ : X₀.Opens} {V₁ V₂ : X'.Opens}
    (hU : U₁ ≤ U₂) (hV : V₁ ≤ V₂) (h₁ : V₁ ≤ g ⁻¹ᵁ U₁) (h₂ : V₂ ≤ g ⁻¹ᵁ U₂) (n : ℕ)
    (θ : deRhamSec sX₀ U₂ n) :
    deRhamSecRes sX' hV n (deRhamMap (secPullback hg h₂) n θ) =
      deRhamMap (secPullback hg h₁) n (deRhamSecRes sX₀ hU n θ) := by
  have hcomp : (secRes sX' hV).comp (secPullback hg h₂) = (secPullback hg h₁).comp (secRes sX₀ hU) := by
    ext x
    change (g.appLE U₂ V₂ h₂ ≫ X'.presheaf.map (homOfLE hV).op).hom x =
      (X₀.presheaf.map (homOfLE hU).op ≫ g.appLE U₁ V₁ h₁).hom x
    rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
  rw [deRhamSecRes, deRhamSecRes, ← LinearMap.comp_apply, ← deRhamMap_comp, hcomp, deRhamMap_comp,
    LinearMap.comp_apply]

theorem inter_le_preimage_inter (U : FinAffineCover X) (V : FinAffineCover Y)
    {ρ : Fin U.m → Fin V.m} (hρ : ∀ i, U.open_ i ≤ f ⁻¹ᵁ V.open_ (ρ i)) {q : ℕ}
    (α : Fin (q + 1) → Fin U.m) : U.inter α ≤ f ⁻¹ᵁ V.inter (ρ ∘ α) := by
  intro x hx
  change f x ∈ V.inter (ρ ∘ α)
  rw [mem_opensInter]
  exact fun k ↦ hρ (α k) ((mem_opensInter U.open_ α x).mp hx k)

/-- Transport of a corner functional along a `K`-morphism `f : X ⟶ Y` and a refinement `ρ` of
covers with `U_i ≤ f⁻¹ V_{ρ i}`: a form on the corner of `V` is pulled back to the corner of `U`
and evaluated there. -/
def comap (hf : f ≫ sY = sX) (V : FinAffineCover Y) (ρ : Fin U.m → Fin V.m)
    (hρ : ∀ i, U.open_ i ≤ f ⁻¹ᵁ V.open_ (ρ i)) : CornerFunctional sY V p q N where
  index := ρ ∘ F.index
  toLinearMap := F.toLinearMap ∘ₗ
    deRhamMap (secPullback hf (inter_le_preimage_inter U V hρ F.index)) (p + 1)
  exact η := by
    change F.toLinearMap (deRhamMap _ (p + 1) (deRhamDiff K _ p η)) = 0
    rw [deRhamMap_diff]
    exact F.exact _
  face k θ := by
    change F.toLinearMap (deRhamMap _ (p + 1) (deRhamSecRes sY _ (p + 1) θ)) = 0
    rw [← secRes_comp_secPullback_aux hf (opensInter_le_face V.open_ (ρ ∘ F.index) k)
      (opensInter_le_face U.open_ F.index k) (inter_le_preimage_inter U V hρ F.index)
      (inter_le_preimage_inter U V hρ (F.index ∘ k.succAbove))]
    exact F.face k _

/-- The transported corner functional induces the original one after pullback in cohomology. -/
theorem comap_onH_dR [X.IsSeparated] [Y.IsSeparated] (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hf : f ≫ sY = sX) (V : FinAffineCover Y)
    (ρ : Fin U.m → Fin V.m) (hρ : ∀ i, U.open_ i ≤ f ⁻¹ᵁ V.open_ (ρ i)) (n : ℕ)
    (h : p + 1 + (q + 1) = n + 1) :
    (F.comap hf V ρ hρ).onH_dR hY n h =
      (F.onH_dR hX n h).comp (H_dR_pullback hf hX hY (Int.ofNat (n + 1))) := by
  rw [H_dR_pullback_eq_pullbackChainMap hf hX hY U V ρ hρ]
  refine LinearMap.ext fun z => ?_
  obtain ⟨z', rfl⟩ := (H_dR_equiv sY hY V (Int.ofNat (n + 1))).surjective z
  induction z' using Submodule.Quotient.induction_on with | H z' => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    onH_dR_equiv]
  rfl

end Comap

end CornerFunctional

end HodgeComputer.CechDeRham

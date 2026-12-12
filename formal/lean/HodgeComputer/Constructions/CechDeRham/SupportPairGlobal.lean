import HodgeComputer.Constructions.CechDeRham.SupportPair
import HodgeComputer.Constructions.CechDeRham.RegularImmersionClass

/-!
# Isomorphisms of supported pairs

The supported cohomology equivalence of a pair of scheme isomorphisms
is induced by the map of compatible covers obtained by pulling back
both covers and retaining their indices.

Prepared for fqlx with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section

namespace HodgeComputer.CechDeRham

open CategoryTheory AlgebraicGeometry
universe u

variable {X₁ X₂ U₁ U₂ : Scheme.{u}} {j₁ : U₁ ⟶ X₁} {j₂ : U₂ ⟶ X₂}

namespace PairCover

private def preimageIso (e : X₁ ≅ X₂) (B : FinAffineCover X₂) : FinAffineCover X₁ where
  m := B.m
  open_ i := e.hom ⁻¹ᵁ B.open_ i
  isAffine i := (B.isAffine i).preimage _
  covers := by rw [← Scheme.Hom.preimage_iSup, B.covers, Scheme.Hom.preimage_top]

/-- Transport a compatible pair of affine covers along isomorphisms. -/
def isoPullback (B : PairCover j₂) (eX : X₁ ≅ X₂) (eU : U₁ ≅ U₂)
    (hsq : eU.hom ≫ j₂ = j₁ ≫ eX.hom) : PairCover j₁ where
  x := preimageIso eX B.x
  u := preimageIso eU B.u
  idx := B.idx
  sub i := by
    change eU.hom ⁻¹ᵁ B.u.open_ i ≤ j₁ ⁻¹ᵁ (eX.hom ⁻¹ᵁ B.x.open_ (B.idx i))
    rw [← Scheme.Hom.comp_preimage, ← hsq, Scheme.Hom.comp_preimage]
    exact eU.hom.preimage_mono (B.sub i)

/-- The map of pairs determined by the two isomorphisms uses the original indices. -/
def isoMap (B : PairCover j₂) (eX : X₁ ≅ X₂) (eU : U₁ ≅ U₂)
    (hsq : eU.hom ≫ j₂ = j₁ ≫ eX.hom) :
    Map (B.isoPullback eX eU hsq) B eX.hom eU.hom :=
  ⟨fun i => i, fun i => i, fun _ => le_rfl, fun _ => le_rfl, rfl⟩

end PairCover

/-- The canonical equivalence on supported cohomology is induced by a map of pairs
of finite affine covers. This presents it in the same form as a supported pullback. -/
theorem H_dR_support_iso_eq_pairMap {K : Type u} [CommRing K]
    [X₁.IsSeparated] [X₂.IsSeparated] [U₁.IsSeparated] [U₂.IsSeparated]
    {sX₁ : X₁ ⟶ Spec (CommRingCat.of K)} {sX₂ : X₂ ⟶ Spec (CommRingCat.of K)}
    {sU₁ : U₁ ⟶ Spec (CommRingCat.of K)} {sU₂ : U₂ ⟶ Spec (CommRingCat.of K)}
    (hj₁ : j₁ ≫ sX₁ = sU₁) (hj₂ : j₂ ≫ sX₂ = sU₂)
    (eX : X₁ ≅ X₂) (eU : U₁ ≅ U₂) (heX : eX.hom ≫ sX₂ = sX₁) (heU : eU.hom ≫ sU₂ = sU₁)
    (hsq : eU.hom ≫ j₂ = j₁ ≫ eX.hom)
    (hX₁ : Nonempty (FinAffineCover X₁)) (hX₂ : Nonempty (FinAffineCover X₂))
    (hU₁ : Nonempty (FinAffineCover U₁)) (hU₂ : Nonempty (FinAffineCover U₂)) (n : ℤ) :
    ∃ (A : PairCover j₁) (B : PairCover j₂) (r : PairCover.Map A B eX.hom eU.hom),
      (H_dR_support_iso hj₁ hj₂ eX eU heX heU hsq hX₁ hX₂ hU₁ hU₂ n).toLinearMap =
        r.map hj₁ hj₂ heX heU hsq hX₁ hU₁ hX₂ hU₂ n := by
  let C := Classical.choice hX₂
  let H := FinAffineCover.exists_refining_preimage hU₂ j₂ C
  let B : PairCover j₂ := ⟨C, H.choose, H.choose_spec.choose, H.choose_spec.choose_spec⟩
  exact ⟨B.isoPullback eX eU hsq, B, B.isoMap eX eU hsq, LinearMap.ext fun _ => rfl⟩

end HodgeComputer.CechDeRham
end

/-!
## Composition with an isomorphism of supported pairs

Pull the last pair of covers back along the isomorphisms. The given map
representing the composite then factors through these covers, with the
same indices. Independence of covers lets us replace the first map and
the supported isomorphism separately by this factorization.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeComputer.CechDeRham.PairCover.Map

universe u

variable {X U Y V Z W : Scheme.{u}} {j : U ⟶ X} {i : V ⟶ Y} {l : W ⟶ Z}
  {A A' : PairCover j} {B : PairCover i} {C : PairCover l}
  {f : X ⟶ Y} {g : U ⟶ V}

/-- Factor a composite map of covers through the inverse image of its target cover. -/
def throughIso (eX : Y ≅ Z) (eU : V ≅ W) (hsq : eU.hom ≫ l = i ≫ eX.hom)
    (t : Map A' C (f ≫ eX.hom) (g ≫ eU.hom)) :
    Map A' (C.isoPullback eX eU hsq) f g where
  ix := t.ix
  iu := t.iu
  subx a := by
    change A'.x.open_ a ≤ f ⁻¹ᵁ (eX.hom ⁻¹ᵁ C.x.open_ (t.ix a))
    rw [← Scheme.Hom.comp_preimage]
    exact t.subx a
  subu a := by
    change A'.u.open_ a ≤ g ⁻¹ᵁ (eU.hom ⁻¹ᵁ C.u.open_ (t.iu a))
    rw [← Scheme.Hom.comp_preimage]
    exact t.subu a
  comm := t.comm

variable {K : Type u} [CommRing K]
  {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
  {sY : Y ⟶ Spec (CommRingCat.of K)} {sV : V ⟶ Spec (CommRingCat.of K)}
  {sZ : Z ⟶ Spec (CommRingCat.of K)} {sW : W ⟶ Spec (CommRingCat.of K)}
  [X.IsSeparated] [U.IsSeparated] [Y.IsSeparated] [V.IsSeparated]
  [Z.IsSeparated] [W.IsSeparated]

/-- Pullback after the supported equivalence equals pullback by the composite,
with independent choices of affine covers for the two maps. -/
theorem map_comp_iso (s : Map A B f g) (eX : Y ≅ Z) (eU : V ≅ W)
    (t : Map A' C (f ≫ eX.hom) (g ≫ eU.hom))
    (hj : j ≫ sX = sU) (hi : i ≫ sY = sV) (hl : l ≫ sZ = sW)
    (hf : f ≫ sY = sX) (hg : g ≫ sV = sU) (h : g ≫ i = j ≫ f)
    (heX : eX.hom ≫ sZ = sY) (heU : eU.hom ≫ sW = sV) (hsq : eU.hom ≫ l = i ≫ eX.hom)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U))
    (hY : Nonempty (FinAffineCover Y)) (hV : Nonempty (FinAffineCover V))
    (hZ : Nonempty (FinAffineCover Z)) (hW : Nonempty (FinAffineCover W)) (n : ℤ) :
    (s.map hj hi hf hg h hX hU hY hV n).comp
      (H_dR_support_iso hi hl eX eU heX heU hsq hY hZ hV hW n).toLinearMap =
    t.map hj hl (by rw [Category.assoc, heX, hf]) (by rw [Category.assoc, heU, hg])
      (by rw [Category.assoc, hsq, ← Category.assoc, h, Category.assoc]) hX hU hZ hW n := by
  obtain ⟨_, _, r, hr⟩ := H_dR_support_iso_eq_pairMap hi hl eX eU heX heU hsq hY hZ hV hW n
  rw [hr, r.map_unique (C.isoMap eX eU hsq), s.map_unique (throughIso eX eU hsq t), map_comp]
  exact map_unique _ t _ _ _ _ _ _ _ _ _ _

/-- The same comparison when the scheme maps of the chosen cover map have
already been simplified using the defining geometric square. -/
theorem map_comp_iso_of_eq {f₁ : X ⟶ Z} {g₁ : U ⟶ W}
    (s : Map A B f g) (eX : Y ≅ Z) (eU : V ≅ W) (t : Map A' C f₁ g₁)
    (hj : j ≫ sX = sU) (hi : i ≫ sY = sV) (hl : l ≫ sZ = sW)
    (hf : f ≫ sY = sX) (hg : g ≫ sV = sU) (h : g ≫ i = j ≫ f)
    (heX : eX.hom ≫ sZ = sY) (heU : eU.hom ≫ sW = sV) (hsq : eU.hom ≫ l = i ≫ eX.hom)
    (hf₁ : f₁ ≫ sZ = sX) (hg₁ : g₁ ≫ sW = sU) (h₁ : g₁ ≫ l = j ≫ f₁)
    (ef : f ≫ eX.hom = f₁) (eg : g ≫ eU.hom = g₁)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U))
    (hY : Nonempty (FinAffineCover Y)) (hV : Nonempty (FinAffineCover V))
    (hZ : Nonempty (FinAffineCover Z)) (hW : Nonempty (FinAffineCover W)) (n : ℤ) :
    (s.map hj hi hf hg h hX hU hY hV n).comp
      (H_dR_support_iso hi hl eX eU heX heU hsq hY hZ hV hW n).toLinearMap =
    t.map hj hl hf₁ hg₁ h₁ hX hU hZ hW n := by
  subst f₁ g₁
  exact s.map_comp_iso eX eU t hj hi hl hf hg h heX heU hsq hX hU hY hV hZ hW n

end HodgeComputer.CechDeRham.PairCover.Map
end

/-!
## Restriction of supported classes on systems of affine covers

At every lattice label the ambient and complement covers form a pair.
The restriction maps are induced by the inclusions of both opens
with unchanged chart indices.
-/

noncomputable section

namespace HodgeComputer.CechDeRham.AffineOpenCoverSystem.Inclusion

open CategoryTheory AlgebraicGeometry
universe u

variable {X : Scheme.{u}} {L : Type u} [DistribLattice L]
  {D E : AffineOpenCoverSystem X L} (j : D.Inclusion E)

/-- The compatible covers of an ambient open and its complement at a lattice label. -/
def pair (U : L) : PairCover (X.homOfLE (j.open_le U)) :=
  ⟨D.cover U, E.cover U, j.index, j.cover_le U⟩

/-- Restriction to a smaller label uses the identity on both sets of chart indices. -/
def pairMap {U V : L} (h : V ≤ U) :
    PairCover.Map (j.pair V) (j.pair U)
      (X.homOfLE (OrderHomClass.mono D.open_ h))
      (X.homOfLE (OrderHomClass.mono E.open_ h)) :=
  ⟨id, id, D.cover_restrict_le h, E.cover_restrict_le h, rfl⟩

variable {K : Type u} [CommRing K] [X.IsSeparated] (sX : X ⟶ Spec (CommRingCat.of K))

/-- The geometric supported restriction is the pullback along the map of cover pairs. -/
theorem supportRestrict_eq_map {U V : L} (h : V ≤ U) (n : ℤ) :
    j.supportRestrict sX h n =
      (j.pairMap h).map
        (sX := (D.open_ V).ι ≫ sX) (sU := (E.open_ V).ι ≫ sX)
        (sY := (D.open_ U).ι ≫ sX) (sV := (E.open_ U).ι ≫ sX)
        (by rw [← Category.assoc, Scheme.homOfLE_ι])
        (by rw [← Category.assoc, Scheme.homOfLE_ι])
        (by rw [← Category.assoc, Scheme.homOfLE_ι])
        (by rw [← Category.assoc, Scheme.homOfLE_ι])
        (by rw [Scheme.homOfLE_homOfLE, Scheme.homOfLE_homOfLE])
        ⟨D.cover V⟩ ⟨E.cover V⟩ ⟨D.cover U⟩ ⟨E.cover U⟩ n := by
  rfl

end HodgeComputer.CechDeRham.AffineOpenCoverSystem.Inclusion
end

/-!
## Computing supported restriction on chosen chart covers

After identifying the top open with the original scheme, restriction
to any lattice label can be computed on arbitrary compatible covers.
This allows a two-open calculation on the complement of a center cut
out locally by two equations.
-/

noncomputable section
namespace HodgeComputer.CechDeRham.AffineOpenCoverSystem.Inclusion

open CategoryTheory AlgebraicGeometry
universe u

variable {X : Scheme.{u}} [X.IsSeparated] {L : Type u} [DistribLattice L]
  {D E : AffineOpenCoverSystem X L} (j : D.Inclusion E)
  {K : Type u} [CommRing K] (sX : X ⟶ Spec (CommRingCat.of K))

/-- A map from the chart covers computes the canonical supported restriction. -/
theorem global_restrict_eq_map {U V : L} (h : V ≤ U)
    (W : X.Opens) (hD : D.open_ U = ⊤) (hE : E.open_ U = W)
    (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W.toScheme))
    {A : PairCover (X.homOfLE (j.open_le V))} {B : PairCover W.ι}
    (w : E.open_ V ≤ W)
    (r : PairCover.Map A B (D.open_ V).ι (X.homOfLE w)) (n : ℤ) :
    (j.supportRestrict sX h n).comp (j.globalSupportEquiv sX U W hD hE hX hW n).symm.toLinearMap =
      r.map (sX := (D.open_ V).ι ≫ sX) (sU := (E.open_ V).ι ≫ sX)
        (sY := sX) (sV := W.ι ≫ sX)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) rfl rfl
        (by rw [← Category.assoc, Scheme.homOfLE_ι])
        (by rw [Scheme.homOfLE_ι, Scheme.homOfLE_ι])
        ⟨D.cover V⟩ ⟨E.cover V⟩ hX hW n := by
  let eX : (D.open_ U).toScheme ≅ X :=
    IsOpenImmersion.isoOfRangeEq (D.open_ U).ι (𝟙 X) (by
      rw [← Scheme.Hom.coe_opensRange, Scheme.Opens.opensRange_ι, hD,
        ← Scheme.Hom.coe_opensRange, Scheme.Hom.opensRange_of_isIso])
  let eW : (E.open_ U).toScheme ≅ W.toScheme :=
    IsOpenImmersion.isoOfRangeEq (E.open_ U).ι W.ι (by rw [hE])
  have ex : eX.hom = (D.open_ U).ι := by
    simpa only [Category.comp_id] using IsOpenImmersion.isoOfRangeEq_hom_fac
      (D.open_ U).ι (𝟙 X) _
  have ew : eW.hom ≫ W.ι = (E.open_ U).ι :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have hx : X.homOfLE (OrderHomClass.mono D.open_ h) ≫ eX.hom = (D.open_ V).ι := by
    rw [ex, Scheme.homOfLE_ι]
  have hw : X.homOfLE (OrderHomClass.mono E.open_ h) ≫ eW.hom = X.homOfLE w := by
    apply (cancel_mono W.ι).mp
    rw [Category.assoc, ew, Scheme.homOfLE_ι, Scheme.homOfLE_ι]
  rw [supportRestrict_eq_map]
  unfold globalSupportEquiv
  rw [LinearEquiv.symm_symm]
  exact (j.pairMap h).map_comp_iso_of_eq eX eW r
    (sX := (D.open_ V).ι ≫ sX) (sU := (E.open_ V).ι ≫ sX)
    (sY := (D.open_ U).ι ≫ sX) (sV := (E.open_ U).ι ≫ sX)
    (sZ := sX) (sW := W.ι ≫ sX)
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) (by rw [← Category.assoc, Scheme.homOfLE_ι]) rfl
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) (by rw [← Category.assoc, Scheme.homOfLE_ι])
    (by rw [Scheme.homOfLE_homOfLE, Scheme.homOfLE_homOfLE])
    (by rw [ex]) (by rw [← Category.assoc, ew]) (by rw [ex, ew, Scheme.homOfLE_ι])
    rfl (by rw [← Category.assoc, Scheme.homOfLE_ι]) (by rw [Scheme.homOfLE_ι, Scheme.homOfLE_ι])
    hx hw ⟨D.cover V⟩ ⟨E.cover V⟩ ⟨D.cover U⟩ ⟨E.cover U⟩ hX hW n

end HodgeComputer.CechDeRham.AffineOpenCoverSystem.Inclusion
end

import HodgeComputer.Constructions.EllipticPoints.AffineComparison

/-!
# Restriction to smaller opens and supported cohomology

These arguments apply to the cover-independent Čech–de Rham theory of
any separated scheme with a finite affine cover. Vanishing on an open
is equivalent to lifting from cohomology supported on its complement.
-/

noncomputable section
namespace EllipticPoints.Forms
open AlgebraicGeometry CategoryTheory TopologicalSpace HodgeComputer.CechDeRham

section
variable {K : Type} [CommRing K] {X Y Z : Scheme}
  [X.IsSeparated] [Y.IsSeparated] [Z.IsSeparated]
  {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
  {sZ : Z ⟶ Spec (CommRingCat.of K)}
  {hX : Nonempty (FinAffineCover X)} {hY : Nonempty (FinAffineCover Y)}
  {i : Y ⟶ X} {j : Z ⟶ X} {n : ℤ}

theorem zero_of_range [IsOpenImmersion i] (hi : i ≫ sX = sY) (hj : j ≫ sX = sZ)
    (hZ : Nonempty (FinAffineCover Z)) (h : Set.range j ⊆ Set.range i)
    {u : H_dR sX hX n} (hu : H_dR_pullback hi hY hX n u = 0) :
    H_dR_pullback hj hZ hX n u = 0 := by
  have hl := IsOpenImmersion.lift_fac i j h
  generalize IsOpenImmersion.lift i j h = g at hl
  subst j
  have hg : g ≫ sY = sZ := by rw [Category.assoc, hi] at hj; exact hj
  rw [H_dR_pullback_comp hg hi hZ hY, LinearMap.comp_apply, hu, map_zero]

theorem supported_iff (hi : i ≫ sX = sY) (hY : Nonempty (FinAffineCover Y))
    (u : H_dR sX hX n) :
    (∃ z : H_dR_support hi hX hY n, H_dR_support_to_H_dR hi hX hY n z = u) ↔
      H_dR_pullback hi hY hX n u = 0 := by
  constructor
  · rintro ⟨z,rfl⟩
    exact H_dR_pullback_support_to_H_dR hi hX hY n z
  · intro h
    let V := Classical.choice hX
    let w := FinAffineCover.exists_refining_preimage hY i V
    let f := pullbackChainMap hi w.choose V w.choose_spec.choose w.choose_spec.choose_spec
    rw [H_dR_pullback_eq_pullbackChainMap hi hY hX w.choose V
      w.choose_spec.choose w.choose_spec.choose_spec n] at h
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
    have hsymm : (H_dR_equiv sX hX V n).symm u = u := by
      have e : H_dR_equiv sX hX V n = LinearEquiv.refl K _ := coverIso_self sX V n
      rw [e]; rfl
    rw [hsymm] at h
    have he : f.mapH n u = 0 := (H_dR_equiv sY hY w.choose n).injective
      (h.trans (map_zero _).symm)
    exact (KComplex.fib_exact_at_A f n u).mp he

/-! A predicate on an arrow, to avoid expanding the Čech cohomology
and its scalar instances when comparing concrete open immersions. -/
def Vanishes (hi : i ≫ sX = sY) (hY : Nonempty (FinAffineCover Y))
    (u : H_dR sX hX n) : Prop := H_dR_pullback hi hY hX n u = 0

def Lifts (hi : i ≫ sX = sY) (hY : Nonempty (FinAffineCover Y))
    (u : H_dR sX hX n) : Prop :=
  ∃ z : H_dR_support hi hX hY n, H_dR_support_to_H_dR hi hX hY n z = u

theorem vanishes_iff_lifts (hi : i ≫ sX = sY) (hY : Nonempty (FinAffineCover Y))
    (u : H_dR sX hX n) : Vanishes hi hY u ↔ Lifts hi hY u :=
  (supported_iff hi hY u).symm

theorem vanishes_mono [IsOpenImmersion i] [IsOpenImmersion j] (hi : i ≫ sX = sY) (hj : j ≫ sX = sZ)
    (hZ : Nonempty (FinAffineCover Z)) (h : j.opensRange ≤ i.opensRange)
    {u : H_dR sX hX n} (hu : Vanishes hi hY u) : Vanishes hj hZ u :=
  zero_of_range hi hj hZ h hu

end

section
variable {K : Type} [Field K] {X : Scheme} [X.IsSeparated]
  {sX : X ⟶ Spec (CommRingCat.of K)} {hX : Nonempty (FinAffineCover X)} {n : ℤ}
  {A : Type} [CommRing A] [Algebra K A]

instance principal_immersion (K : Type) [Field K] [Algebra K A] (r : A) :
    IsOpenImmersion (specMap (away K r)) :=
  IsOpenImmersion.of_isLocalization r

theorem principal_range (K : Type) [Field K] [Algebra K A] (r : A) :
    (specMap (away K r)).opensRange = PrimeSpectrum.basicOpen r := by
  ext1
  exact PrimeSpectrum.localization_away_comap_range _ _

theorem principal_nonempty [IsDomain A] (K : Type) [Field K] [Algebra K A] {r : A} (hr : r ≠ 0) :
    (specMap (away K r)).opensRange ≠ ⊥ := by
  intro h
  exact hr (isNilpotent_iff_eq_zero.mp
    ((PrimeSpectrum.basicOpen_eq_bot_iff r).mp ((principal_range K r).symm.trans h)))

theorem principal_inside (K : Type) [Field K] [Algebra K A] {V : (space A).Opens}
    (hV : V ≠ ⊥) : ∃ r : A, r ≠ 0 ∧ (specMap (away K r)).opensRange ≤ V := by
  obtain ⟨x,hx⟩ := (Opens.ne_bot_iff_nonempty _).mp hV
  obtain ⟨_,⟨r,rfl⟩,hr,hle⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    hx V.isOpen
  refine ⟨r, ?_, ?_⟩
  · rintro rfl
    exact (show (0 : A) ∉ x.asIdeal from hr) (Ideal.zero_mem _)
  · rw [principal_range]
    exact hle

theorem restrict_chart (e : space A ⟶ X) (he : e ≫ sX = specBase K A)
    (u : H_dR sX hX n) (w : (deRhamComplex K A).H n)
    (hw : H_dR_pullback he (cover A) hX n u = affineClass K A n w) (r : A) :
    Vanishes (i := specMap (away K r) ≫ e)
      (by rw [Category.assoc,he,specOver] : _ = specBase K (Localization.Away r))
      (cover (Localization.Away r)) u ↔
      (deRhamComplexMap (away K r)).mapH n w = 0 := by
  rw [Vanishes,H_dR_pullback_comp (specOver (away K r)) he _ (cover A), LinearMap.comp_apply, hw,
    affine_natural, map_eq_zero_iff _ (affineClass _ _ _).injective]

end
end EllipticPoints.Forms

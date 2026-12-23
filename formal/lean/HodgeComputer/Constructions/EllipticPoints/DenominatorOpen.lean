import HodgeComputer.Constructions.EllipticPoints.DenominatorSection

/-!
# The exact image of the principal open

The locus a v Sʰ ≠ 0 in the projective fourfold is the image of the
principal localization of U obtained by inverting S.
-/

noncomputable section
namespace EllipticPoints.Explicit
open AlgebraicGeometry CategoryTheory TopologicalSpace CyclicCover.Skew Forms
open Projective EllipticPoints.Affine

theorem range_cut {Y Z T : Scheme} (i : Y ⟶ T) (j : Z ⟶ Y)
    [IsOpenImmersion i] [IsOpenImmersion j] {V : T.Opens} (e : j.opensRange = i ⁻¹ᵁ V) :
    (j ≫ i).opensRange = i.opensRange ⊓ V := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨⟨j z,rfl⟩,?_⟩
    change j z ∈ i ⁻¹ᵁ V
    rw [← e]
    exact ⟨z,rfl⟩
  · rintro ⟨⟨y,rfl⟩,h⟩
    have hy : y ∈ j.opensRange := by rw [e]; exact h
    obtain ⟨z,rfl⟩ := Scheme.Hom.mem_opensRange.mp hy
    exact ⟨z,rfl⟩

theorem unit_factor {A : Type} [CommRing A] {a : A} (ha : IsUnit a) (t : A) :
    PrimeSpectrum.basicOpen (a*t) = PrimeSpectrum.basicOpen t := by
  rw [PrimeSpectrum.basicOpen_mul]
  apply inf_eq_right.mpr
  intro z _
  have : z.asIdeal.IsPrime := z.isPrime
  exact z.asIdeal.notMem_of_isUnit ha

theorem pull_poly {A : Type} [CommRing A] [Algebra ℂ A] (ψ : Part (c 0) →ₐ[ℂ] A)
    {p : P} {n : ℕ} (hp : p.IsHomogeneous n) (hn : 0 < n) :
    (specMap ψ ≫ incl (c_mem 0) (by decide)) ⁻¹ᵁ patch (q p) =
      PrimeSpectrum.basicOpen (MvPolynomial.aeval (ψ ∘ ratio 0) p) := by
  rw [Scheme.Hom.comp_preimage, incl, patch,
    Proj.awayι_preimage_basicOpen grade (c_mem 0) (by decide)
      (show q p ∈ grade n from ⟨p,hp,rfl⟩) hn, loc_elem hp, specMap,
    SpecMap_preimage_basicOpen]
  exact congrArg PrimeSpectrum.basicOpen (Projective.eval_map ψ (ratio 0) p)

variable (χ : ℂ) (hχ : χ^6 = -1)

theorem image_chart :
    (embedding χ hχ).opensRange = patch (c 0) ⊓ patch (c 5) := by
  let e := patchMap χ hχ ≫ incl (c_mem 0) (by decide)
  have he : e.opensRange = patch (c 0) := by
    exact (Scheme.Hom.opensRange_comp_of_isIso (patchMap χ hχ) (incl (c_mem 0) (by decide))).trans
      (Proj.opensRange_awayι grade _ (c_mem 0) (by decide))
  have : IsOpenImmersion (specMap j) := principal_immersion ℂ W
  have h : (specMap j).opensRange = e ⁻¹ᵁ patch (c 5) := by
    change (specMap (away ℂ W)).opensRange =
      (specMap (toChart χ hχ) ≫ incl (c_mem 0) (by decide)) ⁻¹ᵁ patch (q (MvPolynomial.X 5))
    rw [principal_range,pull_poly _ (MvPolynomial.isHomogeneous_X ℂ 5) (by decide),
      MvPolynomial.aeval_X,Function.comp_apply,toChart_ratio]
    exact (unit_factor ((root_ne hχ).isUnit.map (algebraMap ℂ R)) W).symm
  exact (range_cut e _ h).trans (congrArg (· ⊓ patch (c 5)) he)

theorem preimage_section (S : Poly) :
    (embedding χ hχ) ⁻¹ᵁ patch (q (polynomial S)) = PrimeSpectrum.basicOpen (polyMap S) := by
  rw [embedding_eq,pull_poly _ (homogeneous S) (by omega),chart_map_ratio,chart_eval,
    unit_factor (v_unit χ hχ)]

theorem open_eq (S : Poly) :
    (specMap (away ℂ (polyMap S)) ≫ embedding χ hχ).opensRange = patch (q (polynomial S)) := by
  rw [range_cut _ _ ((principal_range ℂ _).trans (preimage_section χ hχ S).symm),
    image_chart,polynomial,map_mul,map_mul,patch,patch,patch,Proj.basicOpen_mul,
    Proj.basicOpen_mul]
  exact inf_eq_right.mpr inf_le_left

end EllipticPoints.Explicit

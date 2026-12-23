import HodgeComputer.Constructions.EllipticPoints.AmbientOpen
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# The actual projective pair (ℙ⁵,X)

The quotient by F gives a closed immersion over ℂ. Its set-theoretic
image is exactly the complement of the open used for the five-form.
-/

noncomputable section
namespace EllipticPoints.Projective.AmbientSpace
open AlgebraicGeometry CategoryTheory HomogeneousIdeal HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra

def quotient : polyGrade →+*ᵍ grade where
  toRingHom := q.toRingHom
  map_mem := fun _ {p} hp => ⟨p,hp,rfl⟩

theorem onto : Function.Surjective quotient := Ideal.Quotient.mk_surjective

theorem irrelevant_le : irrelevant grade ≤ HomogeneousIdeal.map quotient (irrelevant polyGrade) := by
  refine toIdeal_le_toIdeal_iff.mp ((toIdeal_irrelevant_le grade).mpr ?_)
  rintro n hn _ ⟨p,hp,rfl⟩
  exact Ideal.mem_map_of_mem quotient.toRingHom (mem_irrelevant_of_mem polyGrade hn hp)

def cut : X ⟶ space₅ := Proj.map quotient irrelevant_le

theorem cut_patch (p : P) : cut ⁻¹ᵁ Proj.basicOpen polyGrade p = patch (q p) := rfl

theorem cut_image (y : space₅) :
    y ∈ Set.range cut ↔ F ∈ y.asHomogeneousIdeal.toIdeal := by
  constructor
  · rintro ⟨b,rfl⟩
    change q F ∈ b.asHomogeneousIdeal.toIdeal
    have he : q F = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_singleton _))
    rw [he]
    exact zero_mem _
  · intro hy
    let J := HomogeneousIdeal.map quotient y.asHomogeneousIdeal
    have hk : RingHom.ker quotient ≤ y.asHomogeneousIdeal.toIdeal := by
      change RingHom.ker (Ideal.Quotient.mk I) ≤ _
      rw [Ideal.mk_ker,I,Ideal.span_singleton_le_iff_mem]
      exact hy
    have hj : J.comap quotient = y.asHomogeneousIdeal := by
      apply HomogeneousIdeal.toIdeal_injective
      rw [toIdeal_comap,show J = _ from rfl,toIdeal_map,Ideal.comap_map_of_surjective quotient onto]
      exact sup_eq_left.mpr hk
    have hp : J.toIdeal.IsPrime := by
      let := y.isPrime
      exact Ideal.map_isPrime_of_surjective onto hk
    have hn : ¬irrelevant grade ≤ J := by
      intro hl
      apply y.not_irrelevant_le
      rw [← hj]
      refine toIdeal_le_toIdeal_iff.mp ((toIdeal_irrelevant_le polyGrade).mpr ?_)
      intro n hn x hx
      exact hl (mem_irrelevant_of_mem grade hn (quotient.map_mem
        (show x ∈ polyGrade n from hx)))
    exact ⟨⟨J,hp,hn⟩,ProjectiveSpectrum.ext hj⟩

theorem disjoint_complement : Set.range cut = (Set.range inclusion)ᶜ := by
  ext y
  have he : Set.range inclusion = (Proj.basicOpen polyGrade F : Set space₅) :=
    congrArg SetLike.coe image
  rw [cut_image,he]
  exact not_not.symm

theorem away_onto {p : P} {n : ℕ} (hp : p ∈ polyGrade n) :
    Function.Surjective (Away.map quotient p) := by
  intro a
  obtain ⟨k,b,hb,rfl⟩ := Away.mk_surjective grade (quotient.map_mem hp) a
  obtain ⟨u,hu,rfl⟩ := hb
  exact ⟨Away.mk _ hp k u hu,Away.map_mk quotient p hp k u hu⟩

theorem closed_locally {p : P} {n : ℕ} (hp : p ∈ polyGrade n) (hn : 0 < n) :
    IsClosedImmersion (cut ∣_ Proj.basicOpen polyGrade p) := by
  let e := Proj.basicOpenIsoSpec grade (quotient p) (quotient.map_mem hp) hn
  let e' := Proj.basicOpenIsoSpec polyGrade p hp hn
  let f := Spec.map (CommRingCat.ofHom (Away.map quotient p))
  have hf : IsClosedImmersion f := IsClosedImmersion.spec_of_surjective _ (away_onto hp)
  have he : cut ∣_ Proj.basicOpen polyGrade p = e.hom ≫ f ≫ e'.inv := by
    apply (cancel_mono (Proj.basicOpen polyGrade p).ι).mp
    rw [morphismRestrict_ι]
    change (Proj.basicOpen grade (quotient p)).ι ≫ cut =
      (e.hom ≫ f ≫ e'.inv) ≫ (Proj.basicOpen polyGrade p).ι
    rw [Category.assoc,Category.assoc]
    apply (cancel_epi e.inv).mp
    rw [Iso.inv_hom_id_assoc,← Category.assoc]
    exact Proj.awayι_comp_map quotient irrelevant_le hn p hp
  rw [he]
  exact inferInstanceAs (IsClosedImmersion (e.hom ≫ f ≫ e'.inv))

theorem coord_cover : ⨆ i : Index, basic i = ⊤ := by
  refine Proj.iSup_basicOpen_eq_top' polyGrade MvPolynomial.X
    (fun i => ⟨1,MvPolynomial.isHomogeneous_X _ _⟩) ?_
  let A := Algebra.adjoin (polyGrade 0) (Set.range (MvPolynomial.X (R := ℂ) (σ := Index)))
  apply Algebra.eq_top_iff.mpr
  intro p
  change p ∈ A
  induction p using MvPolynomial.induction_on with
  | C t => exact A.algebraMap_mem (coefficients t)
  | add a b ha hb => exact A.add_mem ha hb
  | mul_X a i ha => exact A.mul_mem ha (Algebra.subset_adjoin ⟨i,rfl⟩)

instance closed : IsClosedImmersion cut :=
  (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsClosedImmersion) basic coord_cover).mpr
    fun i => closed_locally (n := 1) (p := MvPolynomial.X i)
      (MvPolynomial.isHomogeneous_X _ _) (by decide)

theorem cut_constants (p : P) (a : ℂ) :
    Away.map quotient p (fromZeroRingHom polyGrade (Submonoid.powers p) (coefficients a)) =
      coeffPart (quotient p) a := by
  apply valPart_inj
  change Localization.mk (quotient (algebraMap ℂ P a))
    (⟨quotient 1,by simp⟩ : Submonoid.powers (quotient p)) =
      Localization.mk (algebraMap ℂ Cone a) 1
  rw [show quotient (algebraMap ℂ P a) = algebraMap ℂ Cone a from q.commutes a]
  congr 1

theorem cut_over_locally {d : ℕ} {p : P} (hp : p ∈ polyGrade d) (hd : 0 < d) :
    incl (quotient.map_mem hp) hd ≫ cut ≫ structureMap =
      incl (quotient.map_mem hp) hd ≫ base := by
  refine (Proj.awayι_comp_map_assoc quotient irrelevant_le hd p hp structureMap).trans ?_
  rw [incl_over,structureMap,Proj.awayι_toSpecZero_assoc,← Spec.map_comp,← Spec.map_comp]
  apply congrArg Spec.map
  ext z : 2
  exact cut_constants p z

theorem cut_over : cut ≫ structureMap = base :=
  (Proj.mapAffineOpenCover _ irrelevant_le).openCover.hom_ext _ _ fun s =>
    cut_over_locally s.2.2 s.1.2

end EllipticPoints.Projective.AmbientSpace

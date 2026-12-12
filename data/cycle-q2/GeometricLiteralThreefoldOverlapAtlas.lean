import Proposal.GeometricSeedFamilyChart
import Proposal.GeometricLiteralAmbientChartOverlap
import Proposal.GeometricLiteralThreefoldResidueChartMaps

/-!
# Weighted chart transitions on the fixed threefold

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## The two restrictions on the weight-one projective overlap

For the cubic family, the chart rings at two weight-one coordinates
restrict to the degree-zero localization at their product. A homogeneous
numerator of degree `n` changes by the `n`th power of the coordinate
ratio. Both restrictions give the native overlap maps to the family.
-/

noncomputable section
namespace CycleQ2LiteralAmbientFamilyOverlap

open CategoryTheory AlgebraicGeometry MvPolynomial
open CycleQ2SeedCubicFamily CycleQ2SeedProjectiveFamily CycleQ2SeedFamilyChart
  CycleQ2GeometricIncidenceProj

local instance familyCommRing (r : ℂ) : CommRing (FamilyRing r) :=
  Ideal.Quotient.commRing (familyIdeal r)

abbrev pairDen (r : ℂ) (i j : Fin 4) : FamilyRing r :=
  familyCoordinate r i.castSucc * familyCoordinate r j.castSucc

abbrev PairRing (r : ℂ) (i j : Fin 4) :=
  HomogeneousLocalization.Away (familyGrade r) (pairDen r i j)

private theorem pairDen_comm (r : ℂ) (i j : Fin 4) :
    pairDen r i j = familyCoordinate r j.castSucc * familyCoordinate r i.castSucc :=
  mul_comm (familyCoordinate r i.castSucc) (familyCoordinate r j.castSucc)

def leftRestriction (r : ℂ) (i j : Fin 4) : ChartRing r i →+* PairRing r i j :=
  HomogeneousLocalization.awayMap (familyGrade r) (coordinate_mem_grade r j) rfl

def rightRestriction (r : ℂ) (i j : Fin 4) : ChartRing r j →+* PairRing r i j :=
  HomogeneousLocalization.awayMap (familyGrade r) (coordinate_mem_grade r i) (pairDen_comm r i j)

private theorem localizationElement (r : ℂ) (i j : Fin 4) :
    HomogeneousLocalization.Away.isLocalizationElem (coordinate_mem_grade r i)
      (coordinate_mem_grade r j) = coordinateRatio r i j.castSucc := by
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.Away.isLocalizationElem, coordinateRatio, homogeneousFraction,
    CycleQ2SeedFermatProj.geometricWeight_castSucc, HomogeneousLocalization.Away.val_mk, pow_one]
  rfl

theorem leftRestriction_isLocalization (r : ℂ) (i j : Fin 4) :
    letI := (leftRestriction r i j).toAlgebra
    IsLocalization.Away (coordinateRatio r i j.castSucc) (PairRing r i j) := by
  let := (leftRestriction r i j).toAlgebra
  rw [← localizationElement]
  exact HomogeneousLocalization.Away.isLocalization_mul (coordinate_mem_grade r i)
    (coordinate_mem_grade r j) rfl (by decide)

theorem rightRestriction_isLocalization (r : ℂ) (i j : Fin 4) :
    letI := (rightRestriction r i j).toAlgebra
    IsLocalization.Away (coordinateRatio r j i.castSucc) (PairRing r i j) := by
  let := (rightRestriction r i j).toAlgebra
  rw [← localizationElement]
  exact HomogeneousLocalization.Away.isLocalization_mul (coordinate_mem_grade r j)
    (coordinate_mem_grade r i) (pairDen_comm r i j) (by decide)

private theorem restriction_fraction_val (r : ℂ) (i j : Fin 4) (x : FamilyRing r)
    (hx : x = pairDen r i j) (n : ℕ) (p : FamilyPolynomial)
    (hp : p.IsWeightedHomogeneous geometricWeight n) :
    (HomogeneousLocalization.awayMap (familyGrade r) (coordinate_mem_grade r j) hx
      (homogeneousFraction r i n p hp)).val =
      Localization.mk (familyQuotient r p * familyCoordinate r j.castSucc ^ n)
        ⟨x ^ n, Submonoid.pow_mem _ (Submonoid.mem_powers x) n⟩ := by
  rw [homogeneousFraction, HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.Away.val_mk]

/-- Clearing the chart-ratio denominator compares the two restrictions
of the same homogeneous numerator in every degree. -/
theorem fraction_change (r : ℂ) (i j : Fin 4) (n : ℕ) (p : FamilyPolynomial)
    (hp : p.IsWeightedHomogeneous geometricWeight n) :
    rightRestriction r i j (homogeneousFraction r j n p hp) *
      leftRestriction r i j (coordinateRatio r i j.castSucc) ^ n =
        leftRestriction r i j (homogeneousFraction r i n p hp) := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow]
  simp only [leftRestriction, rightRestriction, coordinateRatio,
    restriction_fraction_val, CycleQ2SeedFermatProj.geometricWeight_castSucc]
  rw [Localization.mk_pow, Localization.mk_mul, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [Submonoid.coe_one, Submonoid.coe_mul, SubmonoidClass.coe_pow, one_mul,
    pairDen, mul_pow, pow_one, familyCoordinate]
  ring

private theorem restrictions_square {A σ : Type} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (G : ℕ → σ) [GradedRing G] (a b : A)
    (ha : a ∈ G 1) (hb : b ∈ G 1) :
    Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap G hb (x := a * b) rfl)) ≫
      Proj.awayι G a ha (by decide) =
    Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap G ha (mul_comm a b))) ≫
      Proj.awayι G b hb (by decide) := by
  rw [Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]

/-- The two overlap restrictions induce the same morphism to the projective family. -/
theorem normalized_away_square (r : ℂ) (i j : Fin 4) :
    Spec.map (CommRingCat.ofHom (leftRestriction r i j)) ≫
      Proj.awayι (familyGrade r) (familyCoordinate r i.castSucc) (coordinate_mem_grade r i)
        (by decide) =
    Spec.map (CommRingCat.ofHom (rightRestriction r i j)) ≫
      Proj.awayι (familyGrade r) (familyCoordinate r j.castSucc) (coordinate_mem_grade r j)
        (by decide) :=
  restrictions_square (familyGrade r) (familyCoordinate r i.castSucc)
    (familyCoordinate r j.castSucc) (coordinate_mem_grade r i) (coordinate_mem_grade r j)

end CycleQ2LiteralAmbientFamilyOverlap
end

/-! Comparison of the weighted transition morphisms on the native fixed threefold.
-/

noncomputable section

namespace CycleQ2LiteralAmbientChartTransition

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open CycleQ2GeometricIncidenceProj CycleQ2SeedCubicFamily CycleQ2SeedProjectiveFamily
  CycleQ2SeedFamilyChart CycleQ2SeedFamilyNormalized CycleQ2LiteralAmbientSmooth
  CycleQ2LiteralAmbientCharts CycleQ2LiteralAmbientChartOverlap
  CycleQ2IncidenceDehomogenizedChart CycleQ2LiteralAbelJacobiContraction
  CycleQ2LiteralThreefoldResidueCoordinates CycleQ2LiteralThreefoldResidueChartMaps

attribute [local instance] CycleQ2LiteralThreefoldResidueCoordinates.fixedAmbientAlgebra
  CycleQ2LiteralThreefoldResidueChartMaps.fixedAmbientTower
  CycleQ2LiteralThreefoldResidueChartMaps.sourceFixedAlgebra
  CycleQ2LiteralThreefoldResidueChartMaps.sourceFixedTower

private abbrev Chart (i : Fin 4) := CycleQ2SeedFamilyChart.ChartRing 57 i

private def chartValue (i : Fin 4) : Chart i →+* T i :=
  (chartSpecialization i).comp (chartToNormalized 57 i).toRingHom

private theorem chartValue_fraction (i : Fin 4) (n : ℕ) (p : FamilyPolynomial)
    (hp : p.IsWeightedHomogeneous geometricWeight n) :
    chartValue i (CycleQ2SeedFamilyChart.homogeneousFraction 57 i n p hp) =
      Ideal.Quotient.mk (fixedIdeal i)
        (dehomogenize i (MvPolynomial.map (coefficientEvaluation incidenceCoefficients) p)) := by
  rw [chartValue, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    chartToNormalized_homogeneousFraction, chartSpecialization_polynomial]

private theorem chartValue_ratio (i : Fin 4) (k : Fin 3) :
    chartValue i (CycleQ2SeedFamilyChart.coordinateRatio 57 i (i.succAbove k).castSucc) =
      Ideal.Quotient.mk (fixedIdeal i) (X (some k)) := by
  change chartSpecialization i (chartToNormalized 57 i _) = _
  rw [chartToNormalized_coordinateRatio, chartSpecialization_ratio, linearCoordinate_succAbove]

private def sourceValue (i : Fin 4) (k : Fin 3) : Chart i →+* FixedOverlap i k :=
  (algebraMap (T i) (FixedOverlap i k)).comp (chartValue i)

private def targetValue (i : Fin 4) (k : Fin 3) : Chart (i.succAbove k) →+* FixedOverlap i k :=
  (fixedTargetMap i k).toRingHom.comp (chartValue (i.succAbove k))

private theorem sourceValue_ratio_unit (i : Fin 4) (k : Fin 3) :
    IsUnit (sourceValue i k (CycleQ2SeedFamilyChart.coordinateRatio 57 i (i.succAbove k).castSucc)) := by
  rw [sourceValue, RingHom.comp_apply, chartValue_ratio]
  exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away
    (Ideal.Quotient.mk (fixedIdeal i) (X (some k)))) _

private theorem source_polynomial (i : Fin 4) (k : Fin 3) (p : ChartPolynomial ℂ) :
    algebraMap (T i) (FixedOverlap i k) (Ideal.Quotient.mk (fixedIdeal i) p) =
      ambientToFixed i k (aeval (overlapCoordinates k) p) :=
  (AlgHom.congr_fun (fixedSourceMap_eq i k) (Ideal.Quotient.mk _ p)).symm

/-- A homogeneous polynomial restricts from either chart with exactly the power
of Xj/Xi dictated by its weight. Both sides are in the fixed-sextic overlap ring. -/
private theorem fraction_change_specialized (i : Fin 4) (k : Fin 3) (n : ℕ)
    (p : FamilyPolynomial) (hp : p.IsWeightedHomogeneous geometricWeight n) :
    targetValue i k (CycleQ2SeedFamilyChart.homogeneousFraction 57 (i.succAbove k) n p hp) *
      sourceValue i k (CycleQ2SeedFamilyChart.coordinateRatio 57 i (i.succAbove k).castSucc)^n =
        sourceValue i k (CycleQ2SeedFamilyChart.homogeneousFraction 57 i n p hp) := by
  let q := MvPolynomial.map (coefficientEvaluation incidenceCoefficients) p
  have hq : q.IsWeightedHomogeneous geometricWeight n := by
    intro m hm
    apply hp
    intro hz
    exact hm (by rw [MvPolynomial.coeff_map, hz, map_zero])
  have ht := homogeneous_change i (i.succAbove k) (overlapCoordinates k) (overlapInverse k)
    (by simpa only [Fin.insertNth_apply_succAbove] using overlapInverse_mul k) q hq
  simp only [sourceValue, targetValue, RingHom.comp_apply, chartValue_fraction, chartValue_ratio,
    source_polynomial, aeval_X]
  change ambientToFixed i k (aeval (changedCoordinate i (i.succAbove k) (overlapCoordinates k)
      (overlapInverse k)) (dehomogenize _ q)) * (ambientToFixed i k (overlapCoordinates k (some k)))^n =
        ambientToFixed i k (aeval (overlapCoordinates k) (dehomogenize i q))
  rw [← map_pow, ← map_mul]
  apply congrArg (ambientToFixed i k)
  rw [ht]
  calc
    _ = (overlapInverse k * overlapCoordinates k (some k))^n *
        aeval (overlapCoordinates k) (dehomogenize i q) := by ring
    _ = _ := by rw [overlapInverse_mul, one_pow, one_mul]

private theorem chartValue_toFamily (i : Fin 4) :
    chartInclusion i ≫ pullback.snd incidenceParameter (familyToParameters 57) =
      Spec.map (CommRingCat.ofHom (chartValue i)) ≫
        Proj.awayι (familyGrade 57) (familyCoordinate 57 i.castSucc)
          (CycleQ2SeedFamilyChart.coordinate_mem_grade 57 i) (by decide) := by
  rw [chartInclusion_toFamily, normalizedChartToFamily_away, ← Category.assoc, ← Spec.map_comp]
  rfl

open CycleQ2LiteralAmbientFamilyOverlap

private def pairValue (i : Fin 4) (k : Fin 3) :
    PairRing 57 i (i.succAbove k) →+* FixedOverlap i k := by
  letI := (leftRestriction 57 i (i.succAbove k)).toAlgebra
  letI := leftRestriction_isLocalization 57 i (i.succAbove k)
  exact IsLocalization.Away.lift (CycleQ2SeedFamilyChart.coordinateRatio 57 i (i.succAbove k).castSucc)
    (g := sourceValue i k) (sourceValue_ratio_unit i k)

private theorem pairValue_left (i : Fin 4) (k : Fin 3) (x : Chart i) :
    pairValue i k (leftRestriction 57 i (i.succAbove k) x) = sourceValue i k x := by
  let := (leftRestriction 57 i (i.succAbove k)).toAlgebra
  let := leftRestriction_isLocalization 57 i (i.succAbove k)
  exact IsLocalization.Away.lift_eq (CycleQ2SeedFamilyChart.coordinateRatio 57 i (i.succAbove k).castSucc)
    (g := sourceValue i k) (sourceValue_ratio_unit i k) x

private theorem pairValue_right (i : Fin 4) (k : Fin 3) (x : Chart (i.succAbove k)) :
    pairValue i k (rightRestriction 57 i (i.succAbove k) x) = targetValue i k x := by
  obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (familyGrade 57)
    (CycleQ2SeedFamilyChart.coordinate_mem_grade 57 (i.succAbove k)) x
  obtain ⟨p, hp, rfl⟩ := ha
  have hp' : p.IsWeightedHomogeneous geometricWeight n := by simpa using hp
  change pairValue i k (rightRestriction 57 i (i.succAbove k)
      (CycleQ2SeedFamilyChart.homogeneousFraction 57 (i.succAbove k) n p hp')) =
    targetValue i k (CycleQ2SeedFamilyChart.homogeneousFraction 57 (i.succAbove k) n p hp')
  apply ((sourceValue_ratio_unit i k).pow n).mul_left_injective
  have h := congrArg (pairValue i k) (fraction_change 57 i (i.succAbove k) n p hp')
  rw [map_mul, map_pow, pairValue_left, pairValue_left] at h
  exact h.trans (fraction_change_specialized i k n p hp').symm

private theorem common_restrictions {A B C S : CommRingCat} {X : Scheme}
    (a : A ⟶ C) (b : B ⟶ C) (g : C ⟶ S) (u : A ⟶ S) (v : B ⟶ S)
    (hu : a ≫ g = u) (hv : b ≫ g = v)
    (x : Spec A ⟶ X) (y : Spec B ⟶ X) (h : Spec.map a ≫ x = Spec.map b ≫ y) :
    Spec.map u ≫ x = Spec.map v ≫ y := by
  subst u
  subst v
  simp only [Spec.map_comp, Category.assoc, h]

private theorem pairValue_away_square (i : Fin 4) (k : Fin 3) :
    Spec.map (CommRingCat.ofHom (targetValue i k)) ≫
        Proj.awayι (familyGrade 57) (familyCoordinate 57 (i.succAbove k).castSucc)
          (CycleQ2SeedFamilyChart.coordinate_mem_grade 57 (i.succAbove k)) (by decide) =
      Spec.map (CommRingCat.ofHom (sourceValue i k)) ≫
        Proj.awayι (familyGrade 57) (familyCoordinate 57 i.castSucc)
          (CycleQ2SeedFamilyChart.coordinate_mem_grade 57 i) (by decide) := by
  have hl : CommRingCat.ofHom (leftRestriction 57 i (i.succAbove k)) ≫
      CommRingCat.ofHom (pairValue i k) = CommRingCat.ofHom (sourceValue i k) :=
    CommRingCat.hom_ext (RingHom.ext (pairValue_left i k))
  have hr : CommRingCat.ofHom (rightRestriction 57 i (i.succAbove k)) ≫
      CommRingCat.ofHom (pairValue i k) = CommRingCat.ofHom (targetValue i k) :=
    CommRingCat.hom_ext (RingHom.ext (pairValue_right i k))
  exact common_restrictions _ _ _ _ _ hr hl _ _ (normalized_away_square 57 i (i.succAbove k)).symm

private theorem affine_fiber_eq {K S U V C D : CommRingCat} {X P : Scheme}
    (b : Spec K ⟶ P) (f : X ⟶ P) (u : Spec U ⟶ pullback b f) (v : Spec V ⟶ pullback b f)
    (s : U ⟶ S) (t : V ⟶ S) (uk : K ⟶ U) (vk : K ⟶ V) (a : C ⟶ U) (d : D ⟶ V)
    (x : Spec C ⟶ X) (y : Spec D ⟶ X)
    (hu : u ≫ pullback.fst b f = Spec.map uk) (hv : v ≫ pullback.fst b f = Spec.map vk)
    (hx : u ≫ pullback.snd b f = Spec.map a ≫ x) (hy : v ≫ pullback.snd b f = Spec.map d ≫ y)
    (hk : uk ≫ s = vk ≫ t) (hc : Spec.map (a ≫ s) ≫ x = Spec.map (d ≫ t) ≫ y) :
    Spec.map s ≫ u = Spec.map t ≫ v := by
  apply pullback.hom_ext
  · simp only [Category.assoc, hu, hv, ← Spec.map_comp, hk]
  · simpa only [Category.assoc, hx, hy, Spec.map_comp] using hc

/-- The weighted coordinate substitution in the residue calculation gives the
same morphism to the fixed threefold as the canonical localization on the
source chart. -/
theorem fixedTargetMap_over_threefold (i : Fin 4) (k : Fin 3) :
    Spec.map (CommRingCat.ofHom (fixedTargetMap i k).toRingHom) ≫ chartInclusion (i.succAbove k) =
      Spec.map (CommRingCat.ofHom (algebraMap (T i) (FixedOverlap i k))) ≫ chartInclusion i := by
  apply affine_fiber_eq incidenceParameter (familyToParameters 57)
    (chartInclusion (i.succAbove k)) (chartInclusion i)
    (CommRingCat.ofHom (fixedTargetMap i k).toRingHom)
    (CommRingCat.ofHom (algebraMap (T i) (FixedOverlap i k)))
    (CommRingCat.ofHom (algebraMap ℂ (T (i.succAbove k))))
    (CommRingCat.ofHom (algebraMap ℂ (T i))) (CommRingCat.ofHom (chartValue (i.succAbove k)))
    (CommRingCat.ofHom (chartValue i)) _ _
    (chartInclusion_overComplex (i.succAbove k)) (chartInclusion_overComplex i)
    (chartValue_toFamily (i.succAbove k)) (chartValue_toFamily i) _ (pairValue_away_square i k)
  exact CommRingCat.hom_ext (RingHom.ext (fun c => ((fixedTargetMap i k).commutes c).trans
    ((IsScalarTower.toAlgHom ℂ (T i) (FixedOverlap i k)).commutes c).symm))

end CycleQ2LiteralAmbientChartTransition

end

/-! The localization used in the residue transition is the scheme-theoretic
intersection of two of the four fixed affine charts.
-/

noncomputable section

namespace CycleQ2LiteralThreefoldOverlapAtlas

open CategoryTheory AlgebraicGeometry
open CycleQ2SeedProjectiveFamily CycleQ2LiteralAmbientSmooth CycleQ2LiteralAmbientCharts
  CycleQ2LiteralAmbientChartOverlap CycleQ2LiteralAbelJacobiContraction
  CycleQ2LiteralThreefoldResidueCoordinates CycleQ2LiteralThreefoldResidueChartMaps

attribute [local instance] sourceFixedAlgebra

private theorem overlap_image (i : Fin 4) (k : Fin 3) :
    chartInclusion i ''ᵁ (chartInclusion i ⁻¹ᵁ fixedOpen (i.succAbove k)) =
      fixedOpen i ⊓ fixedOpen (i.succAbove k) := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf]
  change ((fixedChart i).hom ≫ (fixedOpen i).ι).opensRange ⊓ _ = _
  rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Opens.opensRange_ι]

/-- The ordered localization is the actual intersection of the two opens on the threefold. -/
def overlapIso (i : Fin 4) (k : Fin 3) :
    Spec (CommRingCat.of (FixedOverlap i k)) ≅
      (fixedOpen i ⊓ fixedOpen (i.succAbove k)).toScheme :=
  (fixedOverlapChart i k).symm ≪≫
    (chartInclusion i).isoImage (chartInclusion i ⁻¹ᵁ fixedOpen (i.succAbove k)) ≪≫
    (IncidenceFiber 57).isoOfEq (overlap_image i k)

/-- Composing the overlap isomorphism with inclusion is induced by the
localization map in the source chart. -/
@[reassoc] theorem overlapIso_hom_ι (i : Fin 4) (k : Fin 3) :
    (overlapIso i k).hom ≫ (fixedOpen i ⊓ fixedOpen (i.succAbove k)).ι =
      Spec.map (CommRingCat.ofHom (algebraMap (T i) (FixedOverlap i k))) ≫ chartInclusion i := by
  simp only [overlapIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Scheme.isoOfEq_hom_ι,
    Scheme.Hom.isoImage_hom_ι]
  rw [← fixedOverlapChart_hom_toChart_assoc i k]
  simp only [Iso.inv_hom_id_assoc]
  rfl

/-- The source restriction, with codomain in the chart itself. -/
@[reassoc] theorem overlapIso_source (i : Fin 4) (k : Fin 3) :
    (overlapIso i k).hom ≫
      (IncidenceFiber 57).homOfLE (U := fixedOpen i ⊓ fixedOpen (i.succAbove k))
        (V := fixedOpen i) inf_le_left =
      Spec.map (CommRingCat.ofHom (algebraMap (T i) (FixedOverlap i k))) ≫ (fixedChart i).hom := by
  apply (cancel_mono (fixedOpen i).ι).mp
  simpa only [Category.assoc, Scheme.homOfLE_ι, chartInclusion] using overlapIso_hom_ι i k

/-- On the target chart the same intersection is induced by the weighted
coordinate change in its full coordinate ring. -/
@[reassoc] theorem overlapIso_hom_ι_target (i : Fin 4) (k : Fin 3) :
    (overlapIso i k).hom ≫ (fixedOpen i ⊓ fixedOpen (i.succAbove k)).ι =
      Spec.map (CommRingCat.ofHom (fixedTargetMap i k).toRingHom) ≫ chartInclusion (i.succAbove k) :=
  (overlapIso_hom_ι i k).trans
    (CycleQ2LiteralAmbientChartTransition.fixedTargetMap_over_threefold i k).symm

/-- The target restriction, with codomain in the chart itself. -/
@[reassoc] theorem overlapIso_target (i : Fin 4) (k : Fin 3) :
    (overlapIso i k).hom ≫
      (IncidenceFiber 57).homOfLE (U := fixedOpen i ⊓ fixedOpen (i.succAbove k))
        (V := fixedOpen (i.succAbove k)) inf_le_right =
      Spec.map (CommRingCat.ofHom (fixedTargetMap i k).toRingHom) ≫
        (fixedChart (i.succAbove k)).hom := by
  apply (cancel_mono (fixedOpen (i.succAbove k)).ι).mp
  simpa only [Category.assoc, Scheme.homOfLE_ι, chartInclusion] using overlapIso_hom_ι_target i k

end CycleQ2LiteralThreefoldOverlapAtlas
end

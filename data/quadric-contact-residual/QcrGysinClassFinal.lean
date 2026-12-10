import Proposal.QcrGysinClass
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-!
# Ambient normalized coordinates for the Pfaffian incidence class

The coordinate maps below retain both the projective coordinates and the Pfaffian
coefficient field, so their kernels describe the actual curve embeddings.

The coefficient and Jacobian refinements are actual affine opens of the ambient product,
and their incidence ideals have three explicit generators. The global incidence morphism
is a closed immersion. Affine opens covering its image can be combined with the finite
complement cover. Ambient differential bases, coverage by the Jacobian refinements,
and the Gysin class remain to be constructed.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open QcrSymbols QcrPfaffianFamily QcrCurveIncidence QcrCurveSmooth QcrGysinClass
open QcrPfaffianSeed
open HodgeComputer.CechDeRham
open scoped TensorProduct Matrix

namespace QcrGysinClassFinal

/-- The coordinate ring of the ambient affine product before imposing the sextic. -/
abbrev RelativeProjectionRing (a : Fin 2) :=
  PfaffianField ⊗[GenericField] projectionChartRing a

/-- Normalized polynomial coordinates, including all Pfaffian coefficients. -/
def normalizedPolynomialMap (a : Fin 2) :
    MvPolynomial (Fin 6) PfaffianField →ₐ[PfaffianField] RelativeProjectionRing a :=
  MvPolynomial.aeval (fun j ↦ 1 ⊗ₜ[GenericField] projectionChartCoordinate a j)

/-- Evaluation on the curve chart is also linear over the Pfaffian coefficient field. -/
def relativeCurveEval (a : Fin 2) :
    RelativeProjectionRing a →ₐ[PfaffianField] curveAffineRing a where
  toRingHom := (relativeProjectionChartEval a).toRingHom
  commutes' c := by
    change relativeProjectionChartEval a (c ⊗ₜ[GenericField] 1) =
      algebraMap PfaffianField (curveAffineRing a) c
    rw [relativeProjectionChartEval, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    rfl

theorem relativeCurveEval_normalizedPolynomialMap (a : Fin 2) :
    (relativeCurveEval a).comp (normalizedPolynomialMap a) = curveAffineQuotient a := by
  apply MvPolynomial.algHom_ext
  intro j
  change relativeCurveEval a (normalizedPolynomialMap a (MvPolynomial.X j)) = _
  rw [normalizedPolynomialMap, MvPolynomial.aeval_X]
  change relativeProjectionChartEval a (1 ⊗ₜ[GenericField] projectionChartCoordinate a j) = _
  rw [relativeProjectionChartEval, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  exact projectionChartEval_coordinate a j

/-- The equations pulled back from the actual curve-chart kernel are exactly its
normalized affine ideal, including the normalization equation. -/
theorem relativeCurveEval_ker_comap (a : Fin 2) :
    (RingHom.ker (relativeCurveEval a).toRingHom).comap
      (normalizedPolynomialMap a).toRingHom = curveAffineIdeal a := by
  calc
    _ = RingHom.ker ((relativeCurveEval a).comp (normalizedPolynomialMap a)).toRingHom :=
      RingHom.comap_ker _ _
    _ = curveAffineIdeal a := by
      rw [relativeCurveEval_normalizedPolynomialMap]
      exact Ideal.mk_ker

/-- Homogeneous evaluation permits a scaling factor in the target ring. -/
theorem eval₂_mul_of_isHomogeneous {R S : Type*} [CommRing R] [CommRing S]
    {p : MvPolynomial (Fin 6) R} {d : ℕ} (hp : p.IsHomogeneous d)
    (f : R →+* S) (c : S) (x : Fin 6 → S) :
    MvPolynomial.eval₂ f (fun j ↦ c * x j) p =
      c ^ d * MvPolynomial.eval₂ f x p := by
  simp only [MvPolynomial.eval₂_eq, Finset.mul_sum, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  congr! 1 with e he
  rw [hp.degree_eq_sum_deg_support he, mul_left_comm]

/-- Polynomial functions of the normalized projective coordinates. -/
def projectivePolynomialMap (a : Fin 2) :
    GenericSpatialPoly →ₐ[GenericField] projectionChartRing a :=
  MvPolynomial.aeval (projectionChartCoordinate a)

/-- The inverse of the normalization form in the ordinary localization. -/
def projectionFormInverse (a : Fin 2) :
    Localization.Away (projectionForms (R := GenericField) a) :=
  Localization.mk 1 ⟨projectionForms (R := GenericField) a, 1, pow_one _⟩

theorem projectionChartCoordinate_val (a : Fin 2) (j : Fin 6) :
    HomogeneousLocalization.val (projectionChartCoordinate a j) =
      projectionFormInverse a * algebraMap GenericSpatialPoly
        (Localization.Away (projectionForms (R := GenericField) a)) (MvPolynomial.X j) := by
  change Localization.mk (MvPolynomial.X j)
    (⟨projectionForms (R := GenericField) a ^ 1, 1, rfl⟩ :
      Submonoid.powers (projectionForms (R := GenericField) a)) = _
  rw [projectionFormInverse, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul]
  simp only [pow_one, one_mul, mul_one]

theorem projectivePolynomialMap_val (a : Fin 2) (p : GenericSpatialPoly) :
    HomogeneousLocalization.val (projectivePolynomialMap a p) =
      MvPolynomial.eval₂ (algebraMap GenericField
        (Localization.Away (projectionForms (R := GenericField) a)))
        (fun j ↦ projectionFormInverse a * algebraMap GenericSpatialPoly
          (Localization.Away (projectionForms (R := GenericField) a)) (MvPolynomial.X j)) p := by
  let valHom := QcrHypersurfaceResidue.ProjSecAway.valHom
    (QcrHypersurfaceResidue.projZeroEquiv GenericField 5)
    (projectionForms (R := GenericField) a)
  have h : valHom.comp (projectivePolynomialMap a).toRingHom =
      MvPolynomial.eval₂Hom (algebraMap GenericField
        (Localization.Away (projectionForms (R := GenericField) a)))
        (fun j ↦ projectionFormInverse a * algebraMap GenericSpatialPoly
          (Localization.Away (projectionForms (R := GenericField) a)) (MvPolynomial.X j)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change valHom (projectivePolynomialMap a (MvPolynomial.C c)) = _
      rw [projectivePolynomialMap, MvPolynomial.aeval_C, MvPolynomial.eval₂Hom_C]
      rfl
    · intro j
      change valHom (projectivePolynomialMap a (MvPolynomial.X j)) = _
      rw [projectivePolynomialMap, MvPolynomial.aeval_X, MvPolynomial.eval₂Hom_X']
      exact projectionChartCoordinate_val a j
  exact RingHom.congr_fun h p

/-- A homogeneous degree-`n` polynomial in the normalized coordinates is `p / ℓ_a^n`. -/
theorem projectivePolynomialMap_homogeneousFraction (a : Fin 2) (n : ℕ)
    (p : GenericSpatialPoly) (hp : p ∈ projectiveGrading (n • 1)) :
    projectivePolynomialMap a p = HomogeneousLocalization.Away.mk projectiveGrading
      (projectionForms_mem_grading a) n p hp := by
  have hp' : p.IsHomogeneous n := by
    change p.IsHomogeneous (n • 1) at hp
    simpa only [nsmul_eq_mul, mul_one, Nat.cast_id] using hp
  apply HomogeneousLocalization.val_injective
  rw [projectivePolynomialMap_val, eval₂_mul_of_isHomogeneous hp']
  have heval : MvPolynomial.eval₂Hom
      (algebraMap GenericField (Localization.Away (projectionForms (R := GenericField) a)))
      (fun j ↦ algebraMap GenericSpatialPoly
        (Localization.Away (projectionForms (R := GenericField) a)) (MvPolynomial.X j)) =
      algebraMap GenericSpatialPoly (Localization.Away (projectionForms (R := GenericField) a)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [MvPolynomial.eval₂Hom_C]
      rfl
    · intro j
      exact MvPolynomial.eval₂Hom_X' _ _ j
  change projectionFormInverse a ^ n *
    MvPolynomial.eval₂Hom _ _ p = _
  rw [heval]
  change projectionFormInverse a ^ n * algebraMap GenericSpatialPoly
    (Localization.Away (projectionForms (R := GenericField) a)) p =
      Localization.mk p (⟨projectionForms (R := GenericField) a ^ n, n, rfl⟩ :
        Submonoid.powers (projectionForms (R := GenericField) a))
  rw [projectionFormInverse, Localization.mk_pow, ← Localization.mk_one_eq_algebraMap,
    Localization.mk_mul]
  simp only [one_pow, one_mul, mul_one]
  congr 1

theorem projectivePolynomialMap_surjective (a : Fin 2) :
    Function.Surjective (projectivePolynomialMap a) := by
  intro z
  obtain ⟨n, p, hp, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective projectiveGrading (projectionForms_mem_grading a) z
  exact ⟨p, projectivePolynomialMap_homogeneousFraction a n p hp⟩

theorem projectivePolynomialMap_normalization (a : Fin 2) :
    projectivePolynomialMap a (projectionForms (R := GenericField) a) = 1 := by
  rw [projectivePolynomialMap_homogeneousFraction a 1 _ (projectionForms_mem_grading a)]
  apply HomogeneousLocalization.val_injective
  have h1 : HomogeneousLocalization.val (1 : projectionChartRing a) = 1 :=
    HomogeneousLocalization.val_one (𝒜 := projectiveGrading)
      (x := Submonoid.powers (projectionForms (R := GenericField) a))
  rw [h1]
  simpa only [HomogeneousLocalization.Away.val_mk, pow_one] using
    (Localization.mk_self (⟨projectionForms (R := GenericField) a, 1, pow_one _⟩ :
      Submonoid.powers (projectionForms (R := GenericField) a)))

theorem normalizedPolynomialMap_map (a : Fin 2) (p : GenericSpatialPoly) :
    normalizedPolynomialMap a (MvPolynomial.map genericToPfaffian p) =
      1 ⊗ₜ[GenericField] projectivePolynomialMap a p := by
  have h : ((normalizedPolynomialMap a).restrictScalars GenericField).comp
      (MvPolynomial.mapAlgHom (Algebra.ofId GenericField PfaffianField)) =
      (Algebra.TensorProduct.includeRight : projectionChartRing a →ₐ[GenericField]
        RelativeProjectionRing a).comp (projectivePolynomialMap a) := by
    apply MvPolynomial.algHom_ext
    intro j
    change normalizedPolynomialMap a
      (MvPolynomial.map (algebraMap GenericField PfaffianField) (MvPolynomial.X j)) =
        1 ⊗ₜ[GenericField] projectivePolynomialMap a (MvPolynomial.X j)
    rw [MvPolynomial.map_X, normalizedPolynomialMap, projectivePolynomialMap,
      MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  exact AlgHom.congr_fun h p

/-- The ambient product chart is generated by its six normalized coordinates over `L`. -/
theorem normalizedPolynomialMap_surjective (a : Fin 2) :
    Function.Surjective (normalizedPolynomialMap a) := by
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul c y =>
    obtain ⟨p, rfl⟩ := projectivePolynomialMap_surjective a y
    refine ⟨MvPolynomial.C c * MvPolynomial.map genericToPfaffian p, ?_⟩
    rw [map_mul, normalizedPolynomialMap_map, normalizedPolynomialMap, MvPolynomial.aeval_C]
    change (c ⊗ₜ[GenericField] 1) * (1 ⊗ₜ[GenericField] projectivePolynomialMap a p) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  | add x y hx hy =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    exact ⟨p + q, map_add _ _ _⟩

theorem normalizedPolynomialMap_normalization (a : Fin 2) :
    normalizedPolynomialMap a (projectionForms (R := PfaffianField) a) = 1 := by
  rw [← projectionForms_map a, normalizedPolynomialMap_map,
    projectivePolynomialMap_normalization]
  rfl

/-- The actual product-chart kernel is the image of the affine curve ideal. -/
theorem relativeCurveEval_ker_eq_map_affineIdeal (a : Fin 2) :
    RingHom.ker (relativeCurveEval a).toRingHom =
      (curveAffineIdeal a).map (normalizedPolynomialMap a).toRingHom := by
  exact (Ideal.map_comap_of_surjective _ (normalizedPolynomialMap_surjective a) _).symm.trans
    (congrArg (fun I : Ideal (MvPolynomial (Fin 6) PfaffianField) ↦
      I.map (normalizedPolynomialMap a).toRingHom) (relativeCurveEval_ker_comap a))

/-- Normalization is already imposed on the projective chart, so only the incidence
ideal remains in the kernel. -/
theorem relativeCurveEval_ker_eq_map_incidenceIdeal (a : Fin 2) :
    RingHom.ker (relativeCurveEval a).toRingHom =
      genericCurveIdeal.map (normalizedPolynomialMap a).toRingHom := by
  have h : (curveAffineIdeal a).map (normalizedPolynomialMap a).toRingHom =
      genericCurveIdeal.map (normalizedPolynomialMap a).toRingHom := by
    rw [curveAffineIdeal, Ideal.map_sup, Ideal.map_span, Set.image_singleton]
    change _ ⊔ Ideal.span {normalizedPolynomialMap a (projectionForms a - 1)} = _
    rw [map_sub, map_one, normalizedPolynomialMap_normalization, sub_self,
      Ideal.span_singleton_zero, sup_bot_eq]
  exact (relativeCurveEval_ker_eq_map_affineIdeal a).trans h

/-- The five Pfaffians and the quadric, expressed on the actual normalized product chart. -/
def normalizedCurveGenerators (a : Fin 2) : Fin 6 → RelativeProjectionRing a :=
  normalizedPolynomialMap a ∘ curveGenerators (familyB genericParameters) (familyQ genericParameters)

theorem relativeCurveEval_ker_eq_span (a : Fin 2) :
    RingHom.ker (relativeCurveEval a).toRingHom =
      Ideal.span (Set.range (normalizedCurveGenerators a)) := by
  rw [relativeCurveEval_ker_eq_map_incidenceIdeal]
  change (curveIdeal (familyB genericParameters) (familyQ genericParameters)).map _ = _
  rw [curveIdeal_eq_span_generators, Ideal.map_span, ← Set.range_comp]
  rfl

/-- A product chart commutes with imposing a closed equation in the second factor. -/
theorem productChart_isPullback {C : Type*} [Category C]
    {P X Y B A M T W : C}
    (sP : P ⟶ B) (sX : X ⟶ B) (sY : Y ⟶ B) (sA : A ⟶ B)
    (i : X ⟶ Y) (u : A ⟶ Y) (hX : i ≫ sY = sX) (hA : u ≫ sY = sA)
    (prP : M ⟶ P) (prX : M ⟶ X) (hM : IsPullback prP prX sP sX)
    (f : W ⟶ M) (g : W ⟶ A) (hW : IsPullback f g (prX ≫ i) u)
    (ρ : T ⟶ P) (π : T ⟶ A) (hT : IsPullback ρ π sP sA)
    (m : W ⟶ T) (hmP : m ≫ ρ = f ≫ prP) (hmA : m ≫ π = g) :
    IsPullback (f ≫ prX) m i (π ≫ u) := by
  have hw : (f ≫ prX) ≫ i = m ≫ (π ≫ u) := by
    rw [Category.assoc, hW.w, ← hmA, Category.assoc]
  refine { w := hw, isLimit' := ⟨?_⟩ }
  refine PullbackCone.isLimitAux' _ (fun s ↦ ?_)
  have hbase : (s.snd ≫ ρ) ≫ sP = s.fst ≫ sX := by
    calc
      _ = s.snd ≫ (π ≫ sA) := by rw [Category.assoc, hT.w]
      _ = (s.snd ≫ (π ≫ u)) ≫ sY := by rw [← hA]; simp only [Category.assoc]
      _ = (s.fst ≫ i) ≫ sY := congrArg (· ≫ sY) s.condition.symm
      _ = s.fst ≫ sX := by rw [Category.assoc, hX]
  let c := hM.lift (s.snd ≫ ρ) s.fst hbase
  have hchart : c ≫ (prX ≫ i) = (s.snd ≫ π) ≫ u := by
    rw [← Category.assoc, show c ≫ prX = s.fst from hM.lift_snd _ _ _]
    exact s.condition.trans (Category.assoc _ _ _).symm
  let l := hW.lift c (s.snd ≫ π) hchart
  have hlf : l ≫ f = c := hW.lift_fst _ _ _
  have hlg : l ≫ g = s.snd ≫ π := hW.lift_snd _ _ _
  have hlX : l ≫ (f ≫ prX) = s.fst := by
    rw [← Category.assoc, hlf]
    exact hM.lift_snd _ _ _
  have hlT : l ≫ m = s.snd := by
    apply hT.hom_ext
    · rw [Category.assoc, hmP, ← Category.assoc, hlf]
      exact hM.lift_fst _ _ _
    · rw [Category.assoc, hmA, hlg]
  refine ⟨l, hlX, hlT, ?_⟩
  intro m' hm'X hm'T
  change m' ≫ (f ≫ prX) = s.fst at hm'X
  change m' ≫ m = s.snd at hm'T
  apply hW.hom_ext
  · rw [hlf]
    apply hM.hom_ext
    · rw [Category.assoc, ← hmP, ← Category.assoc, hm'T]
      exact (hM.lift_fst _ _ _).symm
    · exact ((Category.assoc _ _ _).trans hm'X).trans (hM.lift_snd _ _ _).symm
  · rw [hlg, ← hmA, ← Category.assoc, hm'T]

/-- The actual ambient chart is a base change of the hypersurface closed immersion. -/
theorem ambientChartToRelative_isPullback (a : Fin 2) :
    IsPullback (pullback.fst (prX ≫ iX) (projectionChartι a) ≫ prX)
      (ambientChartToRelative a) iX
      (pullback.snd (affineStructure GenericField PfaffianField)
        (affineStructure GenericField (projectionChartRing a)) ≫ projectionChartι a) :=
  productChart_isPullback sP sX (QcrHypersurfaceResidue.sProjSpace GenericField 5)
    (affineStructure GenericField (projectionChartRing a)) iX (projectionChartι a) rfl
    (projectionChartι_comp_structure a) prP prX (IsPullback.of_hasPullback _ _)
    (pullback.fst (prX ≫ iX) (projectionChartι a))
    (pullback.snd (prX ≫ iX) (projectionChartι a)) (IsPullback.of_hasPullback _ _)
    (pullback.fst (affineStructure GenericField PfaffianField)
      (affineStructure GenericField (projectionChartRing a)))
    (pullback.snd (affineStructure GenericField PfaffianField)
      (affineStructure GenericField (projectionChartRing a))) (IsPullback.of_hasPullback _ _)
    (ambientChartToRelative a) (ambientChartToRelative_comp_fst a)
    (ambientChartToRelative_comp_snd a)

instance ambientChartToRelative_isClosedImmersion (a : Fin 2) :
    IsClosedImmersion (ambientChartToRelative a) :=
  MorphismProperty.of_isPullback (ambientChartToRelative_isPullback a) inferInstance

/-- The actual ambient chart maps to the spectrum of the normalized product ring. -/
def ambientChartToRelativeSpec (a : Fin 2) :
    ambientProjectionChart a ⟶ Spec (CommRingCat.of (RelativeProjectionRing a)) :=
  ambientChartToRelative a ≫
    (pullbackSpecIso GenericField PfaffianField (projectionChartRing a)).hom

instance ambientChartToRelativeSpec_isClosedImmersion (a : Fin 2) :
    IsClosedImmersion (ambientChartToRelativeSpec a) := by
  unfold ambientChartToRelativeSpec
  infer_instance

theorem curveIntoAmbientChart_comp_relativeSpec (a : Fin 2) :
    curveIntoAmbientChart a ≫ ambientChartToRelativeSpec a =
      Spec.map (CommRingCat.ofHom (relativeCurveEval a).toRingHom) := by
  unfold ambientChartToRelativeSpec
  rw [← Category.assoc, curveIntoAmbientChart_comp_relative, relativeCurveChart,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

/-- Ambient sections on the actual affine chart. -/
abbrev AmbientChartRing (a : Fin 2) := Γ(ambientProjectionChart a, ⊤)

/-- The quotient map from normalized product coordinates to actual ambient sections. -/
def relativeToAmbientSections (a : Fin 2) : RelativeProjectionRing a →+* AmbientChartRing a :=
  ((Scheme.ΓSpecIso (CommRingCat.of (RelativeProjectionRing a))).inv ≫
    (ambientChartToRelativeSpec a).appTop).hom

theorem relativeToAmbientSections_surjective (a : Fin 2) :
    Function.Surjective (relativeToAmbientSections a) :=
  (IsClosedImmersion.isAffine_surjective_of_isAffine (ambientChartToRelativeSpec a)).2.comp
    (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (CommRingCat.of (RelativeProjectionRing a))).inv).2

/-- Restriction of actual ambient sections to the affine curve quotient. -/
def ambientCurveSectionEval (a : Fin 2) : AmbientChartRing a →+* curveAffineRing a :=
  ((curveIntoAmbientChart a).appTop ≫
    (Scheme.ΓSpecIso (CommRingCat.of (curveAffineRing a))).hom).hom

theorem ambientCurveSectionEval_comp (a : Fin 2) :
    (ambientCurveSectionEval a).comp (relativeToAmbientSections a) =
      (relativeCurveEval a).toRingHom := by
  change (((Scheme.ΓSpecIso (CommRingCat.of (RelativeProjectionRing a))).inv ≫
    (ambientChartToRelativeSpec a).appTop) ≫
      ((curveIntoAmbientChart a).appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of (curveAffineRing a))).hom)).hom = _
  rw [Category.assoc, ← Category.assoc (ambientChartToRelativeSpec a).appTop,
    ← Scheme.Hom.comp_appTop, curveIntoAmbientChart_comp_relativeSpec,
    Scheme.ΓSpecIso_naturality, ← Category.assoc, Iso.inv_hom_id,
    Category.id_comp]
  rfl

/-- The actual six incidence equations on the ambient normalization chart. -/
def ambientCurveGenerators (a : Fin 2) : Fin 6 → AmbientChartRing a :=
  relativeToAmbientSections a ∘ normalizedCurveGenerators a

theorem ambientCurveSectionEval_ker_eq_span (a : Fin 2) :
    RingHom.ker (ambientCurveSectionEval a) =
      Ideal.span (Set.range (ambientCurveGenerators a)) := by
  have hk : (RingHom.ker (ambientCurveSectionEval a)).comap (relativeToAmbientSections a) =
      RingHom.ker (relativeCurveEval a).toRingHom := by
    rw [RingHom.comap_ker, ambientCurveSectionEval_comp]
  calc
    _ = ((RingHom.ker (ambientCurveSectionEval a)).comap
        (relativeToAmbientSections a)).map (relativeToAmbientSections a) :=
      (Ideal.map_comap_of_surjective _ (relativeToAmbientSections_surjective a) _).symm
    _ = (RingHom.ker (relativeCurveEval a).toRingHom).map
        (relativeToAmbientSections a) := congrArg (Ideal.map (relativeToAmbientSections a)) hk
    _ = _ := by
      rw [relativeCurveEval_ker_eq_span, Ideal.map_span, ← Set.range_comp]
      rfl

/-- The kernel of the actual curve-chart morphism has these six generators. -/
theorem curveIntoAmbientChart_appTop_ker_eq_span (a : Fin 2) :
    RingHom.ker (curveIntoAmbientChart a).appTop.hom =
      Ideal.span (Set.range (ambientCurveGenerators a)) := by
  have h : RingHom.ker (ambientCurveSectionEval a) =
      RingHom.ker (curveIntoAmbientChart a).appTop.hom :=
    RingHom.ker_comp_of_injective (curveIntoAmbientChart a).appTop.hom
      (ConcreteCategory.bijective_of_isIso
        (Scheme.ΓSpecIso (CommRingCat.of (curveAffineRing a))).hom).1
  exact h.symm.trans (ambientCurveSectionEval_ker_eq_span a)

theorem curveIntoAmbientChart_ker_eq_span (a : Fin 2) :
    (curveIntoAmbientChart a).ker.ideal
      ⟨⊤, isAffineOpen_top (ambientProjectionChart a)⟩ =
      Ideal.span (Set.range (ambientCurveGenerators a)) := by
  rw [Scheme.ker_of_isAffine]
  exact ((Scheme.IdealSheafData.equivOfIsAffine (X := ambientProjectionChart a)).apply_symm_apply
    (RingHom.ker (curveIntoAmbientChart a).appTop.hom)).trans
      (curveIntoAmbientChart_appTop_ker_eq_span a)

instance genericCurve_isNoetherian : AlgebraicGeometry.IsNoetherian genericCurveScheme := by
  apply (isNoetherian_iff_of_finite_affine_openCover (𝒰 := curveOpenCover)).mpr
  intro a
  exact isNoetherianRing_of_ringEquiv (curveAffineRing a)
    (Scheme.ΓSpecIso (CommRingCat.of (curveAffineRing a))).symm.commRingCatIsoToRingEquiv

/-- Transporting the global incidence ideal through its actual open pullback chart
gives the displayed six incidence generators. -/
theorem iC_ker_on_normalizationChart (a : Fin 2) :
    (iC.ker.ideal
      ⟨(pullback.fst (prX ≫ iX) (projectionChartι a)) ''ᵁ ⊤,
        (isAffineOpen_top (ambientProjectionChart a)).image_of_isOpenImmersion _⟩).comap
      ((pullback.fst (prX ≫ iX) (projectionChartι a)).appIso ⊤).inv.hom =
      Ideal.span (Set.range (ambientCurveGenerators a)) :=
  (Scheme.ker_ideal_of_isPullback_of_isOpenImmersion iC (curveIntoAmbientChart a)
    (genericCurveChart a) (pullback.fst (prX ≫ iX) (projectionChartι a))
    (curveIntoAmbientChart_isPullback a) ⟨⊤, isAffineOpen_top (ambientProjectionChart a)⟩).symm.trans
      (curveIntoAmbientChart_ker_eq_span a)

instance genericX_isReduced : AlgebraicGeometry.IsReduced X_K := by
  let I := QcrHypersurfaceBridge.hypersurfaceIdeal
  change AlgebraicGeometry.IsReduced I.subscheme
  have hcharts (U : (QcrHypersurfaceResidue.ProjSpace GenericField 5).affineOpens) :
      AlgebraicGeometry.IsReduced (Spec (CommRingCat.of
        (Γ(QcrHypersurfaceResidue.ProjSpace GenericField 5, U.1) ⧸ I.ideal U))) := by
    have hI : (I.ideal U).IsRadical := by
      change ((Scheme.IdealSheafData.vanishingIdeal
        QcrHypersurfaceBridge.hypersurfaceClosed).ideal U).IsRadical
      rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
      exact PrimeSpectrum.isRadical_vanishingIdeal _
    have : _root_.IsReduced
        (Γ(QcrHypersurfaceResidue.ProjSpace GenericField 5, U.1) ⧸ I.ideal U) :=
      (Ideal.isRadical_iff_quotient_reduced _).mp hI
    infer_instance
  exact @AlgebraicGeometry.IsReduced.of_openCover _ I.subschemeCover.openCover hcharts

/-- The normalized sextic is the ordinary function defining the hypersurface
complement on the projective normalization chart. -/
theorem projectionChartι_preimage_sextic (a : Fin 2) :
    projectionChartι a ⁻¹ᵁ QcrHypersurfaceBridge.complementOpen =
      PrimeSpectrum.basicOpen (projectivePolynomialMap a genericF) := by
  unfold QcrHypersurfaceBridge.complementOpen QcrHypersurfaceResidue.projOpenH
  rw [Proj.awayι_preimage_basicOpen projectiveGrading (projectionForms_mem_grading a)
    Nat.zero_lt_one QcrGriffithsBridge.Euler.genericF_homogeneous (by decide : 0 < 6)]
  congr 1
  apply HomogeneousLocalization.val_injective
  rw [projectivePolynomialMap_homogeneousFraction a 6 _
    QcrGriffithsBridge.Euler.genericF_homogeneous]
  simp only [HomogeneousLocalization.Away.isLocalizationElem,
    HomogeneousLocalization.Away.val_mk, pow_one]
  rfl

theorem iX_preimage_complementOpen : iX ⁻¹ᵁ QcrHypersurfaceBridge.complementOpen = ⊥ := by
  apply bot_unique
  intro x hx
  exact (QcrHypersurfaceBridge.range_iX.le ⟨x, rfl⟩) hx

/-- The projective chart inclusion with its normalized coordinate-ring presentation. -/
def projectionChartMap (a : Fin 2) : Spec (CommRingCat.of (projectionChartRing a)) ⟶
    QcrHypersurfaceResidue.ProjSpace GenericField 5 := projectionChartι a

instance projectionChartMap_isOpenImmersion (a : Fin 2) :
    IsOpenImmersion (projectionChartMap a) :=
  inferInstanceAs (IsOpenImmersion (projectionChartι a))

/-- The hypersurface normalization chart over `K`. -/
abbrev HypersurfaceProjectionChart (a : Fin 2) : Scheme.{0} :=
  pullback iX (projectionChartMap a)

instance hypersurfaceProjectionChart_isReduced (a : Fin 2) :
    AlgebraicGeometry.IsReduced (HypersurfaceProjectionChart a) :=
  isReduced_of_isOpenImmersion (pullback.fst iX (projectionChartMap a))

/-- The projective chart ring maps to the sections on the actual hypersurface chart. -/
def hypersurfaceChartSections (a : Fin 2) :
    projectionChartRing a →+* Γ(HypersurfaceProjectionChart a, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of (projectionChartRing a))).inv ≫
    (pullback.snd iX (projectionChartMap a)).appTop).hom

theorem hypersurfaceChartSections_sextic_eq_zero (a : Fin 2) :
    hypersurfaceChartSections a (projectivePolynomialMap a genericF) = 0 := by
  apply eq_zero_of_basicOpen_eq_bot
  change (HypersurfaceProjectionChart a).basicOpen
    ((pullback.snd iX (projectionChartMap a)).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of (projectionChartRing a))).inv
        (projectivePolynomialMap a genericF))) = ⊥
  have hOpen : projectionChartMap a ⁻¹ᵁ QcrHypersurfaceBridge.complementOpen =
      PrimeSpectrum.basicOpen (projectivePolynomialMap a genericF) :=
    projectionChartι_preimage_sextic a
  rw [← Scheme.preimage_basicOpen_top, basicOpen_eq_of_affine,
    ← hOpen, ← Scheme.Hom.comp_preimage,
    ← pullback.condition, Scheme.Hom.comp_preimage, iX_preimage_complementOpen,
    Scheme.Hom.preimage_bot]

/-- The projective-coordinate projection of the actual ambient normalization chart. -/
def ambientChartToProjectiveSpec (a : Fin 2) :
    ambientProjectionChart a ⟶ Spec (CommRingCat.of (projectionChartRing a)) :=
  pullback.snd (prX ≫ iX) (projectionChartι a)

/-- Projective chart functions pulled back to the ambient chart. -/
def projectiveToAmbientSections (a : Fin 2) : projectionChartRing a →+* AmbientChartRing a :=
  ((Scheme.ΓSpecIso (CommRingCat.of (projectionChartRing a))).inv ≫
    (ambientChartToProjectiveSpec a).appTop).hom

theorem ambientChartToRelativeSpec_comp_includeRight (a : Fin 2) :
    ambientChartToRelativeSpec a ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : projectionChartRing a →ₐ[GenericField]
        RelativeProjectionRing a).toRingHom) = ambientChartToProjectiveSpec a := by
  have h : (pullbackSpecIso GenericField PfaffianField (projectionChartRing a)).hom ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
        projectionChartRing a →ₐ[GenericField] RelativeProjectionRing a).toRingHom) =
      pullback.snd (affineStructure GenericField PfaffianField)
        (affineStructure GenericField (projectionChartRing a)) := by
    apply (cancel_epi
      (pullbackSpecIso GenericField PfaffianField (projectionChartRing a)).inv).mp
    rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp, pullbackSpecIso_inv_snd]
    rfl
  exact (Category.assoc _ _ _).trans
    ((congrArg (ambientChartToRelative a ≫ ·) h).trans (ambientChartToRelative_comp_snd a))

theorem relativeToAmbientSections_includeRight (a : Fin 2) :
    (relativeToAmbientSections a).comp (Algebra.TensorProduct.includeRight :
      projectionChartRing a →ₐ[GenericField] RelativeProjectionRing a).toRingHom =
        projectiveToAmbientSections a := by
  change (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : projectionChartRing a →ₐ[GenericField]
    RelativeProjectionRing a).toRingHom ≫
      ((Scheme.ΓSpecIso (CommRingCat.of (RelativeProjectionRing a))).inv ≫
        (ambientChartToRelativeSpec a).appTop)).hom = _
  rw [← Category.assoc, Scheme.ΓSpecIso_inv_naturality, Category.assoc,
    ← Scheme.Hom.comp_appTop, ambientChartToRelativeSpec_comp_includeRight]
  rfl

/-- The actual ambient chart maps to the corresponding hypersurface chart. -/
def ambientChartToHypersurfaceChart (a : Fin 2) :
    ambientProjectionChart a ⟶ HypersurfaceProjectionChart a :=
  pullback.lift (pullback.fst (prX ≫ iX) (projectionChartι a) ≫ prX)
    (ambientChartToProjectiveSpec a)
    ((Category.assoc _ _ _).trans pullback.condition)

theorem ambientChartToHypersurfaceChart_comp_snd (a : Fin 2) :
    ambientChartToHypersurfaceChart a ≫ pullback.snd iX (projectionChartMap a) =
      ambientChartToProjectiveSpec a := pullback.lift_snd _ _ _

theorem projectiveToAmbientSections_sextic_eq_zero (a : Fin 2) :
    projectiveToAmbientSections a (projectivePolynomialMap a genericF) = 0 := by
  have h : ((ambientChartToHypersurfaceChart a).appTop.hom).comp (hypersurfaceChartSections a) =
      projectiveToAmbientSections a := by
    change (((Scheme.ΓSpecIso (CommRingCat.of (projectionChartRing a))).inv ≫
      (pullback.snd iX (projectionChartMap a)).appTop) ≫
        (ambientChartToHypersurfaceChart a).appTop).hom = _
    rw [Category.assoc, ← Scheme.Hom.comp_appTop, ambientChartToHypersurfaceChart_comp_snd]
    rfl
  exact (RingHom.congr_fun h (projectivePolynomialMap a genericF)).symm.trans
    ((congrArg (ambientChartToHypersurfaceChart a).appTop.hom
      (hypersurfaceChartSections_sextic_eq_zero a)).trans (map_zero _))

/-- Evaluation of the six affine polynomial coordinates in actual ambient sections. -/
def ambientPolynomialMap (a : Fin 2) :
    MvPolynomial (Fin 6) PfaffianField →+* AmbientChartRing a :=
  (relativeToAmbientSections a).comp (normalizedPolynomialMap a).toRingHom

theorem ambientPolynomialMap_sextic_eq_zero (a : Fin 2) :
    ambientPolynomialMap a pfaffianGenericF = 0 := by
  change relativeToAmbientSections a (normalizedPolynomialMap a
    (MvPolynomial.map genericToPfaffian genericF)) = 0
  rw [normalizedPolynomialMap_map]
  exact (RingHom.congr_fun (relativeToAmbientSections_includeRight a)
    (projectivePolynomialMap a genericF)).trans (projectiveToAmbientSections_sextic_eq_zero a)

theorem ambientCurveSectionEval_ker_eq_map_incidenceIdeal (a : Fin 2) :
    RingHom.ker (ambientCurveSectionEval a) = genericCurveIdeal.map (ambientPolynomialMap a) := by
  rw [ambientCurveSectionEval_ker_eq_span]
  change _ = (curveIdeal (familyB genericParameters) (familyQ genericParameters)).map _
  rw [curveIdeal_eq_span_generators, Ideal.map_span, ← Set.range_comp]
  rfl

/-- A coefficient in the four-generator hypersurface relation, before localization. -/
def refinementCoefficientPolynomial (i j : Fin 5) (r : Fin 6) :
    MvPolynomial (Fin 6) PfaffianField :=
  pivotCurveCoefficients (familyB genericParameters)
    (fun k ↦ -familyM genericParameters (Fin.castSucc k) 5)
    (MvPolynomial.C (genericParameters 0) ^ 2 * qmMap (genericParameters 41) *
      polyR (paramR genericParameters)) i j r

/-- An actual ambient section defining a pivot-and-coefficient refinement open. -/
def ambientRefinementDenominator (a : Fin 2) (i j : Fin 5) (r : Fin 6) : AmbientChartRing a :=
  ambientPolynomialMap a
    (familyB genericParameters i j * refinementCoefficientPolynomial i j r)

/-- The coordinate ring of a principal refinement of the actual ambient chart. -/
abbrev AmbientRefinementRing (a : Fin 2) (i j : Fin 5) (r : Fin 6) :=
  Localization.Away (ambientRefinementDenominator a i j r)

def ambientRefinementPolynomialMap (a : Fin 2) (i j : Fin 5) (r : Fin 6) :
    MvPolynomial (Fin 6) PfaffianField →+* AmbientRefinementRing a i j r :=
  (algebraMap (AmbientChartRing a) (AmbientRefinementRing a i j r)).comp (ambientPolynomialMap a)

theorem refinementCoefficientPolynomial_map {S : Type*} [CommRing S]
    (f : MvPolynomial (Fin 6) PfaffianField →+* S) (i j : Fin 5) (r : Fin 6) :
    f (refinementCoefficientPolynomial i j r) =
      pivotCurveCoefficients ((familyB genericParameters).map f)
        (familyHypersurfaceCoefficients f genericParameters)
        (familyQuadricCoefficient f genericParameters) i j r := by
  refine Fin.lastCases ?_ (fun k ↦ ?_) r
  · simp only [refinementCoefficientPolynomial, pivotCurveCoefficients, Fin.snoc_last,
      Matrix.map_apply, familyQuadricCoefficient, map_mul]
  · simp [refinementCoefficientPolynomial, pivotCurveCoefficients, pivotCoefficient,
      familyHypersurfaceCoefficients]

theorem ambientRefinement_pivot_isUnit (a : Fin 2) (i j : Fin 5) (r : Fin 6) :
    IsUnit (ambientRefinementPolynomialMap a i j r (familyB genericParameters i j)) := by
  have h := IsLocalization.Away.algebraMap_isUnit (ambientRefinementDenominator a i j r)
    (S := AmbientRefinementRing a i j r)
  change IsUnit (ambientRefinementPolynomialMap a i j r
    (familyB genericParameters i j * refinementCoefficientPolynomial i j r)) at h
  rw [map_mul] at h
  exact isUnit_of_mul_isUnit_left h

theorem ambientRefinement_coefficient_isUnit (a : Fin 2) (i j : Fin 5) (r : Fin 6) :
    IsUnit (pivotCurveCoefficients
      ((familyB genericParameters).map (ambientRefinementPolynomialMap a i j r))
      (familyHypersurfaceCoefficients (ambientRefinementPolynomialMap a i j r) genericParameters)
      (familyQuadricCoefficient (ambientRefinementPolynomialMap a i j r) genericParameters) i j r) := by
  rw [← refinementCoefficientPolynomial_map]
  have h := IsLocalization.Away.algebraMap_isUnit (ambientRefinementDenominator a i j r)
    (S := AmbientRefinementRing a i j r)
  change IsUnit (ambientRefinementPolynomialMap a i j r
    (familyB genericParameters i j * refinementCoefficientPolynomial i j r)) at h
  rw [map_mul] at h
  exact isUnit_of_mul_isUnit_right h

/-- Three explicit generators on the actual localized ambient coordinate ring. -/
def ambientRefinementGenerators (a : Fin 2) (i j : Fin 5) (hij : i ≠ j) (r : Fin 6)
    (hr : r ∈ pivotCurveIndices i j) : Fin 3 → AmbientRefinementRing a i j r :=
  curveGenerators ((familyB genericParameters).map (ambientRefinementPolynomialMap a i j r))
    (ambientRefinementPolynomialMap a i j r (familyQ genericParameters)) ∘
      threeEquationIndex i j hij r hr

/-- On each actual ambient coefficient refinement the curve ideal has the displayed
three generators. This identifies the ideal; differential-coordinate purity is separate. -/
theorem ambientRefinement_curveIdeal_eq_span (a : Fin 2) (i j : Fin 5) (hij : i ≠ j)
    (r : Fin 6) (hr : r ∈ pivotCurveIndices i j) :
    (RingHom.ker (ambientCurveSectionEval a)).map
      (algebraMap (AmbientChartRing a) (AmbientRefinementRing a i j r)) =
        Ideal.span (Set.range (ambientRefinementGenerators a i j hij r hr)) := by
  rw [ambientCurveSectionEval_ker_eq_map_incidenceIdeal, Ideal.map_map]
  change Ideal.map (ambientRefinementPolynomialMap a i j r) (incidenceIdeal genericParameters) = _
  rw [ambientRefinementGenerators, Set.range_comp, range_threeEquationIndex]
  apply family_three_equations _ genericParameters _ i j
    (ambientRefinement_pivot_isUnit a i j r) r hr (ambientRefinement_coefficient_isUnit a i j r)
  change algebraMap (AmbientChartRing a) (AmbientRefinementRing a i j r)
    (ambientPolynomialMap a (phiMap (genericParameters 0) (paramN genericParameters)
      (paramR genericParameters) (genericParameters 41))) = 0
  rw [← generic_incidence_equation, ambientPolynomialMap_sextic_eq_zero, map_zero]

/-- The principal refinement, as an actual open immersion into the ambient normalization chart. -/
def ambientRefinementToNormalization (a : Fin 2) (i j : Fin 5) (r : Fin 6) :
    Spec (CommRingCat.of (AmbientRefinementRing a i j r)) ⟶ ambientProjectionChart a :=
  Spec.map (CommRingCat.ofHom
    (algebraMap (AmbientChartRing a) (AmbientRefinementRing a i j r))) ≫
      (Scheme.isoSpec (ambientProjectionChart a)).inv

instance ambientRefinementToNormalization_isOpenImmersion
    (a : Fin 2) (i j : Fin 5) (r : Fin 6) :
    IsOpenImmersion (ambientRefinementToNormalization a i j r) := by
  have h := IsOpenImmersion.of_isLocalization (R := AmbientChartRing a)
    (S := AmbientRefinementRing a i j r) (ambientRefinementDenominator a i j r)
  exact @IsOpenImmersion.comp _ _ _ _ _ h inferInstance

/-- The actual principal coefficient-refinement chart of the ambient product. -/
def ambientRefinementChart (a : Fin 2) (i j : Fin 5) (r : Fin 6) :
    Spec (CommRingCat.of (AmbientRefinementRing a i j r)) ⟶ ambientXL :=
  ambientRefinementToNormalization a i j r ≫
    pullback.fst (prX ≫ iX) (projectionChartι a)

instance ambientRefinementChart_isOpenImmersion (a : Fin 2) (i j : Fin 5) (r : Fin 6) :
    IsOpenImmersion (ambientRefinementChart a i j r) := by
  unfold ambientRefinementChart
  infer_instance

def ambientRefinementOpen (a : Fin 2) (i j : Fin 5) (r : Fin 6) : ambientXL.Opens :=
  (ambientRefinementChart a i j r).opensRange

theorem ambientRefinementOpen_isAffine (a : Fin 2) (i j : Fin 5) (r : Fin 6) :
    IsAffineOpen (ambientRefinementOpen a i j r) :=
  isAffineOpen_opensRange (ambientRefinementChart a i j r)

section JacobianRefinements

/-- Polynomial lifts of the three generators on a coefficient refinement. -/
def refinementPolynomialGenerators (i j : Fin 5) (hij : i ≠ j) (r : Fin 6)
    (hr : r ∈ pivotCurveIndices i j) : Fin 3 → MvPolynomial (Fin 6) PfaffianField :=
  curveGenerators (familyB genericParameters) (familyQ genericParameters) ∘
    threeEquationIndex i j hij r hr

theorem refinementPolynomialGenerators_map (a : Fin 2) (i j : Fin 5) (hij : i ≠ j)
    (r : Fin 6) (hr : r ∈ pivotCurveIndices i j) (k : Fin 3) :
    ambientRefinementPolynomialMap a i j r (refinementPolynomialGenerators i j hij r hr k) =
      ambientRefinementGenerators a i j hij r hr k :=
  map_curveGenerators _ _ _ _

/-- Before dehomogenization there are five equations: the sextic, normalization,
and the three incidence equations. -/
def ambientJacobianEquations (a : Fin 2) (i j : Fin 5) (hij : i ≠ j) (r : Fin 6)
    (hr : r ∈ pivotCurveIndices i j) : Fin 5 → MvPolynomial (Fin 6) PfaffianField :=
  Fin.cons pfaffianGenericF
    (Fin.cons (projectionForms a - 1) (refinementPolynomialGenerators i j hij r hr))

/-- The square minor omitting the free homogeneous coordinate. -/
def ambientJacobianMatrix (a : Fin 2) (i j : Fin 5) (hij : i ≠ j) (r : Fin 6)
    (hr : r ∈ pivotCurveIndices i j) (v : Fin 6) :
    Matrix (Fin 5) (Fin 5) (AmbientRefinementRing a i j r) :=
  Matrix.of fun k l ↦ ambientRefinementPolynomialMap a i j r
    (MvPolynomial.pderiv (v.succAbove l) (ambientJacobianEquations a i j hij r hr k))

abbrev SmoothAmbientRefinementRing (a : Fin 2) (i j : Fin 5) (hij : i ≠ j) (r : Fin 6)
    (hr : r ∈ pivotCurveIndices i j) (v : Fin 6) :=
  Localization.Away (ambientJacobianMatrix a i j hij r hr v).det

/-- The three incidence functions after inverting the actual ambient Jacobian minor. -/
def smoothAmbientGenerators (a : Fin 2) (i j : Fin 5) (hij : i ≠ j) (r : Fin 6)
    (hr : r ∈ pivotCurveIndices i j) (v : Fin 6) :
    Fin 3 → SmoothAmbientRefinementRing a i j hij r hr v :=
  algebraMap (AmbientRefinementRing a i j r) (SmoothAmbientRefinementRing a i j hij r hr v) ∘
    ambientRefinementGenerators a i j hij r hr

theorem smoothAmbientJacobian_isUnit (a : Fin 2) (i j : Fin 5) (hij : i ≠ j)
    (r : Fin 6) (hr : r ∈ pivotCurveIndices i j) (v : Fin 6) :
    IsUnit ((ambientJacobianMatrix a i j hij r hr v).map
      (algebraMap (AmbientRefinementRing a i j r)
        (SmoothAmbientRefinementRing a i j hij r hr v))).det := by
  change IsUnit ((algebraMap (AmbientRefinementRing a i j r)
    (SmoothAmbientRefinementRing a i j hij r hr v)).mapMatrix
      (ambientJacobianMatrix a i j hij r hr v)).det
  rw [← RingHom.map_det]
  exact IsLocalization.Away.algebraMap_isUnit _

/-- Jacobian localization preserves the exact three-generator incidence ideal. -/
theorem smoothAmbient_curveIdeal_eq_span (a : Fin 2) (i j : Fin 5) (hij : i ≠ j)
    (r : Fin 6) (hr : r ∈ pivotCurveIndices i j) (v : Fin 6) :
    ((RingHom.ker (ambientCurveSectionEval a)).map
      (algebraMap (AmbientChartRing a) (AmbientRefinementRing a i j r))).map
        (algebraMap (AmbientRefinementRing a i j r)
          (SmoothAmbientRefinementRing a i j hij r hr v)) =
      Ideal.span (Set.range (smoothAmbientGenerators a i j hij r hr v)) := by
  rw [ambientRefinement_curveIdeal_eq_span a i j hij r hr, Ideal.map_span, ← Set.range_comp]
  rfl

/-- The Jacobian-refined affine chart inside the actual ambient product. -/
def smoothAmbientChart (a : Fin 2) (i j : Fin 5) (hij : i ≠ j) (r : Fin 6)
    (hr : r ∈ pivotCurveIndices i j) (v : Fin 6) :
    Spec (CommRingCat.of (SmoothAmbientRefinementRing a i j hij r hr v)) ⟶ ambientXL :=
  Spec.map (CommRingCat.ofHom
    (algebraMap (AmbientRefinementRing a i j r) (SmoothAmbientRefinementRing a i j hij r hr v))) ≫
      ambientRefinementChart a i j r

instance smoothAmbientChart_isOpenImmersion (a : Fin 2) (i j : Fin 5) (hij : i ≠ j)
    (r : Fin 6) (hr : r ∈ pivotCurveIndices i j) (v : Fin 6) :
    IsOpenImmersion (smoothAmbientChart a i j hij r hr v) := by
  have h := IsOpenImmersion.of_isLocalization (R := AmbientRefinementRing a i j r)
    (S := SmoothAmbientRefinementRing a i j hij r hr v) (ambientJacobianMatrix a i j hij r hr v).det
  exact @IsOpenImmersion.comp _ _ _ _ _ h inferInstance

def smoothAmbientOpen (a : Fin 2) (i j : Fin 5) (hij : i ≠ j) (r : Fin 6)
    (hr : r ∈ pivotCurveIndices i j) (v : Fin 6) : ambientXL.Opens :=
  (smoothAmbientChart a i j hij r hr v).opensRange

theorem smoothAmbientOpen_isAffine (a : Fin 2) (i j : Fin 5) (hij : i ≠ j)
    (r : Fin 6) (hr : r ∈ pivotCurveIndices i j) (v : Fin 6) :
    IsAffineOpen (smoothAmbientOpen a i j hij r hr v) :=
  isAffineOpen_opensRange (smoothAmbientChart a i j hij r hr v)

end JacobianRefinements

section QuotientCotangentBasis

/-- Quotienting by a differential coordinate removes exactly its basis vector. -/
theorem exists_kaehlerBasis_quotient_coordinate
    {K A : Type*} [CommRing K] [CommRing A] [Algebra K A] {n : ℕ} (t : A)
    (b : Module.Basis (Fin (n + 1)) A (KaehlerDifferential K A))
    (hb : b 0 = KaehlerDifferential.D K A t) :
    ∃ c : Module.Basis (Fin n) (A ⧸ Ideal.span {t})
        (KaehlerDifferential K (A ⧸ Ideal.span {t})),
      ∀ i, c i = KaehlerDifferential.map K K A (A ⧸ Ideal.span {t}) (b i.succ) := by
  classical
  let I : Ideal A := Ideal.span {t}
  let B := A ⧸ I
  let π : A →ₐ[K] B := Ideal.Quotient.mkₐ K I
  let φ := KaehlerDifferential.map K K A B
  let v : Fin n → KaehlerDifferential K B := fun i ↦ φ (b i.succ)
  let δ (i : Fin n) : Derivation K A A :=
    (b.coord i.succ).compDer (KaehlerDifferential.D K A)
  have hδt (i : Fin n) : δ i t = 0 := by
    change b.repr (KaehlerDifferential.D K A t) i.succ = 0
    rw [← hb, Module.Basis.repr_self, Finsupp.single_apply]
    exact ite_eq_right (fun h ↦ Fin.succ_ne_zero i h.symm)
  have hstable (i : Fin n) (a : A) (ha : a ∈ I) : δ i a ∈ I := by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [(δ i).leibniz, hδt, smul_zero, zero_add, smul_eq_mul]
    exact I.mul_mem_right _ (Ideal.subset_span (Set.mem_singleton t))
  have hd (i : Fin n) (a : A) (ha : π a = 0) : π (δ i a) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hstable i a (Ideal.Quotient.eq_zero_iff_mem.mp ha))
  let δB (i : Fin n) : Derivation K B B :=
    Derivation.liftOfSurjective (f := π) Ideal.Quotient.mk_surjective (hd i)
  let ψ (i : Fin n) := (δB i).liftKaehlerDifferential
  have hcomp (i : Fin n) : (ψ i).restrictScalars A ∘ₗ φ =
      (Algebra.linearMap A B).comp (b.coord i.succ) := by
    apply (KaehlerDifferential.linearMapEquivDerivation K A (M := B)).injective
    ext a
    change ψ i (φ (KaehlerDifferential.D K A a)) = π (δ i a)
    rw [KaehlerDifferential.map_D, Derivation.liftKaehlerDifferential_comp_D]
    exact Derivation.liftOfSurjective_apply (f := π) Ideal.Quotient.mk_surjective (hd i) a
  have hdual (i j : Fin n) : ψ i (v j) = if i = j then 1 else 0 := by
    have h := LinearMap.congr_fun (hcomp i) (b j.succ)
    change ψ i (v j) = π (b.repr (b j.succ) i.succ) at h
    simpa only [Module.Basis.repr_self, Finsupp.single_apply, Fin.succ_inj,
      apply_ite, map_one, map_zero, eq_comm] using h
  have hlin : LinearIndependent B v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h := congrArg (ψ i) hc
    simpa only [map_sum, map_smul, map_zero, hdual, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] using h
  have hπt : algebraMap A B t = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton t))
  have hspan : ⊤ ≤ Submodule.span B (Set.range v) := by
    let T := Submodule.span B (Set.range v)
    have hgen (i : Fin (n + 1)) : φ (b i) ∈ T := by
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · rw [hb, KaehlerDifferential.map_D, hπt, map_zero]
        exact T.zero_mem
      · exact Submodule.subset_span ⟨j, rfl⟩
    rw [← KaehlerDifferential.span_range_derivation K B]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change KaehlerDifferential.D K B (algebraMap A B a) ∈ T
    rw [← KaehlerDifferential.map_D K K A B, ← b.sum_repr (KaehlerDifferential.D K A a), map_sum]
    simp only [map_smul]
    exact T.sum_mem (fun i _ ↦ (T.restrictScalars A).smul_mem _ (hgen i))
  exact ⟨Module.Basis.mk hlin hspan, fun i ↦ Module.Basis.mk_apply hlin hspan i⟩

end QuotientCotangentBasis

/-- On either normalization chart the actual image is already closed. -/
theorem normalization_preimage_closure_range (a : Fin 2) :
    (pullback.fst (prX ≫ iX) (projectionChartι a)) ⁻¹' closure (Set.range iC) =
      (pullback.fst (prX ≫ iX) (projectionChartι a)) ⁻¹' Set.range iC := by
  let f := pullback.fst (prX ≫ iX) (projectionChartι a)
  have hclosed : IsClosed (f ⁻¹' Set.range iC) := by
    rw [← Scheme.Pullback.range_snd iC f]
    exact (pullback.snd iC f).isClosedEmbedding.isClosed_range
  exact (f.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage
    f.continuous (Set.range iC)).trans hclosed.closure_eq

/-- The point-lifting step in the cover argument is valid on the normalization opens. -/
theorem exists_curvePoint_of_not_mem_UC_of_mem_normalization
    (a : Fin 2) (x : ambientXL) (hx : x ∉ U_C) (ha : x ∈ ambientProjectionOpen a) :
    ∃ y : genericCurveScheme, iC y = x := by
  have hrange : (pullback.fst (prX ≫ iX) (projectionChartι a)).opensRange =
      ambientProjectionOpen a := by
    rw [Scheme.Hom.opensRange_pullbackFst, Proj.opensRange_awayι]
    rfl
  obtain ⟨z, hz⟩ := hrange.symm ▸ ha
  have hs : x ∈ closure (Set.range iC) := by
    rw [← iC_support_eq_closure_range]
    exact Classical.not_not.mp (fun h ↦ hx ((mem_U_C_iff x).mpr h))
  have hz' : z ∈ (pullback.fst (prX ≫ iX) (projectionChartι a)) ⁻¹'
      closure (Set.range iC) := by
    change (pullback.fst (prX ≫ iX) (projectionChartι a)) z ∈ closure (Set.range iC)
    exact hz.symm ▸ hs
  rw [normalization_preimage_closure_range] at hz'
  obtain ⟨y, hy⟩ := hz'
  exact ⟨y, hy.trans hz⟩

/-- The complement used for supported cohomology detects the closure of the image. -/
theorem not_mem_UC_iff_mem_closure_range (x : ambientXL) :
    x ∉ U_C ↔ x ∈ closure (Set.range iC) := by
  rw [← iC_support_eq_closure_range]
  exact (not_congr (mem_U_C_iff x)).trans not_not

/-- The unrestricted point-lifting premise for the proposed cover is exactly
closedness of the incidence image. -/
theorem pointLifting_iff_isClosed_range :
    (∀ x : ambientXL, x ∉ U_C → ∃ y : genericCurveScheme, iC y = x) ↔
      IsClosed (Set.range iC) := by
  constructor
  · intro h
    have hc : closure (Set.range iC) = Set.range iC :=
      Set.Subset.antisymm (fun x hx ↦ h x ((not_mem_UC_iff_mem_closure_range x).mpr hx))
        subset_closure
    exact hc ▸ isClosed_closure
  · intro h x hx
    have hmem := (not_mem_UC_iff_mem_closure_range x).mp hx
    rw [h.closure_eq] at hmem
    exact hmem

namespace LineModel

abbrev LinePoly := MvPolynomial (Fin 2) PfaffianField
abbrev lineGrading := QcrHypersurfaceResidue.ProjGrad PfaffianField 1
abbrev LineAway (t : LinePoly) := HomogeneousLocalization.Away lineGrading t

def homogeneousAwayEval {B : Type} [CommRing B] (f : LinePoly →+* B)
    (t : LinePoly) (v : B) (hv : f t * v = 1) : LineAway t →+* B :=
  (Localization.awayLift f t (isUnit_iff_exists_inv.mpr ⟨v, hv⟩)).comp
    (algebraMap (LineAway t) (Localization.Away t))

theorem homogeneousAwayEval_mk {B : Type} [CommRing B] (f : LinePoly →+* B)
    (t : LinePoly) (v : B) (hv : f t * v = 1) {d : ℕ}
    (ht : t ∈ lineGrading d) (n : ℕ) (p : LinePoly)
    (hp : p ∈ lineGrading (n • d)) :
    homogeneousAwayEval f t v hv (HomogeneousLocalization.Away.mk lineGrading ht n p hp) =
      f p * v ^ n :=
  Localization.awayLift_mk f t p v hv n

/-- A common homogeneous rescaling cancels between the numerator and denominator. -/
theorem homogeneousAwayEval_eq_of_rescaling {B : Type} [CommRing B]
    (f g : LinePoly →+* B) (t : LinePoly)
    (v w : B) (hv : f t * v = 1) (hw : g t * w = 1)
    {d : ℕ} (ht : t ∈ lineGrading d) (c : B)
    (hscale : ∀ (n : ℕ) (p : LinePoly), p ∈ lineGrading n →
      g p = c ^ n * f p) :
    homogeneousAwayEval g t w hw = homogeneousAwayEval f t v hv := by
  have hinv : c ^ d * w = v := by
    apply (isUnit_iff_exists_inv.mpr ⟨v, hv⟩ : IsUnit (f t)).mul_left_cancel
    calc
      f t * (c ^ d * w) = (c ^ d * f t) * w := by ring
      _ = g t * w := by rw [hscale d t ht]
      _ = 1 := hw
      _ = f t * v := hv.symm
  apply RingHom.ext
  intro z
  obtain ⟨n, p, hp, rfl⟩ := HomogeneousLocalization.Away.mk_surjective lineGrading ht z
  rw [homogeneousAwayEval_mk, homogeneousAwayEval_mk, hscale _ _ hp]
  calc
    (c ^ (n • d) * f p) * w ^ n = f p * (c ^ d * w) ^ n := by
      simp only [nsmul_eq_mul, Nat.cast_id]
      rw [Nat.mul_comm n d, pow_mul, mul_pow]
      ring
    _ = f p * v ^ n := by rw [hinv]

theorem ringHom_map_inverse {B D : Type} [CommRing B] [CommRing D]
    (q : B →+* D) {a b : B} (h : a * b = 1) : q a * q b = 1 :=
  (map_mul q a b).symm.trans ((congrArg q h).trans (map_one q))

theorem ringHom_product_inverse {B : Type} [CommRing B] (f : LinePoly →+* B)
    (t s : LinePoly) (v w : B) (hv : f t * v = 1) (hw : f s * w = 1) :
    f (t * s) * (v * w) = 1 := by
  calc
    f (t * s) * (v * w) = (f t * v) * (f s * w) := by rw [map_mul]; ring
    _ = 1 := by rw [hv, hw, one_mul]

/-- Evaluating homogeneous fractions commutes with a homomorphism of target rings. -/
theorem homogeneousAwayEval_comp {B D : Type} [CommRing B] [CommRing D]
    (f : LinePoly →+* B) (q : B →+* D) (t : LinePoly)
    (v : B) (hv : f t * v = 1) {d : ℕ} (ht : t ∈ lineGrading d) :
    q.comp (homogeneousAwayEval f t v hv) =
      homogeneousAwayEval (q.comp f) t (q v) (ringHom_map_inverse q hv) := by
  apply RingHom.ext
  intro z
  obtain ⟨n, p, hp, rfl⟩ := HomogeneousLocalization.Away.mk_surjective lineGrading ht z
  change q (homogeneousAwayEval f t v hv
    (HomogeneousLocalization.Away.mk lineGrading ht n p hp)) = _
  rw [homogeneousAwayEval_mk, homogeneousAwayEval_mk, map_mul, map_pow]
  rfl

/-- The homogeneous evaluation is unchanged when a second invertible denominator is inserted. -/
theorem homogeneousAwayEval_awayMap {B : Type} [CommRing B]
    (f : LinePoly →+* B) (t s : LinePoly)
    (v w : B) (hv : f t * v = 1) (hw : f s * w = 1)
    {d e : ℕ} (ht : t ∈ lineGrading d) (hs : s ∈ lineGrading e) :
    (homogeneousAwayEval f (t * s) (v * w) (ringHom_product_inverse f t s v w hv hw)).comp
      (HomogeneousLocalization.awayMap lineGrading hs rfl) =
        homogeneousAwayEval f t v hv := by
  apply RingHom.ext
  intro z
  obtain ⟨n, p, hp, rfl⟩ := HomogeneousLocalization.Away.mk_surjective lineGrading ht z
  change homogeneousAwayEval f (t * s) (v * w) (ringHom_product_inverse f t s v w hv hw)
    (HomogeneousLocalization.awayMap lineGrading hs rfl
      (HomogeneousLocalization.Away.mk lineGrading ht n p hp)) = _
  rw [HomogeneousLocalization.awayMap_mk, homogeneousAwayEval_mk,
    homogeneousAwayEval_mk, map_mul, map_pow]
  calc
    (f p * f s ^ n) * (v * w) ^ n = (f p * v ^ n) * (f s * w) ^ n := by
      rw [mul_pow, mul_pow]
      ring
    _ = f p * v ^ n := by rw [hw, one_pow, mul_one]

/-- A projective map from an affine scheme with a chosen invertible homogeneous denominator. -/
def normalizedProjectiveMap {B : Type} [CommRing B] (f : LinePoly →+* B)
    (t : LinePoly) (v : B) (hv : f t * v = 1)
    {d : ℕ} (ht : t ∈ lineGrading d) (hd : 0 < d) :
    Spec (CommRingCat.of B) ⟶ QcrHypersurfaceResidue.ProjSpace PfaffianField 1 :=
  Spec.map (CommRingCat.ofHom (homogeneousAwayEval f t v hv)) ≫
    Proj.awayι lineGrading t ht hd

theorem normalizedProjectiveMap_comp {B D : Type} [CommRing B] [CommRing D]
    (f : LinePoly →+* B) (q : B →+* D) (t : LinePoly)
    (v : B) (hv : f t * v = 1) {d : ℕ} (ht : t ∈ lineGrading d) (hd : 0 < d) :
    Spec.map (CommRingCat.ofHom q) ≫ normalizedProjectiveMap f t v hv ht hd =
      normalizedProjectiveMap (q.comp f) t (q v) (ringHom_map_inverse q hv) ht hd := by
  unfold normalizedProjectiveMap
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    homogeneousAwayEval_comp f q t v hv ht]

theorem normalizedProjectiveMap_change_denominator {B : Type} [CommRing B]
    (f : LinePoly →+* B) (t s : LinePoly)
    (v w : B) (hv : f t * v = 1) (hw : f s * w = 1)
    {d e : ℕ} (ht : t ∈ lineGrading d) (hs : s ∈ lineGrading e)
    (hd : 0 < d) :
    normalizedProjectiveMap f t v hv ht hd =
      normalizedProjectiveMap f (t * s) (v * w) (ringHom_product_inverse f t s v w hv hw)
        (SetLike.mul_mem_graded ht hs) (Nat.add_pos_left hd e) := by
  unfold normalizedProjectiveMap
  rw [← Proj.SpecMap_awayMap_awayι (𝒜 := lineGrading) ht hd hs rfl,
    ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    homogeneousAwayEval_awayMap f t s v w hv hw ht hs]

theorem normalizedProjectiveMap_eq_of_rescaling {B : Type} [CommRing B]
    (f g : LinePoly →+* B) (t : LinePoly)
    (v w : B) (hv : f t * v = 1) (hw : g t * w = 1)
    {d : ℕ} (ht : t ∈ lineGrading d) (hd : 0 < d) (c : B)
    (hscale : ∀ (n : ℕ) (p : LinePoly), p ∈ lineGrading n →
      g p = c ^ n * f p) :
    normalizedProjectiveMap g t w hw ht hd = normalizedProjectiveMap f t v hv ht hd :=
  congrArg (fun u ↦ Spec.map (CommRingCat.ofHom u) ≫ Proj.awayι lineGrading t ht hd)
    (homogeneousAwayEval_eq_of_rescaling f g t v w hv hw ht c hscale)

theorem normalizedProjectiveMap_congr {B : Type} [CommRing B]
    (f : LinePoly →+* B) (t s : LinePoly)
    (v w : B) (hv : f t * v = 1) (hw : f s * w = 1)
    {d : ℕ} (ht : t ∈ lineGrading d) (hs : s ∈ lineGrading d)
    (hd : 0 < d) (hts : t = s) (hvw : v = w) :
    normalizedProjectiveMap f t v hv ht hd = normalizedProjectiveMap f s w hw hs hd := by
  subst s
  subst w
  rfl

theorem normalizedProjectiveMap_preimage_basicOpen_one {B : Type} [CommRing B]
    (f : LinePoly →+* B) (t : LinePoly) (ht : t ∈ lineGrading 1)
    (hv : f t * (1 : B) = 1) (G : LinePoly)
    {e : ℕ} (hG : G ∈ lineGrading e) (he : 0 < e) :
    normalizedProjectiveMap f t 1 hv ht Nat.zero_lt_one ⁻¹ᵁ
      Proj.basicOpen lineGrading G = PrimeSpectrum.basicOpen (f G) := by
  rw [normalizedProjectiveMap, Scheme.Hom.comp_preimage,
    Proj.awayι_preimage_basicOpen lineGrading ht Nat.zero_lt_one hG he,
    affineBasicOpen_preimage]
  simp only [HomogeneousLocalization.Away.isLocalizationElem, homogeneousAwayEval_mk,
    pow_one, one_pow, mul_one]
  rfl

theorem normalizedProjectiveMap_comp_one {B D : Type} [CommRing B] [CommRing D]
    (f : LinePoly →+* B) (q : B →+* D) (t : LinePoly)
    (hf : f t = 1) (hgf : (q.comp f) t = 1)
    {d : ℕ} (ht : t ∈ lineGrading d) (hd : 0 < d) :
    Spec.map (CommRingCat.ofHom q) ≫
        normalizedProjectiveMap f t 1 ((mul_one _).trans hf) ht hd =
      normalizedProjectiveMap (q.comp f) t 1 ((mul_one _).trans hgf) ht hd :=
  (normalizedProjectiveMap_comp f q t 1 ((mul_one _).trans hf) ht hd).trans
    (normalizedProjectiveMap_congr (q.comp f) t t (q 1) 1
      (ringHom_map_inverse q ((mul_one _).trans hf)) ((mul_one _).trans hgf)
      ht ht hd rfl (map_one q))

theorem homogeneousAwayEval_fromZero {B : Type} [CommRing B]
    (f : LinePoly →+* B) (t : LinePoly) (v : B) (hv : f t * v = 1)
    (c : PfaffianField) :
    homogeneousAwayEval f t v hv
      (HomogeneousLocalization.fromZeroRingHom lineGrading (Submonoid.powers t)
        (QcrHypersurfaceResidue.projZeroEquiv PfaffianField 1 c)) = f (MvPolynomial.C c) := by
  change Localization.awayLift f t (isUnit_iff_exists_inv.mpr ⟨v, hv⟩)
    (Localization.mk (MvPolynomial.C c) 1) = f (MvPolynomial.C c)
  rw [Localization.mk_one_eq_algebraMap]
  exact IsLocalization.Away.lift_eq t (isUnit_iff_exists_inv.mpr ⟨v, hv⟩) _

theorem normalizedProjectiveMap_comp_structure {B : Type} [CommRing B]
    (f : LinePoly →+* B) (t : LinePoly) (v : B) (hv : f t * v = 1)
    {d : ℕ} (ht : t ∈ lineGrading d) (hd : 0 < d) :
    normalizedProjectiveMap f t v hv ht hd ≫
        QcrHypersurfaceResidue.sProjSpace PfaffianField 1 =
      Spec.map (CommRingCat.ofHom (f.comp MvPolynomial.C)) := by
  unfold normalizedProjectiveMap QcrHypersurfaceResidue.sProjSpace QcrHypersurfaceResidue.sProj
  simp only [Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  exact homogeneousAwayEval_fromZero f t v hv c

def chartCoordinates (a : Fin 2) : LinePoly →ₐ[PfaffianField] Polynomial PfaffianField :=
  MvPolynomial.aeval (fun j ↦ if j = a then 1 else Polynomial.X)

theorem chartCoordinates_X (a j : Fin 2) :
    chartCoordinates a (MvPolynomial.X j) = if j = a then 1 else Polynomial.X :=
  MvPolynomial.aeval_X _ _

theorem chartCoordinates_normalization (a : Fin 2) :
    chartCoordinates a (MvPolynomial.X a) = 1 := by
  rw [chartCoordinates_X]
  exact ite_eq_left rfl

abbrev chartRing (a : Fin 2) := QcrHypersurfaceResidue.ProjSecAway
  (QcrHypersurfaceResidue.projZeroEquiv PfaffianField 1) (MvPolynomial.X a)

def chartEquiv (a : Fin 2) : chartRing a ≃ₐ[PfaffianField] Polynomial PfaffianField :=
  (QcrHypersurfaceResidue.projAwayEquivPoly PfaffianField 1 a).trans
    (MvPolynomial.uniqueAlgEquiv PfaffianField (Fin 1))

theorem chartCoordinates_eq_dehomog (a : Fin 2) :
    chartCoordinates a = (MvPolynomial.uniqueAlgEquiv PfaffianField (Fin 1)).toAlgHom.comp
      (QcrHypersurfaceResidue.dehomogPoly PfaffianField 1 a) := by
  apply MvPolynomial.algHom_ext
  intro j
  fin_cases a <;> fin_cases j <;>
    simp [chartCoordinates, QcrHypersurfaceResidue.dehomogPoly,
      QcrHypersurfaceResidue.chartVar, MvPolynomial.uniqueAlgEquiv_apply]

theorem chartAwayEval_eq_equiv (a : Fin 2) :
    homogeneousAwayEval (chartCoordinates a).toRingHom (MvPolynomial.X a) 1
      ((mul_one _).trans (chartCoordinates_normalization a)) = (chartEquiv a).toRingHom := by
  apply RingHom.ext
  intro z
  obtain ⟨n, p, hp, rfl⟩ := HomogeneousLocalization.Away.mk_surjective lineGrading
    (QcrHypersurfaceResidue.mem_ProjGrad_X PfaffianField 1 a) z
  rw [homogeneousAwayEval_mk, one_pow, mul_one]
  change chartCoordinates a p = (MvPolynomial.uniqueAlgEquiv PfaffianField (Fin 1))
    ((QcrHypersurfaceResidue.projAwayEquivPoly PfaffianField 1 a)
      (QcrHypersurfaceResidue.ProjSecAway.mk
        (QcrHypersurfaceResidue.projZeroEquiv PfaffianField 1)
        (QcrHypersurfaceResidue.mem_ProjGrad_X PfaffianField 1 a) n p hp))
  rw [QcrHypersurfaceResidue.projAwayEquivPoly_mk]
  exact AlgHom.congr_fun (chartCoordinates_eq_dehomog a) p

def chartToProjective (a : Fin 2) : projLineAffineScheme PfaffianField ⟶
    QcrHypersurfaceResidue.ProjSpace PfaffianField 1 :=
  normalizedProjectiveMap (chartCoordinates a).toRingHom (MvPolynomial.X a) 1
    ((mul_one _).trans (chartCoordinates_normalization a))
    (QcrHypersurfaceResidue.mem_ProjGrad_X PfaffianField 1 a) Nat.zero_lt_one

def chartι (a : Fin 2) : Spec (CommRingCat.of (chartRing a)) ⟶
    QcrHypersurfaceResidue.ProjSpace PfaffianField 1 :=
  Proj.awayι lineGrading (MvPolynomial.X a)
    (QcrHypersurfaceResidue.mem_ProjGrad_X PfaffianField 1 a) Nat.zero_lt_one

instance chartι_isOpenImmersion (a : Fin 2) : IsOpenImmersion (chartι a) :=
  inferInstanceAs (IsOpenImmersion (Proj.awayι lineGrading (MvPolynomial.X a)
    (QcrHypersurfaceResidue.mem_ProjGrad_X PfaffianField 1 a) Nat.zero_lt_one))

theorem chartι_opensRange (a : Fin 2) :
    (chartι a).opensRange = Proj.basicOpen lineGrading (MvPolynomial.X a) :=
  Proj.opensRange_awayι lineGrading (MvPolynomial.X a)
    (QcrHypersurfaceResidue.mem_ProjGrad_X PfaffianField 1 a) Nat.zero_lt_one

theorem chartToProjective_eq (a : Fin 2) :
    chartToProjective a = Spec.map (CommRingCat.ofHom (chartEquiv a).toRingHom) ≫ chartι a := by
  unfold chartToProjective normalizedProjectiveMap
  rw [chartAwayEval_eq_equiv]
  rfl

instance chartToProjective_isOpenImmersion (a : Fin 2) :
    IsOpenImmersion (chartToProjective a) := by
  have : IsIso (CommRingCat.ofHom (chartEquiv a).toRingHom) :=
    inferInstanceAs (IsIso (chartEquiv a).toRingEquiv.toCommRingCatIso.hom)
  rw [chartToProjective_eq]
  infer_instance

theorem chartToProjective_opensRange (a : Fin 2) :
    (chartToProjective a).opensRange = Proj.basicOpen lineGrading (MvPolynomial.X a) := by
  have : IsIso (CommRingCat.ofHom (chartEquiv a).toRingHom) :=
    inferInstanceAs (IsIso (chartEquiv a).toRingEquiv.toCommRingCatIso.hom)
  have hr : Set.range (Spec.map (CommRingCat.ofHom (chartEquiv a).toRingHom)) = Set.univ :=
    Set.range_eq_univ.mpr
      (show Function.Surjective (Spec.map (CommRingCat.ofHom (chartEquiv a).toRingHom)) from
        (Spec.map (CommRingCat.ofHom (chartEquiv a).toRingHom)).homeomorph.surjective)
  apply Opens.ext
  change Set.range (chartToProjective a) = _
  rw [chartToProjective_eq, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    hr, Set.image_univ]
  exact congrArg (fun O : (QcrHypersurfaceResidue.ProjSpace PfaffianField 1).Opens ↦
    (O : Set (QcrHypersurfaceResidue.ProjSpace PfaffianField 1)))
    (chartι_opensRange a)

theorem spec_projLineInverseMap :
    Spec.map (CommRingCat.ofHom (projLineInverseMap PfaffianField).toRingHom) =
      projLineInclusion1 PfaffianField := by
  rw [projLineInclusion1, ← spec_projLineReverse, ← spec_projLineOverlapMap, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro p
  exact (projLineReverse_base PfaffianField p).symm

abbrev overlapCoordinates0 : LinePoly →ₐ[PfaffianField] projLineOverlapRing PfaffianField :=
  (projLineOverlapMap PfaffianField).comp (chartCoordinates 0)

abbrev overlapCoordinates1 : LinePoly →ₐ[PfaffianField] projLineOverlapRing PfaffianField :=
  (projLineInverseMap PfaffianField).comp (chartCoordinates 1)

theorem overlapCoordinates0_X0 : overlapCoordinates0 (MvPolynomial.X 0) = 1 := by
  simp [overlapCoordinates0, chartCoordinates_X]

theorem overlapCoordinates0_X1 :
    overlapCoordinates0 (MvPolynomial.X 1) = projLineParameter PfaffianField := by
  simp [overlapCoordinates0, chartCoordinates_X, projLineParameter]

theorem overlapCoordinates1_X0 :
    overlapCoordinates1 (MvPolynomial.X 0) = projLineInverse PfaffianField := by
  simp [overlapCoordinates1, chartCoordinates_X, projLineInverseMap]

theorem overlapCoordinates1_X1 : overlapCoordinates1 (MvPolynomial.X 1) = 1 := by
  simp [overlapCoordinates1, chartCoordinates_X]

theorem eval₂_scale {B : Type} [CommRing B] {p : LinePoly} {d : ℕ}
    (hp : p.IsHomogeneous d) (f : PfaffianField →+* B) (c : B) (x : Fin 2 → B) :
    MvPolynomial.eval₂ f (fun j ↦ c * x j) p = c ^ d * MvPolynomial.eval₂ f x p := by
  simp only [MvPolynomial.eval₂_eq, Finset.mul_sum, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  congr! 1 with e he
  rw [hp.degree_eq_sum_deg_support he, mul_left_comm]

theorem overlapCoordinates_rescale (n : ℕ) (p : LinePoly) (hp : p ∈ lineGrading n) :
    overlapCoordinates1 p = projLineInverse PfaffianField ^ n * overlapCoordinates0 p := by
  have hcoord : overlapCoordinates1 = MvPolynomial.aeval
      (fun j ↦ projLineInverse PfaffianField * overlapCoordinates0 (MvPolynomial.X j)) := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [MvPolynomial.aeval_X]
    fin_cases j
    · change overlapCoordinates1 (MvPolynomial.X 0) =
        projLineInverse PfaffianField * overlapCoordinates0 (MvPolynomial.X 0)
      rw [overlapCoordinates1_X0, overlapCoordinates0_X0, mul_one]
    · change overlapCoordinates1 (MvPolynomial.X 1) =
        projLineInverse PfaffianField * overlapCoordinates0 (MvPolynomial.X 1)
      rw [overlapCoordinates1_X1, overlapCoordinates0_X1, mul_comm,
        projLine_mul_inverse]
  have hcoord0 : MvPolynomial.aeval (fun j ↦ overlapCoordinates0 (MvPolynomial.X j)) =
      overlapCoordinates0 := by
    apply MvPolynomial.algHom_ext
    intro j
    exact MvPolynomial.aeval_X _ _
  rw [hcoord]
  change MvPolynomial.eval₂ _ _ p = _
  rw [eval₂_scale hp]
  exact congrArg (projLineInverse PfaffianField ^ n * ·) (AlgHom.congr_fun hcoord0 p)

theorem chartToProjective_overlap_left :
    projLineInclusion0 PfaffianField ≫ chartToProjective 0 =
      normalizedProjectiveMap overlapCoordinates0.toRingHom (MvPolynomial.X 0) 1
        ((mul_one _).trans overlapCoordinates0_X0)
        (QcrHypersurfaceResidue.mem_ProjGrad_X PfaffianField 1 0) Nat.zero_lt_one := by
  rw [← spec_projLineOverlapMap]
  exact normalizedProjectiveMap_comp_one (chartCoordinates 0).toRingHom
    (projLineOverlapMap PfaffianField).toRingHom (MvPolynomial.X 0)
    (chartCoordinates_normalization 0) overlapCoordinates0_X0
    (QcrHypersurfaceResidue.mem_ProjGrad_X PfaffianField 1 0) Nat.zero_lt_one

theorem chartToProjective_overlap_right :
    projLineInclusion1 PfaffianField ≫ chartToProjective 1 =
      normalizedProjectiveMap overlapCoordinates1.toRingHom (MvPolynomial.X 1) 1
        ((mul_one _).trans overlapCoordinates1_X1)
        (QcrHypersurfaceResidue.mem_ProjGrad_X PfaffianField 1 1) Nat.zero_lt_one := by
  rw [← spec_projLineInverseMap]
  exact normalizedProjectiveMap_comp_one (chartCoordinates 1).toRingHom
    (projLineInverseMap PfaffianField).toRingHom (MvPolynomial.X 1)
    (chartCoordinates_normalization 1) overlapCoordinates1_X1
    (QcrHypersurfaceResidue.mem_ProjGrad_X PfaffianField 1 1) Nat.zero_lt_one

theorem chartToProjective_overlap :
    projLineInclusion0 PfaffianField ≫ chartToProjective 0 =
      projLineInclusion1 PfaffianField ≫ chartToProjective 1 := by
  let t0 : LinePoly := MvPolynomial.X 0
  let t1 : LinePoly := MvPolynomial.X 1
  let u := projLineInverse PfaffianField
  let a := projLineParameter PfaffianField
  have ht0 : t0 ∈ lineGrading 1 := QcrHypersurfaceResidue.mem_ProjGrad_X PfaffianField 1 0
  have ht1 : t1 ∈ lineGrading 1 := QcrHypersurfaceResidue.mem_ProjGrad_X PfaffianField 1 1
  have ht01 : t0 * t1 ∈ lineGrading 2 := SetLike.mul_mem_graded ht0 ht1
  have ht10 : t1 * t0 ∈ lineGrading 2 := SetLike.mul_mem_graded ht1 ht0
  have hv00 : overlapCoordinates0 t0 * (1 : projLineOverlapRing PfaffianField) = 1 :=
    (mul_one _).trans overlapCoordinates0_X0
  have hv11 : overlapCoordinates1 t1 * (1 : projLineOverlapRing PfaffianField) = 1 :=
    (mul_one _).trans overlapCoordinates1_X1
  have hv01 : overlapCoordinates0 t1 * u = 1 := by
    rw [overlapCoordinates0_X1]
    exact projLine_mul_inverse PfaffianField
  have hv10 : overlapCoordinates1 t0 * a = 1 := by
    rw [overlapCoordinates1_X0, mul_comm]
    exact projLine_mul_inverse PfaffianField
  have hv0 := ringHom_product_inverse overlapCoordinates0.toRingHom t0 t1 1 u hv00 hv01
  have hv1rev := ringHom_product_inverse overlapCoordinates1.toRingHom t1 t0 1 a hv11 hv10
  have hv1 : overlapCoordinates1 (t0 * t1) * (1 * a) = 1 :=
    (congrArg (fun t ↦ overlapCoordinates1 t * (1 * a)) (mul_comm t0 t1)).trans hv1rev
  refine chartToProjective_overlap_left.trans (Eq.trans ?_ chartToProjective_overlap_right.symm)
  calc
    normalizedProjectiveMap overlapCoordinates0.toRingHom t0 1 hv00 ht0 Nat.zero_lt_one =
        normalizedProjectiveMap overlapCoordinates0.toRingHom (t0 * t1) (1 * u) hv0 ht01
          (by decide) := normalizedProjectiveMap_change_denominator
            overlapCoordinates0.toRingHom t0 t1 1 u hv00 hv01 ht0 ht1 Nat.zero_lt_one
    _ = normalizedProjectiveMap overlapCoordinates1.toRingHom (t0 * t1) (1 * a) hv1 ht01
        (by decide) := (normalizedProjectiveMap_eq_of_rescaling
          overlapCoordinates0.toRingHom overlapCoordinates1.toRingHom (t0 * t1) (1 * u) (1 * a)
            hv0 hv1 ht01 (by decide) u overlapCoordinates_rescale).symm
    _ = normalizedProjectiveMap overlapCoordinates1.toRingHom (t1 * t0) (1 * a) hv1rev ht10
        (by decide) := normalizedProjectiveMap_congr overlapCoordinates1.toRingHom
          (t0 * t1) (t1 * t0) (1 * a) (1 * a) hv1 hv1rev ht01 ht10 (by decide)
            (mul_comm t0 t1) rfl
    _ = normalizedProjectiveMap overlapCoordinates1.toRingHom t1 1 hv11 ht1 Nat.zero_lt_one :=
      (normalizedProjectiveMap_change_denominator overlapCoordinates1.toRingHom
        t1 t0 1 a hv11 hv10 ht1 ht0 Nat.zero_lt_one).symm

def projectivePiece (k : WidePushoutShape (Fin 2)) :
    (projLineGluingDiagram PfaffianField).obj k ⟶
      QcrHypersurfaceResidue.ProjSpace PfaffianField 1 :=
  match k with
  | none => projLineInclusion0 PfaffianField ≫ chartToProjective 0
  | some a => chartToProjective a

def projectiveCocone : Cocone (projLineGluingDiagram PfaffianField) where
  pt := QcrHypersurfaceResidue.ProjSpace PfaffianField 1
  ι := {
    app := projectivePiece
    naturality := by
      intro a b f
      cases f with
      | id a =>
        change (𝟙 _) ≫ projectivePiece a = projectivePiece a ≫ (𝟙 _)
        simp only [Category.id_comp, Category.comp_id]
      | init a =>
        change projLineInclusion PfaffianField a ≫ projectivePiece (some a) = projectivePiece none
        fin_cases a
        · rfl
        · exact chartToProjective_overlap.symm }

def comparison : projLineScheme PfaffianField ⟶
    QcrHypersurfaceResidue.ProjSpace PfaffianField 1 :=
  colimit.desc (projLineGluingDiagram PfaffianField) projectiveCocone

theorem chart_comparison (a : Fin 2) :
    projLineChart PfaffianField a ≫ comparison = chartToProjective a :=
  colimit.ι_desc projectiveCocone (some a)

def coordinateOpen (a : Fin 2) : (QcrHypersurfaceResidue.ProjSpace PfaffianField 1).Opens :=
  Proj.basicOpen lineGrading (MvPolynomial.X a)

theorem chartToProjective_preimage (a b : Fin 2) :
    chartToProjective a ⁻¹ᵁ coordinateOpen b =
      PrimeSpectrum.basicOpen (if b = a then (1 : Polynomial PfaffianField) else Polynomial.X) := by
  exact (@normalizedProjectiveMap_preimage_basicOpen_one (Polynomial PfaffianField) inferInstance
    (chartCoordinates a).toRingHom (MvPolynomial.X a)
    (QcrHypersurfaceResidue.mem_ProjGrad_X PfaffianField 1 a)
    ((mul_one _).trans (chartCoordinates_normalization a)) (MvPolynomial.X b) 1
    (QcrHypersurfaceResidue.mem_ProjGrad_X PfaffianField 1 b) Nat.zero_lt_one).trans
      (congrArg PrimeSpectrum.basicOpen (chartCoordinates_X a b))

theorem comparison_preimage (a : Fin 2) :
    comparison ⁻¹ᵁ coordinateOpen a = projLineOpen PfaffianField a := by
  apply opens_eq_of_cover (projLineOpenCover PfaffianField)
  intro b
  change projLineChart PfaffianField b ⁻¹ᵁ (comparison ⁻¹ᵁ coordinateOpen a) = _
  rw [← Scheme.Hom.comp_preimage, chart_comparison, chartToProjective_preimage]
  fin_cases b <;> fin_cases a
  · simp only [↓reduceIte, PrimeSpectrum.basicOpen_one]
    exact (Scheme.Hom.preimage_opensRange (projLineChart PfaffianField 0)).symm
  · change PrimeSpectrum.basicOpen (Polynomial.X : Polynomial PfaffianField) =
      projLineChart PfaffianField 0 ⁻¹ᵁ (projLineChart PfaffianField 1).opensRange
    rw [preimage_range_of_isPullback _ _ _ _ (projLineCharts_isPullback PfaffianField).flip]
    exact (projLineInclusion0_range PfaffianField).symm
  · change PrimeSpectrum.basicOpen (Polynomial.X : Polynomial PfaffianField) =
      projLineChart PfaffianField 1 ⁻¹ᵁ (projLineChart PfaffianField 0).opensRange
    rw [preimage_range_of_isPullback _ _ _ _ (projLineCharts_isPullback PfaffianField)]
    exact (projLineInclusion1_range PfaffianField).symm
  · simp only [↓reduceIte, PrimeSpectrum.basicOpen_one]
    exact (Scheme.Hom.preimage_opensRange (projLineChart PfaffianField 1)).symm

theorem comparison_injective : Function.Injective comparison := by
  intro x y hxy
  obtain ⟨a, u, rfl⟩ := (projLineOpenCover PfaffianField).exists_eq x
  have hc (z : projLineAffineScheme PfaffianField) :
      comparison (projLineChart PfaffianField a z) = chartToProjective a z :=
    congrArg (fun f : projLineAffineScheme PfaffianField ⟶
      QcrHypersurfaceResidue.ProjSpace PfaffianField 1 ↦ f z) (chart_comparison a)
  have hy : y ∈ comparison ⁻¹ᵁ coordinateOpen a := by
    change comparison y ∈ coordinateOpen a
    rw [← hxy, hc]
    exact (chartToProjective_opensRange a).le ⟨u, rfl⟩
  rw [comparison_preimage] at hy
  obtain ⟨v, hv⟩ := hy
  have huv : u = v := (chartToProjective a).isOpenEmbedding.injective
    ((hc u).symm.trans (hxy.trans ((congrArg comparison hv).symm.trans (hc v))))
  exact (congrArg (projLineChart PfaffianField a) huv).trans hv

instance comparison_isOpenImmersion : IsOpenImmersion comparison :=
  IsOpenImmersion.of_openCover_source comparison (projLineOpenCover PfaffianField)
    comparison_injective (fun a ↦ by rw [chart_comparison]; infer_instance)

theorem comparison_surjective : Function.Surjective comparison := by
  intro x
  have hcover : ⨆ a : Fin 2, (chartToProjective a).opensRange = ⊤ := by
    simp_rw [chartToProjective_opensRange]
    exact QcrHypersurfaceResidue.iSup_projOpen_eq_top PfaffianField 1
  have hx : x ∈ ⨆ a : Fin 2, (chartToProjective a).opensRange := by rw [hcover]; trivial
  obtain ⟨a, u, hu⟩ := Opens.mem_iSup.mp hx
  refine ⟨projLineChart PfaffianField a u, ?_⟩
  exact (congrArg (fun f : projLineAffineScheme PfaffianField ⟶
    QcrHypersurfaceResidue.ProjSpace PfaffianField 1 ↦ f u) (chart_comparison a)).trans hu

instance comparison_isIso : IsIso comparison :=
  isIso_of_isOpenImmersion_of_opensRange_eq_top comparison
    (Opens.ext (Set.range_eq_univ.mpr comparison_surjective))

theorem chartToProjective_comp_structure (a : Fin 2) :
    chartToProjective a ≫ QcrHypersurfaceResidue.sProjSpace PfaffianField 1 =
      affineStructure PfaffianField (Polynomial PfaffianField) := by
  unfold chartToProjective
  rw [normalizedProjectiveMap_comp_structure]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  exact (chartCoordinates a).commutes c

theorem comparison_comp_structure :
    comparison ≫ QcrHypersurfaceResidue.sProjSpace PfaffianField 1 = projLineStructure := by
  apply (projLineOpenCover PfaffianField).hom_ext
  intro a
  change projLineChart PfaffianField a ≫ comparison ≫
    QcrHypersurfaceResidue.sProjSpace PfaffianField 1 = projLineChart PfaffianField a ≫ projLineStructure
  rw [← Category.assoc, chart_comparison, chartToProjective_comp_structure, projLineChart_structure]

instance polynomial_finiteType : Algebra.FiniteType (lineGrading 0) LinePoly := by
  classical
  refine ⟨⟨Finset.univ.image (MvPolynomial.X : Fin 2 → LinePoly), ?_⟩⟩
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  apply top_unique
  intro p _
  induction p using MvPolynomial.induction_on with
  | C c =>
    change algebraMap (lineGrading 0) LinePoly
      (QcrHypersurfaceResidue.projZeroEquiv PfaffianField 1 c) ∈ _
    exact Subalgebra.algebraMap_mem _ _
  | add p q hp hq => exact add_mem (hp trivial) (hq trivial)
  | mul_X p a hp => exact mul_mem (hp trivial) (Algebra.subset_adjoin ⟨a, rfl⟩)

instance projectiveStructure_isProper :
    IsProper (QcrHypersurfaceResidue.sProjSpace PfaffianField 1) := by
  let e := (QcrHypersurfaceResidue.projZeroEquiv PfaffianField 1).toCommRingCatIso
  change IsProper (Proj.toSpecZero lineGrading ≫ Spec.map e.hom)
  have : IsProper (Proj.toSpecZero lineGrading) :=
    @Proj.instIsProperToSpecZeroOfFiniteTypeSubtypeMemOfNatNat _ LinePoly _ _ _
      lineGrading _ polynomial_finiteType
  have : IsIso (Spec.map e.hom) :=
    ⟨⟨Spec.map e.inv,
      by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id],
      by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]⟩⟩
  infer_instance

instance projLineStructure_isProper : IsProper projLineStructure := by
  rw [← comparison_comp_structure]
  infer_instance

end LineModel

instance genericCurveStructure_isProper : IsProper genericCurveStructure := by
  rw [← genericCurveProjection_comp_structure]
  infer_instance

instance iC_isProper : IsProper iC := by
  have : IsProper (iC ≫ prP) := by
    rw [iC_comp_prP]
    exact inferInstanceAs (IsProper genericCurveStructure)
  exact IsProper.of_comp iC prP

/-- Properness supplies the closed-image statement needed for the ambient covering proof. -/
theorem range_iC_isClosed : IsClosed (Set.range iC) := iC.isClosedMap.isClosed_range

theorem iC_support_eq_range : (iC.ker.support : Set ambientXL) = Set.range iC :=
  iC_support_eq_closure_range.trans range_iC_isClosed.closure_eq

/-- Every point outside the support complement is an actual point of the incidence curve image. -/
theorem exists_curvePoint_of_not_mem_UC (x : ambientXL) (hx : x ∉ U_C) :
    ∃ y : genericCurveScheme, iC y = x :=
  pointLifting_iff_isClosed_range.mpr range_iC_isClosed x hx

instance iC_surjectiveOnStalks : SurjectiveOnStalks iC := by
  constructor
  intro x
  obtain ⟨a, u, rfl⟩ := curveOpenCover.exists_eq x
  have hlocal : SurjectiveOnStalks (genericCurveChart a ≫ iC) :=
    (curveIntoAmbientChart_comp_fst a) ▸
      (inferInstanceAs (SurjectiveOnStalks (curveIntoAmbientChart a ≫
        pullback.fst (prX ≫ iX) (projectionChartι a))))
  have h := (genericCurveChart a ≫ iC).stalkMap_surjective u
  rw [Scheme.Hom.stalkMap_comp] at h
  change Function.Surjective (fun z ↦ (genericCurveChart a).stalkMap u
    (iC.stalkMap (genericCurveChart a u) z)) at h
  exact Function.Surjective.of_comp_left (f := (genericCurveChart a).stalkMap u)
    (g := iC.stalkMap (genericCurveChart a u)) h
    (ConcreteCategory.bijective_of_isIso ((genericCurveChart a).stalkMap u)).1

theorem iC_injective : Function.Injective iC := by
  intro x y hxy
  obtain ⟨a, u, rfl⟩ := curveOpenCover.exists_eq x
  have hu : genericCurveChart a u ∈ genericCurveOpen a := ⟨u, rfl⟩
  have hy : y ∈ iC ⁻¹ᵁ ambientProjectionOpen a := by
    change iC y ∈ ambientProjectionOpen a
    rw [← hxy]
    change genericCurveChart a u ∈ iC ⁻¹ᵁ ambientProjectionOpen a
    rw [iC_preimage_ambientProjectionOpen]
    exact hu
  rw [iC_preimage_ambientProjectionOpen] at hy
  obtain ⟨v, hv⟩ := hy
  have huv : u = v := by
    apply (curveIntoAmbientChart a).isClosedEmbedding.injective
    apply (pullback.fst (prX ≫ iX) (projectionChartι a)).isOpenEmbedding.injective
    have hc (z : curveAffineScheme a) :
        (pullback.fst (prX ≫ iX) (projectionChartι a)) (curveIntoAmbientChart a z) =
          iC (genericCurveChart a z) :=
      congrArg (fun f : curveAffineScheme a ⟶ ambientXL ↦ f z)
        (curveIntoAmbientChart_comp_fst a)
    exact (hc u).trans (hxy.trans ((congrArg iC hv).symm.trans (hc v).symm))
  exact (congrArg (genericCurveChart a) huv).trans hv

/-- The actual global Pfaffian incidence morphism is a closed immersion. -/
instance iC_isClosedImmersion : IsClosedImmersion iC where
  isClosedEmbedding := .of_continuous_injective_isClosedMap iC.continuous iC_injective iC.isClosedMap

/-- On any open in the curve complement, the pulled-back incidence ideal is the unit ideal. -/
theorem curveIdeal_comap_eq_top_of_le_UC (O : ambientXL.Opens) (hO : O ≤ U_C) :
    iC.ker.comap O.ι = ⊤ := by
  apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
  rw [Scheme.IdealSheafData.support_comap]
  ext x
  change x.val ∈ iC.ker.support ↔ False
  exact ⟨fun hx ↦ (mem_U_C_iff x.val).mp (hO x.property) hx, False.elim⟩

/-- The existing finite affine complement charts cover exactly the ambient curve complement. -/
theorem curveComplementOpens_cover :
    (⨆ i : Fin CW.m, U_C.ι ''ᵁ CW.open_ i) = U_C := by
  rw [← Scheme.Hom.image_iSup, CW.covers, Scheme.Opens.ι_image_top]

/-- Affine opens covering the closed curve, together with `CW`, give an ambient finite cover. -/
def coverWithCurveComplement {ι : Type} [Fintype ι]
    (W : ι → ambientXL.Opens) (hWaff : ∀ i, IsAffineOpen (W i))
    (hW : ∀ y : genericCurveScheme, iC y ∈ ⨆ i, W i) : FinAffineCover ambientXL where
  m := Fintype.card (ι ⊕ Fin CW.m)
  open_ i := match (Fintype.equivFin (ι ⊕ Fin CW.m)).symm i with
    | Sum.inl k => W k
    | Sum.inr k => U_C.ι ''ᵁ CW.open_ k
  isAffine i := by
    cases (Fintype.equivFin (ι ⊕ Fin CW.m)).symm i with
    | inl k => exact hWaff k
    | inr k => exact (CW.isAffine k).image_of_isOpenImmersion U_C.ι
  covers := by
    classical
    apply top_unique
    intro x _
    by_cases hx : x ∈ U_C
    · rw [← curveComplementOpens_cover] at hx
      obtain ⟨k, hk⟩ := Opens.mem_iSup.mp hx
      exact Opens.mem_iSup.mpr
        ⟨Fintype.equivFin (ι ⊕ Fin CW.m) (Sum.inr k), by
          simpa only [Equiv.symm_apply_apply] using hk⟩
    · obtain ⟨y, rfl⟩ := exists_curvePoint_of_not_mem_UC x hx
      obtain ⟨k, hk⟩ := Opens.mem_iSup.mp (hW y)
      exact Opens.mem_iSup.mpr
        ⟨Fintype.equivFin (ι ⊕ Fin CW.m) (Sum.inl k), by
          simpa only [Equiv.symm_apply_apply] using hk⟩

end QcrGysinClassFinal

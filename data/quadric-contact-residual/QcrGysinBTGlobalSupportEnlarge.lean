import Proposal.QcrGysinBTGlobalBridgeSeal

/-!
# Enlargement from the curve support to the monic support

The four monic distinguished opens avoid the actual curve image. This gives
the curve-to-monic support enlargement and its compatibility with forgetting
support.

The finite matrix construction supplies an actual principal Čech cocycle on
the union of the identity and change-matrix rows. Its restrictions recover the
old cocycle and the determinant numerator on the new subfamily, at both the
cochain and cohomology levels. The scalar cocycle identity works over any
commutative ring and module; the scheme realization uses differential forms.

The identification of the old-row cohomology restriction with the canonical
cover equivalence, and the comparison with `augmentedCechTopEquiv` and
`matrixTopKoszulToFraction`, are still required for the canonical support
transformation law. They are not asserted in this module.

The construction uses chosen Koszul numerators. Their localization map need
not be injective, so it does not assert a map on all first-power localized
cochains by cancelling a single denominator power.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeComputer.CechDeRham
open QcrSymbols QcrPfaffianFamily QcrCurveIncidence
open QcrGysinBT QcrGysinBTFinal QcrGysinBTTheorem
open QcrGysinBTGlobalBridge QcrGysinBTGlobalBridgeClose QcrGysinBTGlobalBridgeSeal
open QcrGysinBTMonicProjectiveTraceSeal QcrGysinBTMonicProjectiveTraceFinal
open QcrHypersurfaceResidue QcrCurveSmooth
open QcrGysinClass hiding sX hX iX
open scoped BigOperators

attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] KChainMap.mapH KComplex.fibMap KComplex.fibProj
attribute [local irreducible] H_dR_support_equiv H_dR_equiv pullbackChainMap
attribute [local irreducible] sAmbientP5L ambientToProjective
attribute [local irreducible] projectiveCurveComplement projectiveHypersurfaceComplement

namespace QcrGysinBTGlobalSupportEnlarge

private theorem fieldProjection_mem (a : Fin 2) :
    projectionForms (R := PfaffianField) a ∈ ProjGrad PfaffianField 5 1 :=
  projectionForms_homogeneous a

private def fieldChartEval (a : Fin 2) :
    HomogeneousLocalization.Away (ProjGrad PfaffianField 5)
      (projectionForms (R := PfaffianField) a) →+* curveAffineRing a :=
  (Localization.awayLift (curveAffineQuotient a).toRingHom
    (projectionForms (R := PfaffianField) a)
    (isUnit_iff_exists_inv.mpr ⟨(1 : curveAffineRing a),
      (mul_one _).trans (curveAffineQuotient_normalization a)⟩)).comp
      (algebraMap _ (Localization.Away (projectionForms (R := PfaffianField) a)))

private theorem fieldChartEval_mk (a : Fin 2) (n : ℕ)
    (p : MvPolynomial (Fin 6) PfaffianField)
    (hp : p ∈ ProjGrad PfaffianField 5 (n • 1)) :
    fieldChartEval a (HomogeneousLocalization.Away.mk (ProjGrad PfaffianField 5)
      (fieldProjection_mem a) n p hp) = curveAffineQuotient a p := by
  unfold fieldChartEval
  rw [RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply]
  erw [HomogeneousLocalization.Away.val_mk]
  convert (show _ from
    (Localization.awayLift_mk (curveAffineQuotient a).toRingHom
      (projectionForms (R := PfaffianField) a) p (1 : curveAffineRing a)
      ((mul_one _).trans (curveAffineQuotient_normalization a)) n)) using 1;
    simp only [one_pow, mul_one]
  rfl

private def fieldCurveChart (a : Fin 2) :
    curveAffineScheme a ⟶ ProjSpace PfaffianField 5 :=
  Spec.map (CommRingCat.ofHom (fieldChartEval a)) ≫
    Proj.awayι (ProjGrad PfaffianField 5) (projectionForms (R := PfaffianField) a)
      (fieldProjection_mem a) Nat.zero_lt_one

private theorem fieldCurveChart_structure (a : Fin 2) :
    fieldCurveChart a ≫ sProjSpace PfaffianField 5 =
      affineStructure PfaffianField (curveAffineRing a) := by
  unfold fieldCurveChart sProjSpace sProj
  rw [Category.assoc]
  rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  change fieldChartEval a (HomogeneousLocalization.Away.mk (ProjGrad PfaffianField 5)
    (fieldProjection_mem a) 0 (MvPolynomial.C c) (MvPolynomial.isHomogeneous_C _ c)) = _
  erw [fieldChartEval_mk]
  exact (curveAffineQuotient a).commutes c

private def awayCast {A : Type} [CommRing A]
    {σ : Type} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] {x y : A} (h : x = y) :
    HomogeneousLocalization.Away 𝒜 x ≃+* HomogeneousLocalization.Away 𝒜 y := by
  subst y
  exact RingEquiv.refl _

private theorem awayι_comp_map_of_eq {A B σ τ : Type} [CommRing A] [CommRing B]
    [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (φ : 𝒜 →+*ᵍ ℬ)
    (hφ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ)
    {d : ℕ} (hd : 0 < d) {x : A} {y : B}
    (hx : x ∈ 𝒜 d) (hy : y ∈ ℬ d) (hxy : φ x = y) :
    Proj.awayι ℬ y hy hd ≫ Proj.map φ hφ =
      Spec.map (CommRingCat.ofHom ((awayCast (𝒜 := ℬ) hxy).toRingHom.comp
        (HomogeneousLocalization.Away.map φ x))) ≫ Proj.awayι 𝒜 x hx hd := by
  subst y
  simpa [awayCast] using Proj.awayι_comp_map φ hφ hd x hx

private theorem awayCast_map_mk {A B σ τ : Type} [CommRing A] [CommRing B]
    [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (φ : 𝒜 →+*ᵍ ℬ) {d : ℕ} {x : A} {y : B}
    (hx : x ∈ 𝒜 d) (hy : y ∈ ℬ d) (hxy : φ x = y)
    (n : ℕ) (p : A) (hp : p ∈ 𝒜 (n • d)) :
    awayCast (𝒜 := ℬ) hxy
      (HomogeneousLocalization.Away.map φ x
        (HomogeneousLocalization.Away.mk 𝒜 hx n p hp)) =
      HomogeneousLocalization.Away.mk ℬ hy n (φ p) (φ.map_mem hp) := by
  subst y
  exact HomogeneousLocalization.Away.map_mk φ x hx n p hp

private theorem fieldCurveChart_toGeneric (a : Fin 2) :
    fieldCurveChart a ≫ fieldToGeneric = curveChartToProjective a := by
  unfold fieldCurveChart fieldToGeneric
  rw [Category.assoc, awayι_comp_map_of_eq coefficientGraded _ Nat.zero_lt_one
    (projectionForms_mem_grading a) (fieldProjection_mem a) (projectionForms_map a),
    ← Category.assoc, ← Spec.map_comp]
  apply congrArg (fun f ↦ Spec.map f ≫ Proj.awayι projectiveGrading
    (projectionForms (R := GenericField) a) (projectionForms_mem_grading a) Nat.zero_lt_one)
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  obtain ⟨n, p, hp, rfl⟩ := HomogeneousLocalization.Away.mk_surjective
    projectiveGrading (projectionForms_mem_grading a) z
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
    RingEquiv.toRingHom_eq_coe]
  erw [awayCast_map_mk coefficientGraded (projectionForms_mem_grading a)
    (fieldProjection_mem a) (projectionForms_map a), fieldChartEval_mk,
    homogeneousAwayEval_mk, one_pow, mul_one]
  rfl

private theorem fieldCurveChart_toAmbient (a : Fin 2) :
    fieldCurveChart a ≫ ambientP5LIsoProj.inv = genericCurveChart a ≫ iCP5 := by
  apply CategoryTheory.Limits.pullback.hom_ext
  · rw [Category.assoc, ambientP5LIsoProj_inv_projectivePrP,
      Category.assoc, iCP5_comp_prP]
    exact (fieldCurveChart_structure a).trans (genericCurveChart_structure a).symm
  · rw [Category.assoc, ambientP5LIsoProj_inv_projectivePr5,
      Category.assoc, iCP5_comp_pr5]
    exact (fieldCurveChart_toGeneric a).trans (genericCurveChart_toProjective a).symm

private theorem fieldCurveChart_preimage_monic (a : Fin 2) (k : Fin 4) :
    fieldCurveChart a ⁻¹ᵁ fieldMonicBasicOpen (originalMonicHomogPoly k) = ⊥ := by
  rw [fieldCurveChart, Scheme.Hom.comp_preimage]
  rw [fieldMonicBasicOpen, Proj.awayι_preimage_basicOpen
    (ProjGrad PfaffianField 5) (projectionForms_homogeneous a) Nat.zero_lt_one
    (originalMonicHomogPoly_isHomogeneous k) (QcrGysinBTMonicCover.fiberMonicDegree_pos k),
    affineBasicOpen_preimage]
  change PrimeSpectrum.basicOpen (fieldChartEval a
    (HomogeneousLocalization.Away.mk (ProjGrad PfaffianField 5)
      (projectionForms_homogeneous a) _ _ _)) = ⊥
  rw [fieldChartEval_mk]
  have hz : curveAffineQuotient a (originalMonicHomogPoly k) = 0 := by
    fin_cases a
    · exact originalMonicHomogPoly_affine0 k
    · exact originalMonicHomogPoly_affine1 k
  simp only [pow_one, hz, PrimeSpectrum.basicOpen_zero]

private theorem curveChart_preimage_monic (a : Fin 2) (k : Fin 4) :
    genericCurveChart a ⁻¹ᵁ (iCP5 ⁻¹ᵁ monicComplementOpen k) = ⊥ := by
  rw [← Scheme.Hom.comp_preimage, ← fieldCurveChart_toAmbient,
    monicComplementOpen_eq_preimage, ← Scheme.Hom.comp_preimage,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact fieldCurveChart_preimage_monic a k

/-- The four monic equations vanish on both charts of the actual curve image. -/
theorem monicComplementUnion_le_curveComplement :
    monicComplementUnion ≤ projectiveCurveComplement := by
  intro x hx
  unfold projectiveCurveComplement
  change x ∉ Set.range iCP5
  rintro ⟨y, rfl⟩
  obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  have hy : y ∈ ⨆ a : Fin 2, genericCurveOpen a := by
    rw [genericCurveOpen_cover]
    trivial
  obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
  obtain ⟨z, rfl⟩ := ha
  have hz : z ∈ genericCurveChart a ⁻¹ᵁ (iCP5 ⁻¹ᵁ monicComplementOpen k) := hk
  rw [curveChart_preimage_monic] at hz
  exact hz

section SupportTransport

variable {K : Type} [CommRing K] {X V U : Scheme}
variable [X.IsSeparated] [V.IsSeparated] [U.IsSeparated]
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sV : V ⟶ Spec (CommRingCat.of K)}
variable {sU : U ⟶ Spec (CommRingCat.of K)} {jV : V ⟶ X} {jU : U ⟶ V} {j : U ⟶ X}
variable (hjV : jV ≫ sX = sV) (hjU : jU ≫ sV = sU)
variable (hj : j ≫ sX = sU) (hcomp : jU ≫ jV = j)
variable (hX : Nonempty (FinAffineCover X)) (hV : Nonempty (FinAffineCover V))
variable (hU : Nonempty (FinAffineCover U))

private def supportEnlargeAlong (n : ℤ) :
    H_dR_support hjV hX hV n →ₗ[K] H_dR_support hj hX hU n := by
  subst j
  exact supportEnlarge hjV hjU hX hV hU n

private theorem supportEnlargeAlong_forget (n : ℤ) (z : H_dR_support hjV hX hV n) :
    H_dR_support_to_H_dR hj hX hU n
      (supportEnlargeAlong hjV hjU hj hcomp hX hV hU n z) =
        H_dR_support_to_H_dR hjV hX hV n z := by
  subst j
  exact supportEnlarge_forget hjV hjU hX hV hU n z

end SupportTransport

/-- Enlarge the actual curve support to the common zero locus of the four monic equations. -/
def curveToMonicSupportEnlarge :
    H_dR_support (j := projectiveCurveComplement.ι) (sX := sAmbientP5L)
      rfl hAmbientP5L (hProjectiveOpen projectiveCurveComplement) 12 →ₗ[GenericField]
    H_dR_support (j := monicComplementUnion.ι) (sX := sAmbientP5L)
      rfl hAmbientP5L ⟨monicComplementFourCover⟩ 12 :=
  supportEnlargeAlong (jU := ambientP5L.homOfLE monicComplementUnion_le_curveComplement)
    rfl (by rw [← Category.assoc, Scheme.homOfLE_ι]) rfl
    (ambientP5L.homOfLE_ι monicComplementUnion_le_curveComplement)
    hAmbientP5L (hProjectiveOpen projectiveCurveComplement) ⟨monicComplementFourCover⟩ 12

/-- Support enlargement preserves the underlying ambient de Rham class. -/
theorem curveToMonicSupportEnlarge_forget
    (z : H_dR_support (j := projectiveCurveComplement.ι) (sX := sAmbientP5L)
      rfl hAmbientP5L (hProjectiveOpen projectiveCurveComplement) 12) :
    H_dR_support_to_H_dR (j := monicComplementUnion.ι) (sX := sAmbientP5L)
      rfl hAmbientP5L ⟨monicComplementFourCover⟩ 12 (curveToMonicSupportEnlarge z) =
    H_dR_support_to_H_dR (j := projectiveCurveComplement.ι) (sX := sAmbientP5L)
      rfl hAmbientP5L (hProjectiveOpen projectiveCurveComplement) 12 z :=
  supportEnlargeAlong_forget _ _ _ _ _ _ _ 12 z

section FiniteDeterminantCocycle

variable {A : Type*} [CommRing A] {n : ℕ}

/-- The identity rows and the change-matrix rows, in that order. -/
def matrixUnionRows (M : Matrix (Fin n) (Fin n) A) :
    Matrix (Fin (n + n)) (Fin n) A :=
  fun i ↦ Sum.elim (1 : Matrix (Fin n) (Fin n) A) M (finSumFinEquiv.symm i)

private theorem matrixUnionRows_left (M : Matrix (Fin n) (Fin n) A) (i : Fin n) :
    matrixUnionRows M (finSumFinEquiv (Sum.inl i)) = (1 : Matrix (Fin n) (Fin n) A) i := by
  simp only [matrixUnionRows, Equiv.symm_apply_apply]
  rfl

private theorem matrixUnionRows_right (M : Matrix (Fin n) (Fin n) A) (i : Fin n) :
    matrixUnionRows M (finSumFinEquiv (Sum.inr i)) = M i := by
  simp only [matrixUnionRows, Equiv.symm_apply_apply]
  rfl

theorem matrixUnionRows_mulVec (f m : Fin n → A) (M : Matrix (Fin n) (Fin n) A)
    (hM : M.mulVec f = m) :
    (matrixUnionRows M).mulVec f = Sum.elim f m ∘ finSumFinEquiv.symm := by
  funext i
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  cases i with
  | inl i =>
    change (matrixUnionRows M (finSumFinEquiv (Sum.inl i))) ⬝ᵥ f = _
    rw [matrixUnionRows_left]
    simpa only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Matrix.mulVec] using
      congrFun (Matrix.one_mulVec f) i
  | inr i =>
    change (matrixUnionRows M (finSumFinEquiv (Sum.inr i))) ⬝ᵥ f = _
    rw [matrixUnionRows_right]
    simpa only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr, Matrix.mulVec] using congrFun hM i

/-- Repeated or reordered rows satisfy the determinant numerator rule too. -/
theorem determinant_submatrix_rows (M : Matrix (Fin n) (Fin n) A) (α : Fin n → Fin n) :
    (M.submatrix α id).det = ((1 : Matrix (Fin n) (Fin n) A).submatrix α id).det * M.det := by
  rw [← Matrix.det_mul]
  erw [Matrix.one_submatrix_mul α (Equiv.refl _) M]
  rfl

/-- The signed maximal minors annihilate every linear combination of the columns.
This is the numerator identity for the mixed-cover Čech cocycle. -/
theorem signed_minors_relation (R : Matrix (Fin (n + 1)) (Fin n) A) (f : Fin n → A) :
    (∑ i : Fin (n + 1), (-1 : A) ^ i.val * (R.mulVec f) i *
      (R.submatrix i.succAbove id).det) = 0 := by
  let N : Matrix (Fin (n + 1)) (Fin (n + 1)) A := fun i ↦ Fin.cases 0 (R i)
  let v : Fin (n + 1) → A := Fin.cases 0 f
  have h := Matrix.det_updateCol_sum N 0 v
  have hvec : (fun k ↦ ∑ i, v i • N k i) = R.mulVec f := by
    funext i
    simp [N, v, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, mul_comm]
  rw [hvec] at h
  have hzero : (N.updateCol 0 (R.mulVec f)).det = 0 := by
    simpa [v] using h
  rw [Matrix.det_succ_column_zero] at hzero
  simpa [Matrix.updateCol, Function.update_apply, Matrix.submatrix, N] using hzero

/-- The elementary partition identity is valid after any ring map making the
chosen new denominator invertible. -/
theorem matrix_partition_of_unity {B : Type*} [CommRing B]
    (f m : Fin n → A) (M : Matrix (Fin n) (Fin n) A) (hM : M.mulVec f = m)
    (φ : A →+* B) (i : Fin n) (hi : IsUnit (φ (m i))) :
    (∑ j, φ (M i j * f j) * Ring.inverse (φ (m i))) = 1 := by
  rw [← Finset.sum_mul, ← map_sum]
  have h := congrArg (fun v ↦ v i) hM
  change (∑ j, M i j * f j) = m i at h
  rw [h, Ring.mul_inverse_cancel _ hi]

private theorem inverse_face_product (m : Fin (n + 1) → A)
    (hm : ∀ i, IsUnit (m i)) (i : Fin (n + 1)) :
    (∏ j : Fin n, Ring.inverse (m (i.succAbove j))) =
      m i * ∏ j : Fin (n + 1), Ring.inverse (m j) := by
  rw [Fin.prod_univ_succAbove _ i, ← mul_assoc, Ring.mul_inverse_cancel _ (hm i), one_mul]

/-- The mixed-cover first-power fractions satisfy the Čech cocycle identity.
Only the denominators of the current intersection must be units. -/
theorem determinant_fraction_cocycle {T : Type*} [AddCommGroup T] [Module A T]
    (R : Matrix (Fin (n + 1)) (Fin n) A) (f : Fin n → A)
    (hm : ∀ i, IsUnit ((R.mulVec f) i)) (ω : T) :
    (∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val •
      (((R.submatrix i.succAbove id).det *
        ∏ j : Fin n, Ring.inverse ((R.mulVec f) (i.succAbove j))) • ω)) = 0 := by
  simp_rw [inverse_face_product _ hm]
  have h := congrArg (fun a : A ↦
    (a * ∏ j : Fin (n + 1), Ring.inverse ((R.mulVec f) j)) • ω)
      (signed_minors_relation R f)
  simp only [zero_mul, zero_smul] at h
  simp_rw [← Int.cast_smul_eq_zsmul A, Int.cast_pow, Int.cast_neg, Int.cast_one,
    ← mul_smul]
  rw [← Finset.sum_smul]
  convert h using 1
  congr 1
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

end FiniteDeterminantCocycle

section PrincipalCechCocycle

variable {K : Type} [CommRing K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K))

private theorem family_inter_le {a b q : ℕ} (V : Fin a → X.Opens) (W : Fin b → X.Opens)
    (ρ : Fin b → Fin a) (hρ : ∀ i, W i ≤ V (ρ i)) (α : Fin (q + 1) → Fin b) :
    opensInter W α ≤ opensInter V (ρ ∘ α) :=
  le_iInf fun j ↦ (opensInter_le W α j).trans (hρ (α j))

/-- Restriction of cochains along an indexed refinement of finite open families. -/
def familyCechRestriction {a b : ℕ} (V : Fin a → X.Opens) (W : Fin b → X.Opens)
    (ρ : Fin b → Fin a) (hρ : ∀ i, W i ≤ V (ρ i)) (p q : ℕ) :
    cechObj s V p q →ₗ[K] cechObj s W p q where
  toFun c α := deRhamSecRes s (family_inter_le V W ρ hρ α) p (c (ρ ∘ α))
  map_add' _ _ := by funext α; exact map_add _ _ _
  map_smul' r c := by funext α; exact map_smul _ r (c (ρ ∘ α))

theorem familyCechRestriction_diff {a b : ℕ} (V : Fin a → X.Opens) (W : Fin b → X.Opens)
    (ρ : Fin b → Fin a) (hρ : ∀ i, W i ≤ V (ρ i)) (p q : ℕ)
    (c : cechObj s V p q) :
    cechDiff s W p q (familyCechRestriction s V W ρ hρ p q c) =
      familyCechRestriction s V W ρ hρ p (q + 1) (cechDiff s V p q c) := by
  funext α
  change (∑ i : Fin (q + 2), (-1 : ℤ) ^ i.val •
    deRhamSecRes s _ p (deRhamSecRes s _ p (c _))) =
    deRhamSecRes s _ p (∑ i : Fin (q + 2), (-1 : ℤ) ^ i.val • deRhamSecRes s _ p (c _))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]
  rfl

/-- The actual map of the fixed-form-degree Čech complexes. -/
def familyCechRestrictionMap {a b : ℕ} (V : Fin a → X.Opens) (W : Fin b → X.Opens)
    (ρ : Fin b → Fin a) (hρ : ∀ i, W i ≤ V (ρ i)) (p : ℕ) :
    KChainMap (cechCohomComplex s V p) (cechCohomComplex s W p) where
  f n := match n with
    | Int.ofNat q => familyCechRestriction s V W ρ hρ p q
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat q => LinearMap.ext (familyCechRestriction_diff s V W ρ hρ p q)
    | Int.negSucc 0 => LinearMap.ext fun _ ↦ by
      change 0 = familyCechRestriction s V W ρ hρ p 0 0
      exact (map_zero _).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ ↦ rfl

private theorem principal_res_isUnit {U : X.Opens} (a : Sec s ⊤)
    (hU : U ≤ X.basicOpen (secToΓ s ⊤ a)) : IsUnit (secRes s (le_top : U ≤ ⊤) a) := by
  have h : IsUnit (secRes s (X.basicOpen_le (secToΓ s ⊤ a)) a) :=
    X.toRingedSpace.isUnit_res_basicOpen (secToΓ s ⊤ a)
  have h' := h.map (secRes s hU).toRingHom
  change IsUnit (secRes s hU (secRes s (X.basicOpen_le (secToΓ s ⊤ a)) a)) at h'
  rw [← AlgHom.comp_apply, secRes_comp] at h'
  exact h'

private def principalFraction {n : ℕ} (U : X.Opens) (d : Fin n → Sec s ⊤)
    (a : Sec s ⊤) {p : ℕ} (ω : deRhamSec s ⊤ p) : deRhamSec s U p :=
  (secRes s (show U ≤ ⊤ from le_top) a *
    ∏ i, Ring.inverse (secRes s (show U ≤ ⊤ from le_top) (d i))) •
    deRhamSecRes s (show U ≤ ⊤ from le_top) p ω

private theorem principalFraction_res {n : ℕ} {U V : X.Opens} (h : U ≤ V)
    (d : Fin n → Sec s ⊤) (a : Sec s ⊤) {p : ℕ} (ω : deRhamSec s ⊤ p)
    (hd : ∀ i, V ≤ X.basicOpen (secToΓ s ⊤ (d i))) :
    deRhamSecRes s h p (principalFraction s V d a ω) = principalFraction s U d a ω := by
  unfold principalFraction
  rw [deRhamSecRes_smul, map_mul, map_prod, deRhamSecRes_comp_apply]
  simp_rw [(principal_res_isUnit s _ (hd _)).map_ringInverse (secRes s h),
    ← AlgHom.comp_apply, secRes_comp]

/-- The maximal-minor first-power cochain on the principal family specified
by the rows of `R`. Taking `R` to consist of the identity rows followed by
the rows of a change matrix gives the finite union-cover construction. -/
def determinantCechCochain {k q : ℕ}
    (R : Matrix (Fin k) (Fin (q + 1)) (Sec s ⊤)) (f : Fin (q + 1) → Sec s ⊤)
    {p : ℕ} (ω : deRhamSec s ⊤ p) :
    cechObj s (basicOpenFam s (R.mulVec f)) p q :=
  fun α ↦ principalFraction s (opensInter (basicOpenFam s (R.mulVec f)) α)
    (fun i ↦ (R.mulVec f) (α i)) (R.submatrix α id).det ω

/-- The first-power fraction with its alternating orientation. -/
def firstPowerCechCochain {q : ℕ} (f : Fin (q + 1) → Sec s ⊤)
    {p : ℕ} (ω : deRhamSec s ⊤ p) : cechObj s (basicOpenFam s f) p q :=
  fun α ↦ principalFraction s (opensInter (basicOpenFam s f) α) (f ∘ α)
    ((1 : Matrix (Fin (q + 1)) (Fin (q + 1)) (Sec s ⊤)).submatrix α id).det ω

/-- On the square new-row subfamily the numerator is multiplied by `det M`,
including on repeated and permuted Čech tuples. -/
theorem determinantCechCochain_square {q : ℕ}
    (M : Matrix (Fin (q + 1)) (Fin (q + 1)) (Sec s ⊤))
    (f : Fin (q + 1) → Sec s ⊤) {p : ℕ} (ω : deRhamSec s ⊤ p) :
    determinantCechCochain s M f ω = firstPowerCechCochain s (M.mulVec f) (M.det • ω) := by
  funext α
  unfold determinantCechCochain firstPowerCechCochain principalFraction
  rw [determinant_submatrix_rows, map_mul, deRhamSecRes_smul, ← mul_smul]
  simp only [Function.comp_apply]
  congr 1
  ring

/-- The first-power determinant construction is an actual algebraic Čech cocycle. -/
theorem determinantCechCochain_closed {k q : ℕ}
    (R : Matrix (Fin k) (Fin (q + 1)) (Sec s ⊤)) (f : Fin (q + 1) → Sec s ⊤)
    {p : ℕ} (ω : deRhamSec s ⊤ p) :
    cechDiff s (basicOpenFam s (R.mulVec f)) p q
      (determinantCechCochain s R f ω) = 0 := by
  funext α
  let V := basicOpenFam s (R.mulVec f)
  let U := opensInter V α
  let φ : Sec s ⊤ →+* Sec s U := (secRes s (show U ≤ ⊤ from le_top)).toRingHom
  let R' : Matrix (Fin (q + 2)) (Fin (q + 1)) (Sec s U) := (R.submatrix α id).map φ
  have hg (i : Fin (q + 2)) : R'.mulVec (φ ∘ f) i = φ ((R.mulVec f) (α i)) := by
    simp [R', Matrix.mulVec, dotProduct, map_sum, map_mul]
  have hu (i : Fin (q + 2)) : IsUnit (φ ((R.mulVec f) (α i))) :=
    principal_res_isUnit s _ (opensInter_le V α i)
  have hc := determinant_fraction_cocycle R' (φ ∘ f)
    (fun i ↦ (hg i).symm ▸ hu i) (deRhamSecRes s (show U ≤ ⊤ from le_top) p ω)
  change (∑ i : Fin (q + 2), (-1 : ℤ) ^ i.val •
    deRhamSecRes s (opensInter_le_face V α i) p
      (principalFraction s (opensInter V (α ∘ i.succAbove))
        (fun j ↦ (R.mulVec f) (α (i.succAbove j)))
        (R.submatrix (α ∘ i.succAbove) id).det ω)) = 0
  have hres (i : Fin (q + 2)) := principalFraction_res s (opensInter_le_face V α i)
    (fun j ↦ (R.mulVec f) (α (i.succAbove j)))
    (R.submatrix (α ∘ i.succAbove) id).det ω
    (fun j ↦ opensInter_le V (α ∘ i.succAbove) j)
  simp_rw [hres]
  have hdet (i : Fin (q + 2)) : (R'.submatrix i.succAbove id).det =
      φ ((R.submatrix (α ∘ i.succAbove) id).det) := by
    exact (φ.map_det _).symm
  simp_rw [hg, hdet] at hc
  exact hc

theorem firstPowerCechCochain_closed {q : ℕ} (f : Fin (q + 1) → Sec s ⊤)
    {p : ℕ} (ω : deRhamSec s ⊤ p) :
    cechDiff s (basicOpenFam s f) p q (firstPowerCechCochain s f ω) = 0 := by
  have h := determinantCechCochain_closed s
    (1 : Matrix (Fin (q + 1)) (Fin (q + 1)) (Sec s ⊤)) f ω
  unfold determinantCechCochain at h
  erw [Matrix.one_mulVec] at h
  exact h

/-- Restricting the determinant cocycle selects the corresponding matrix rows. -/
theorem determinantCechCochain_restrict {a b q : ℕ}
    (R : Matrix (Fin a) (Fin (q + 1)) (Sec s ⊤))
    (S : Matrix (Fin b) (Fin (q + 1)) (Sec s ⊤)) (f : Fin (q + 1) → Sec s ⊤)
    (ρ : Fin b → Fin a) (hrows : ∀ i, R (ρ i) = S i)
    (hρ : ∀ i, basicOpenFam s (S.mulVec f) i ≤ basicOpenFam s (R.mulVec f) (ρ i))
    {p : ℕ} (ω : deRhamSec s ⊤ p) :
    familyCechRestriction s (basicOpenFam s (R.mulVec f)) (basicOpenFam s (S.mulVec f))
      ρ hρ p q (determinantCechCochain s R f ω) = determinantCechCochain s S f ω := by
  funext α
  change deRhamSecRes s _ p (principalFraction s _ _ _ ω) = principalFraction s _ _ _ ω
  erw [principalFraction_res s _ _ _ ω
    (fun j ↦ opensInter_le (basicOpenFam s (R.mulVec f)) (ρ ∘ α) j)]
  have hd : (fun j ↦ (R.mulVec f) (ρ (α j))) = (fun j ↦ (S.mulVec f) (α j)) := by
    funext j
    exact congrArg (fun r ↦ r ⬝ᵥ f) (hrows (α j))
  have hn : R.submatrix (ρ ∘ α) id = S.submatrix α id := by
    ext i j
    exact congrFun (hrows (α i)) j
  simp only [Function.comp_apply]
  rw [hd, hn]

/-- The class of the finite maximal-minor cocycle in the existing Čech complex. -/
def determinantCechClass {k q : ℕ}
    (R : Matrix (Fin k) (Fin (q + 1)) (Sec s ⊤)) (f : Fin (q + 1) → Sec s ⊤)
    {p : ℕ} (ω : deRhamSec s ⊤ p) :
    (cechCohomComplex s (basicOpenFam s (R.mulVec f)) p).H (q : ℤ) :=
  (cechCohomComplex s (basicOpenFam s (R.mulVec f)) p).mkH (q : ℤ)
    (determinantCechCochain s R f ω) (determinantCechCochain_closed s R f ω)

/-- The class of an oriented first-power principal fraction. -/
def firstPowerCechClass {q : ℕ} (f : Fin (q + 1) → Sec s ⊤)
    {p : ℕ} (ω : deRhamSec s ⊤ p) :
    (cechCohomComplex s (basicOpenFam s f) p).H (q : ℤ) :=
  (cechCohomComplex s (basicOpenFam s f) p).mkH (q : ℤ)
    (firstPowerCechCochain s f ω) (firstPowerCechCochain_closed s f ω)

theorem determinantCechClass_square {q : ℕ}
    (M : Matrix (Fin (q + 1)) (Fin (q + 1)) (Sec s ⊤))
    (f : Fin (q + 1) → Sec s ⊤) {p : ℕ} (ω : deRhamSec s ⊤ p) :
    determinantCechClass s M f ω = firstPowerCechClass s (M.mulVec f) (M.det • ω) := by
  unfold determinantCechClass firstPowerCechClass
  congr 1
  exact determinantCechCochain_square s M f ω

theorem determinantCechClass_restrict {a b q : ℕ}
    (R : Matrix (Fin a) (Fin (q + 1)) (Sec s ⊤))
    (S : Matrix (Fin b) (Fin (q + 1)) (Sec s ⊤)) (f : Fin (q + 1) → Sec s ⊤)
    (ρ : Fin b → Fin a) (hrows : ∀ i, R (ρ i) = S i)
    (hρ : ∀ i, basicOpenFam s (S.mulVec f) i ≤ basicOpenFam s (R.mulVec f) (ρ i))
    {p : ℕ} (ω : deRhamSec s ⊤ p) :
    (familyCechRestrictionMap s (basicOpenFam s (R.mulVec f)) (basicOpenFam s (S.mulVec f))
      ρ hρ p).mapH (q : ℤ) (determinantCechClass s R f ω) = determinantCechClass s S f ω := by
  unfold determinantCechClass
  erw [KChainMap.mapH_mkH]
  congr 1
  exact determinantCechCochain_restrict s R S f ρ hrows hρ ω

private theorem matrix_row_open_le {a b n : ℕ}
    (R : Matrix (Fin a) (Fin n) (Sec s ⊤)) (S : Matrix (Fin b) (Fin n) (Sec s ⊤))
    (f : Fin n → Sec s ⊤) (ρ : Fin b → Fin a) (hrows : ∀ i, R (ρ i) = S i) (i : Fin b) :
    basicOpenFam s (S.mulVec f) i ≤ basicOpenFam s (R.mulVec f) (ρ i) := by
  have hg : S.mulVec f i = R.mulVec f (ρ i) := congrArg (fun r ↦ r ⬝ᵥ f) (hrows i).symm
  exact le_of_eq (congrArg (fun a ↦ X.basicOpen (secToΓ s ⊤ a)) hg)

/-- Adding the new matrix rows does not change the union of the old principal opens. -/
theorem matrixUnion_basicOpenSup {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (Sec s ⊤)) (f : Fin n → Sec s ⊤) :
    basicOpenSup s ((matrixUnionRows M).mulVec f) = basicOpenSup s f := by
  apply le_antisymm
  · exact basicOpenSup_le_of_span_le s _ _ (span_range_mulVec_le _ _)
  · apply iSup_le
    intro i
    have hg : (matrixUnionRows M).mulVec f (finSumFinEquiv (Sum.inl i)) = f i := by
      have h := congrFun (matrixUnionRows_mulVec f (M.mulVec f) M rfl)
        (finSumFinEquiv (Sum.inl i))
      simpa only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl] using h
    exact (le_of_eq (congrArg (fun a ↦ X.basicOpen (secToΓ s ⊤ a)) hg.symm)).trans
      (le_iSup (fun j ↦ X.basicOpen (secToΓ s ⊤ ((matrixUnionRows M).mulVec f j))) _)

/-- The old principal subfamily is recovered by restricting the one finite
union-cover class along the identity rows. -/
theorem matrixUnionCechClass_old {q : ℕ}
    (M : Matrix (Fin (q + 1)) (Fin (q + 1)) (Sec s ⊤))
    (f : Fin (q + 1) → Sec s ⊤) {p : ℕ} (ω : deRhamSec s ⊤ p) :
    (familyCechRestrictionMap s (basicOpenFam s ((matrixUnionRows M).mulVec f))
      (basicOpenFam s ((1 : Matrix (Fin (q + 1)) (Fin (q + 1)) (Sec s ⊤)).mulVec f))
      (fun i ↦ finSumFinEquiv (Sum.inl i))
      (matrix_row_open_le s _ _ f _ (matrixUnionRows_left M)) p).mapH (q : ℤ)
        (determinantCechClass s (matrixUnionRows M) f ω) =
      determinantCechClass s (1 : Matrix (Fin (q + 1)) (Fin (q + 1)) (Sec s ⊤)) f ω :=
  determinantCechClass_restrict s _ _ f _ (matrixUnionRows_left M) _ ω

/-- The new principal subfamily is the other restriction of the same finite
union-cover class. Its cochain is `determinantCechCochain_square`. -/
theorem matrixUnionCechClass_new {q : ℕ}
    (M : Matrix (Fin (q + 1)) (Fin (q + 1)) (Sec s ⊤))
    (f : Fin (q + 1) → Sec s ⊤) {p : ℕ} (ω : deRhamSec s ⊤ p) :
    (familyCechRestrictionMap s (basicOpenFam s ((matrixUnionRows M).mulVec f))
      (basicOpenFam s (M.mulVec f)) (fun i ↦ finSumFinEquiv (Sum.inr i))
      (matrix_row_open_le s _ _ f _ (matrixUnionRows_right M)) p).mapH (q : ℤ)
        (determinantCechClass s (matrixUnionRows M) f ω) =
      firstPowerCechClass s (M.mulVec f) (M.det • ω) :=
  (determinantCechClass_restrict s _ _ f _ (matrixUnionRows_right M) _ ω).trans
    (determinantCechClass_square s M f ω)

end PrincipalCechCocycle

end QcrGysinBTGlobalSupportEnlarge

#print axioms QcrGysinBTGlobalSupportEnlarge.monicComplementUnion_le_curveComplement
#print axioms QcrGysinBTGlobalSupportEnlarge.curveToMonicSupportEnlarge
#print axioms QcrGysinBTGlobalSupportEnlarge.curveToMonicSupportEnlarge_forget
#print axioms QcrGysinBTGlobalSupportEnlarge.determinant_fraction_cocycle
#print axioms QcrGysinBTGlobalSupportEnlarge.determinantCechCochain_closed
#print axioms QcrGysinBTGlobalSupportEnlarge.determinantCechCochain_square
#print axioms QcrGysinBTGlobalSupportEnlarge.matrixUnionCechClass_old
#print axioms QcrGysinBTGlobalSupportEnlarge.matrixUnionCechClass_new

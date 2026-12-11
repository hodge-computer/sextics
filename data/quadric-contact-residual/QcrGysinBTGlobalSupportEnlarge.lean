import Proposal.QcrGysinBTGlobalBridge

/-!
# QcrGysinBTGlobalSupportEnlarge

Consolidated module combining: `QcrGysinBTGlobalSupportEnlarge`, `QcrGysinBTGlobalEnlargeDet`.
-/

set_option autoImplicit false

section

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

end

end

section

/-!
# Canonical determinant restriction and support enlargement

Under affine top-form vanishing, the mixed identity-and-matrix-row cocycle
proves the determinant law for canonical de Rham restriction and positive
supported connecting classes. The degree-seven, four-normal specialization
uses ambient form vanishing and the explicit logarithmic right-cup cochain.

The monic support has the two projection opens as an excision neighbourhood.
The supported Mayer–Vietoris boundary, inverse excision and the monic
forget-support equivalence construct `δ_MV` on the coherent overlap presentation.

The image of the overlap fraction under `δ_MV` and its comparison with the
actual global supported divisor Gysin class remain unproved. In particular,
this module does not export the global `hbridge` theorem.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeComputer.CechDeRham
open QcrSymbols
open QcrGysinBT QcrGysinBTFinal QcrGysinBTTheorem
open QcrGysinBTGlobalBridge QcrGysinBTGlobalBridgeSeal
open QcrGysinBTGlobalSupportEnlarge

attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] KChainMap.mapH KComplex.fibMap KComplex.fibProj
attribute [local irreducible] H_dR_support_equiv H_dR_equiv pullbackChainMap
attribute [local irreducible] sAmbientP5L ambientToProjective
attribute [local irreducible] projectiveCurveComplement projectiveHypersurfaceComplement

namespace QcrGysinBTGlobalEnlargeDet

section Connecting

variable {K : Type} [CommRing K] {X V U : Scheme}
variable [X.IsSeparated] [V.IsSeparated] [U.IsSeparated]
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sV : V ⟶ Spec (CommRingCat.of K)}
variable {sU : U ⟶ Spec (CommRingCat.of K)} {jV : V ⟶ X} {jU : U ⟶ V}
variable (hjV : jV ≫ sX = sV) (hjU : jU ≫ sV = sU)
variable (hX : Nonempty (FinAffineCover X)) (hV : Nonempty (FinAffineCover V))
variable (hU : Nonempty (FinAffineCover U))
variable (CX : FinAffineCover X) (CV : FinAffineCover V) (CU : FinAffineCover U)
variable (ρV : Fin CV.m → Fin CX.m) (hρV : ∀ i, CV.open_ i ≤ jV ⁻¹ᵁ CX.open_ (ρV i))
variable (ρU : Fin CU.m → Fin CV.m) (hρU : ∀ i, CU.open_ i ≤ jU ⁻¹ᵁ CV.open_ (ρU i))

/-- Support enlargement on compatible covers commutes with the canonical positive connecting map. -/
theorem supportEnlargeOfCovers_connecting (n : ℤ) (b : H_dR sV hV (n - 1)) :
    supportEnlargeOfCovers hjV hjU hX hV hU CX CV CU ρV hρV ρU hρU n
      (H_dR_support_connecting hjV hX hV n b) =
    H_dR_support_connecting (j := jU ≫ jV)
      (by rw [Category.assoc, hjV, hjU]) hX hU n
      (H_dR_pullback hjU hU hV (n - 1) b) := by
  unfold supportEnlargeOfCovers
  rw [supportMapOfCovers_connecting]
  rw [H_dR_pullback_eq_pullbackChainMap hjU hU hV CU CV ρU hρU]
  rfl

/-- The canonical support enlargement commutes with the canonical connecting map. -/
theorem supportEnlarge_connecting (n : ℤ) (b : H_dR sV hV (n - 1)) :
    supportEnlarge hjV hjU hX hV hU n (H_dR_support_connecting hjV hX hV n b) =
    H_dR_support_connecting (j := jU ≫ jV)
      (by rw [Category.assoc, hjV, hjU]) hX hU n
      (H_dR_pullback hjU hU hV (n - 1) b) :=
  supportEnlargeOfCovers_connecting hjV hjU hX hV hU _ _ _ _ _ _ _ n b

end Connecting

section PositiveConnecting

variable {K : Type} [CommRing K] {X V U : Scheme}
variable [X.IsSeparated] [V.IsSeparated] [U.IsSeparated]
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sV : V ⟶ Spec (CommRingCat.of K)}
variable {sU : U ⟶ Spec (CommRingCat.of K)} {jV : V ⟶ X} {jU : U ⟶ V} {j : U ⟶ X}
variable (hjV : jV ≫ sX = sV) (hjU : jU ≫ sV = sU)
variable (hX : Nonempty (FinAffineCover X)) (hV : Nonempty (FinAffineCover V))
variable (hU : Nonempty (FinAffineCover U))

/-- The positive connecting map with an explicit source-degree identification. -/
def connectingAt (i n : ℤ) (hi : i = n - 1) :
    H_dR sV hV i →ₗ[K] H_dR_support hjV hX hV n := by
  subst i
  exact H_dR_support_connecting hjV hX hV n

/-- The canonical positive connecting map, indexed by its source degree. -/
def positiveConnecting (n : ℤ) :
    H_dR sV hV n →ₗ[K] H_dR_support hjV hX hV (n + 1) :=
  connectingAt hjV hX hV n (n + 1) (by omega)

/-- Support enlargement with the composite complement immersion identified explicitly. -/
def supportEnlargeAlong (hj : j ≫ sX = sU) (hcomp : jU ≫ jV = j) (n : ℤ) :
    H_dR_support hjV hX hV n →ₗ[K] H_dR_support hj hX hU n := by
  subst j
  exact supportEnlarge hjV hjU hX hV hU n

private theorem supportEnlargeAlong_connectingAt
    (hj : j ≫ sX = sU) (hcomp : jU ≫ jV = j) (i n : ℤ) (hi : i = n - 1)
    (b : H_dR sV hV i) :
    supportEnlargeAlong hjV hjU hX hV hU hj hcomp n (connectingAt hjV hX hV i n hi b) =
      connectingAt hj hX hU i n hi (H_dR_pullback hjU hU hV i b) := by
  subst i
  subst j
  exact supportEnlarge_connecting hjV hjU hX hV hU n b

/-- Naturality of the positive connecting map with an identified composite immersion. -/
theorem supportEnlargeAlong_positiveConnecting
    (hj : j ≫ sX = sU) (hcomp : jU ≫ jV = j) (n : ℤ) (b : H_dR sV hV n) :
    supportEnlargeAlong hjV hjU hX hV hU hj hcomp (n + 1)
      (positiveConnecting hjV hX hV n b) =
      positiveConnecting hj hX hU n (H_dR_pullback hjU hU hV n b) :=
  supportEnlargeAlong_connectingAt hjV hjU hX hV hU hj hcomp n (n + 1) _ b

end PositiveConnecting

section FamilyPullback

variable {K : Type} [CommRing K] {X Y : Scheme}
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {g : X ⟶ Y} (hg : g ≫ sY = sX)
variable {a b : ℕ} (V : Fin a → Y.Opens) (W : Fin b → X.Opens)
variable (ρ : Fin b → Fin a) (hρ : ∀ i, W i ≤ g ⁻¹ᵁ V (ρ i))

include hρ in
private theorem familyPullback_inter_le {q : ℕ} (α : Fin (q + 1) → Fin b) :
    opensInter W α ≤ g ⁻¹ᵁ opensInter V (ρ ∘ α) := by
  intro x hx
  exact (mem_opensInter V (ρ ∘ α) (g x)).mpr
    (fun i ↦ hρ (α i) ((mem_opensInter W α x).mp hx i))

/-- Pullback of differential-form Čech cochains on arbitrary finite open families. -/
def familyCechPullback (p q : ℕ) : cechObj sY V p q →ₗ[K] cechObj sX W p q where
  toFun c α := deRhamMap (secPullback hg (familyPullback_inter_le V W ρ hρ α)) p
    (c (ρ ∘ α))
  map_add' _ _ := by funext α; exact map_add _ _ _
  map_smul' r c := by funext α; exact map_smul _ r (c (ρ ∘ α))

private theorem secRes_pullback {U₁ U₂ : X.Opens} {V₁ V₂ : Y.Opens}
    (hU : U₁ ≤ U₂) (hV : V₁ ≤ V₂)
    (h₁ : U₁ ≤ g ⁻¹ᵁ V₁) (h₂ : U₂ ≤ g ⁻¹ᵁ V₂) :
    (secRes sX hU).comp (secPullback hg h₂) =
      (secPullback hg h₁).comp (secRes sY hV) :=
  AlgHom.ext fun r ↦ congrArg (fun ψ : Γ(Y, V₂) ⟶ Γ(X, U₁) ↦ ψ.hom r)
    ((g.appLE_map h₂ (homOfLE hU).op).trans
      (g.map_appLE h₁ (homOfLE hV).op).symm)

theorem familyCechPullback_diff (p q : ℕ) (c : cechObj sY V p q) :
    cechDiff sX W p q (familyCechPullback hg V W ρ hρ p q c) =
      familyCechPullback hg V W ρ hρ p (q + 1) (cechDiff sY V p q c) := by
  funext α
  change (∑ i : Fin (q + 2), (-1 : ℤ) ^ i.val •
    deRhamSecRes sX _ p (deRhamMap (secPullback hg _) p (c _))) =
    deRhamMap (secPullback hg _) p (∑ i : Fin (q + 2), (-1 : ℤ) ^ i.val •
      deRhamSecRes sY _ p (c _))
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul]
  congr 1
  change ((deRhamMap (secRes sX (opensInter_le_face W α i)) p).comp
    (deRhamMap (secPullback hg
      (familyPullback_inter_le V W ρ hρ (α ∘ i.succAbove))) p))
        (c (ρ ∘ α ∘ i.succAbove)) =
    ((deRhamMap (secPullback hg (familyPullback_inter_le V W ρ hρ α)) p).comp
      (deRhamMap (secRes sY (opensInter_le_face V (ρ ∘ α) i)) p))
        (c (ρ ∘ α ∘ i.succAbove))
  rw [← deRhamMap_comp, ← deRhamMap_comp, secRes_pullback]

end FamilyPullback

section ClosedFamilyPullback

variable {K : Type} [CommRing K] {X Y : Scheme}
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {g : X ⟶ Y} (hg : g ≫ sY = sX)
variable {a : ℕ} (V : Fin a → Y.Opens) (C : FinAffineCover X)
variable (ρ : Fin C.m → Fin a) (hρ : ∀ i, C.open_ i ≤ g ⁻¹ᵁ V (ρ i))

/-- A finite-family cocycle closed for both differentials gives a total cocycle
on any affine cover refining its pullback. -/
def familyClosedCechPullback {p q : ℕ} (c : cechObj sY V p q)
    (hc : cechDiff sY V p q c = 0)
    (hd : ∀ α, deRhamDiff K (Sec sY (opensInter V α)) p (c α) = 0) :
    ClosedCech sX C p q where
  val := familyCechPullback hg V C.open_ ρ hρ p q c
  cech_closed := (familyCechPullback_diff hg V C.open_ ρ hρ p q c).trans
    ((congrArg (familyCechPullback hg V C.open_ ρ hρ p (q + 1)) hc).trans (map_zero _))
  deRham_closed := funext fun α ↦
    (deRhamMap_diff (secPullback hg (familyPullback_inter_le V C.open_ ρ hρ α)) p
      (c (ρ ∘ α))).symm.trans
        ((congrArg (deRhamMap (secPullback hg
          (familyPullback_inter_le V C.open_ ρ hρ α)) (p + 1)) (hd (ρ ∘ α))).trans
            (map_zero _))

end ClosedFamilyPullback

section TotalPullback

attribute [local semireducible] cechDeRhamComplex cechDeRhamBicomplex pullbackChainMap

variable {K : Type} [CommRing K] {X Y : Scheme}
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {g : X ⟶ Y} (hg : g ≫ sY = sX)
variable (C : FinAffineCover X) (D : FinAffineCover Y)
variable (ρ : Fin C.m → Fin D.m) (hρ : ∀ i, C.open_ i ≤ g ⁻¹ᵁ D.open_ (ρ i))

/-- Pullback of a closed single-bidegree representative in total cohomology. -/
theorem closedCech_toTotalClass_pullback {p q : ℕ}
    (c : ClosedCech sY D p q) (d : ClosedCech sX C p q)
    (hcd : familyCechPullback hg D.open_ C.open_ ρ hρ p q c.val = d.val) :
    (pullbackChainMap hg C D ρ hρ).mapH (Int.ofNat (p + q)) c.toTotalClass =
      d.toTotalClass := by
  unfold ClosedCech.toTotalClass
  rw [KChainMap.mapH_mkH]
  congr 1
  funext i j h α
  change deRhamMap (secPullback hg _) i
    ((cechDeRhamBicomplex sY D).totSingle rfl c.val i j h (ρ ∘ α)) =
      (cechDeRhamBicomplex sX C).totSingle rfl d.val i j h α
  by_cases hi : i = p
  · subst i
    have hj : j = q := by have := h.down; omega
    subst j
    simp only [KBicomplex.totSingle, ↓reduceDIte]
    exact congrFun hcd α
  · simp only [KBicomplex.totSingle, dite_eq_right_iff.mpr (fun h ↦ (hi h).elim)]
    exact map_zero _

/-- Negation of a closed single-bidegree representative. -/
def closedCechNeg {p q : ℕ} (c : ClosedCech sY D p q) : ClosedCech sY D p q where
  val := -c.val
  cech_closed := by rw [map_neg, c.cech_closed, neg_zero]
  deRham_closed := by rw [map_neg, c.deRham_closed, neg_zero]

private theorem closedCechNeg_toTotal {p q : ℕ} (c : ClosedCech sY D p q) :
    (closedCechNeg D c).toTotal = -c.toTotal := by
  funext i j h
  change (cechDeRhamBicomplex sY D).totSingle rfl (-c.val) i j h =
    -((cechDeRhamBicomplex sY D).totSingle rfl c.val i j h)
  by_cases hi : i = p
  · subst i
    have hj : j = q := by have := h.down; omega
    subst j
    simp only [KBicomplex.totSingle, ↓reduceDIte]
    rfl
  · simp only [KBicomplex.totSingle, dite_eq_right_iff.mpr (fun h ↦ (hi h).elim), neg_zero]

/-- Negation commutes with insertion into total cohomology. -/
theorem closedCechNeg_toTotalClass {p q : ℕ} (c : ClosedCech sY D p q) :
    (closedCechNeg D c).toTotalClass = -c.toTotalClass := by
  unfold ClosedCech.toTotalClass
  change (cechDeRhamComplex sY D).mkH _ (closedCechNeg D c).toTotal _ =
    (cechDeRhamComplex sY D).mkH _ (-c.toTotal) _
  congr 1
  exact closedCechNeg_toTotal D c

end TotalPullback

section AffineFamilies

variable {K : Type} [CommRing K] {X : Scheme} [X.IsSeparated]
variable (s : X ⟶ Spec (CommRingCat.of K))
variable {p q a : ℕ}

/-- At top form degree every cochain on an affine family is de Rham closed. -/
theorem affineFamily_deRham_closed
    (hTopZero : ∀ U : X.Opens, IsAffineOpen U → Subsingleton (deRhamSec s U (p + 1)))
    (V : Fin a → X.Opens) (hV : ∀ i, IsAffineOpen (V i)) (c : cechObj s V p q)
    (α : Fin (q + 1) → Fin a) :
    deRhamDiff K (Sec s (opensInter V α)) p (c α) = 0 :=
  (hTopZero _ (IsAffineOpen.iInf fun i ↦ hV (α i))).elim _ _

variable (U : X.Opens) (V : Fin a → X.Opens)
variable (hVle : ∀ i, V i ≤ U) (hVaff : ∀ i, IsAffineOpen (V i))
variable (hcov : ⨆ i, V i = U)

/-- A closed family cochain, realized on the corresponding affine cover of its union. -/
def familyClosedOn (c : cechObj s V p q) (hc : cechDiff s V p q c = 0)
    (hd : ∀ α, deRhamDiff K (Sec s (opensInter V α)) p (c α) = 0) :
    ClosedCech (U.ι ≫ s) (FinAffineCover.ofOpensFamily V hVle hVaff hcov) p q :=
  familyClosedCechPullback rfl V (FinAffineCover.ofOpensFamily V hVle hVaff hcov)
    id (fun _ ↦ le_rfl) c hc hd

/-- The canonical de Rham class of a family cochain on its union. -/
def familyDeRhamClass (hU : Nonempty (FinAffineCover U.toScheme))
    (c : cechObj s V p q) (hc : cechDiff s V p q c = 0)
    (hd : ∀ α, deRhamDiff K (Sec s (opensInter V α)) p (c α) = 0) :
    H_dR (U.ι ≫ s) hU (Int.ofNat (p + q)) :=
  H_dR_equiv _ hU (FinAffineCover.ofOpensFamily V hVle hVaff hcov) _
    (familyClosedOn s U V hVle hVaff hcov c hc hd).toTotalClass

end AffineFamilies

section FamilyRestriction

private theorem appLE_of_hom_eq {A B : Scheme} {f g : A ⟶ B} (h : f = g)
    (V : B.Opens) (W : A.Opens) (hf : W ≤ f ⁻¹ᵁ V) (hg : W ≤ g ⁻¹ᵁ V) :
    f.appLE V W hf = g.appLE V W hg := by
  subst g
  rfl

variable {K : Type} [CommRing K] {X : Scheme} [X.IsSeparated]
variable (s : X ⟶ Spec (CommRingCat.of K))
variable {a b p q : ℕ} {U T : X.Opens}
variable (hTU : T ≤ U) (V : Fin a → X.Opens) (W : Fin b → X.Opens)
variable (hVle : ∀ i, V i ≤ U) (hVaff : ∀ i, IsAffineOpen (V i))
variable (hVcov : ⨆ i, V i = U)
variable (hWle : ∀ i, W i ≤ T) (hWaff : ∀ i, IsAffineOpen (W i))
variable (hWcov : ⨆ i, W i = T)
variable (ρ : Fin b → Fin a) (hρ : ∀ i, W i ≤ V (ρ i))

include hρ in
omit [X.IsSeparated] in
private theorem familyCover_restriction_le (i : Fin b) :
    (FinAffineCover.ofOpensFamily W hWle hWaff hWcov).open_ i ≤
      X.homOfLE hTU ⁻¹ᵁ (FinAffineCover.ofOpensFamily V hVle hVaff hVcov).open_ (ρ i) := by
  change T.ι ⁻¹ᵁ W i ≤ X.homOfLE hTU ⁻¹ᵁ (U.ι ⁻¹ᵁ V (ρ i))
  rw [← Scheme.Hom.comp_preimage, Scheme.homOfLE_ι]
  exact T.ι.preimage_mono (hρ i)

/-- Restriction between unions agrees with restriction of the original family cochains. -/
theorem familyDeRhamClass_restrict
    (hU : Nonempty (FinAffineCover U.toScheme))
    (hT : Nonempty (FinAffineCover T.toScheme))
    (c : cechObj s V p q) (hc : cechDiff s V p q c = 0)
    (hd : ∀ α, deRhamDiff K (Sec s (opensInter V α)) p (c α) = 0)
    (d : cechObj s W p q) (hce : cechDiff s W p q d = 0)
    (hde : ∀ α, deRhamDiff K (Sec s (opensInter W α)) p (d α) = 0)
    (hcd : familyCechRestriction s V W ρ hρ p q c = d) :
    H_dR_pullback (f := X.homOfLE hTU)
      (by rw [← Category.assoc, Scheme.homOfLE_ι]) hT hU (Int.ofNat (p + q))
      (familyDeRhamClass s U V hVle hVaff hVcov hU c hc hd) =
      familyDeRhamClass s T W hWle hWaff hWcov hT d hce hde := by
  rw [H_dR_pullback_eq_pullbackChainMap _ hT hU
    (FinAffineCover.ofOpensFamily W hWle hWaff hWcov)
    (FinAffineCover.ofOpensFamily V hVle hVaff hVcov) ρ
    (familyCover_restriction_le hTU V W hVle hVaff hVcov hWle hWaff hWcov ρ hρ)]
  simp only [familyDeRhamClass, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  apply congrArg (H_dR_equiv _ hT _ _)
  apply closedCech_toTotalClass_pullback
  funext α
  have hα := congrFun hcd α
  change deRhamSecRes s _ p (c (ρ ∘ α)) = d α at hα
  change deRhamMap (secPullback _ _) p (deRhamMap (secPullback (f := U.ι) rfl _) p
    (c (ρ ∘ α))) = deRhamMap (secPullback (f := T.ι) rfl _) p (d α)
  rw [← hα, ← deRhamMap_comp_apply, ← deRhamMap_comp_apply]
  apply congrArg (fun φ ↦ deRhamMap φ p (c (ρ ∘ α)))
  ext x
  change (U.ι.appLE _ _ _ ≫ (X.homOfLE hTU).appLE _ _ _).hom x =
    (X.presheaf.map _ ≫ T.ι.appLE _ _ _).hom x
  rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.map_appLE]
  exact congrArg (fun ψ : Γ(X, opensInter V (ρ ∘ α)) ⟶
    Γ(T.toScheme, opensInter (FinAffineCover.ofOpensFamily W hWle hWaff hWcov).open_ α) ↦
      ψ.hom x) (appLE_of_hom_eq (X.homOfLE_ι hTU) _ _ _ _)

end FamilyRestriction

section TopFamilies

variable {K : Type} [CommRing K] {X : Scheme} [X.IsSeparated]
variable (s : X ⟶ Spec (CommRingCat.of K)) {p q : ℕ}
variable (hTopZero : ∀ U : X.Opens, IsAffineOpen U → Subsingleton (deRhamSec s U (p + 1)))

/-- Canonical total class of a top-form Čech cocycle on an affine family. -/
def topFamilyDeRhamClass {a : ℕ} (U : X.Opens) (V : Fin a → X.Opens)
    (hVaff : ∀ i, IsAffineOpen (V i)) (hcov : ⨆ i, V i = U)
    (hU : Nonempty (FinAffineCover U.toScheme))
    (c : cechObj s V p q) (hc : cechDiff s V p q c = 0) :
    H_dR (U.ι ≫ s) hU (Int.ofNat (p + q)) :=
  familyDeRhamClass s U V (fun i ↦ (le_iSup V i).trans hcov.le) hVaff hcov hU c hc
    (affineFamily_deRham_closed s hTopZero V hVaff c)

/-- The canonical restriction law for top-form family representatives. -/
theorem topFamilyDeRhamClass_restrict {a b : ℕ} {U T : X.Opens} (hTU : T ≤ U)
    (V : Fin a → X.Opens) (W : Fin b → X.Opens)
    (hVaff : ∀ i, IsAffineOpen (V i)) (hVcov : ⨆ i, V i = U)
    (hWaff : ∀ i, IsAffineOpen (W i)) (hWcov : ⨆ i, W i = T)
    (ρ : Fin b → Fin a) (hρ : ∀ i, W i ≤ V (ρ i))
    (hU : Nonempty (FinAffineCover U.toScheme))
    (hT : Nonempty (FinAffineCover T.toScheme))
    (c : cechObj s V p q) (hc : cechDiff s V p q c = 0)
    (d : cechObj s W p q) (hd : cechDiff s W p q d = 0)
    (hcd : familyCechRestriction s V W ρ hρ p q c = d) :
    H_dR_pullback (f := X.homOfLE hTU)
      (by rw [← Category.assoc, Scheme.homOfLE_ι]) hT hU (Int.ofNat (p + q))
      (topFamilyDeRhamClass s hTopZero U V hVaff hVcov hU c hc) =
      topFamilyDeRhamClass s hTopZero T W hWaff hWcov hT d hd :=
  familyDeRhamClass_restrict s hTU V W _ hVaff hVcov _ hWaff hWcov ρ hρ hU hT c hc
    _ d hd _ hcd

/-- Changing the affine family on the same union preserves its canonical class. -/
theorem topFamilyDeRhamClass_refine {a b : ℕ} (U : X.Opens)
    (V : Fin a → X.Opens) (W : Fin b → X.Opens)
    (hVaff : ∀ i, IsAffineOpen (V i)) (hVcov : ⨆ i, V i = U)
    (hWaff : ∀ i, IsAffineOpen (W i)) (hWcov : ⨆ i, W i = U)
    (ρ : Fin b → Fin a) (hρ : ∀ i, W i ≤ V (ρ i))
    (hU : Nonempty (FinAffineCover U.toScheme))
    (c : cechObj s V p q) (hc : cechDiff s V p q c = 0)
    (d : cechObj s W p q) (hd : cechDiff s W p q d = 0)
    (hcd : familyCechRestriction s V W ρ hρ p q c = d) :
    topFamilyDeRhamClass s hTopZero U V hVaff hVcov hU c hc =
      topFamilyDeRhamClass s hTopZero U W hWaff hWcov hU d hd := by
  have h := topFamilyDeRhamClass_restrict s hTopZero (le_refl U)
    V W hVaff hVcov hWaff hWcov ρ hρ hU hU c hc d hd hcd
  simpa only [Scheme.homOfLE_rfl, H_dR_pullback_id, LinearMap.id_apply] using h

/-- The canonical de Rham class of the oriented first-power fraction. -/
def firstPowerDeRhamClass (hTop : IsAffineOpen (⊤ : X.Opens))
    (f : Fin (q + 1) → Sec s ⊤)
    (hU : Nonempty (FinAffineCover (basicOpenSup s f).toScheme))
    (ω : deRhamSec s ⊤ p) :
    H_dR ((basicOpenSup s f).ι ≫ s) hU (Int.ofNat (p + q)) :=
  topFamilyDeRhamClass s hTopZero (basicOpenSup s f) (basicOpenFam s f)
    (fun i ↦ hTop.basicOpen (secToΓ s ⊤ (f i))) rfl hU
    (firstPowerCechCochain s f ω) (firstPowerCechCochain_closed s f ω)

/-- The first-power fraction as a closed cochain on the usual principal cover. -/
def firstPowerClosedCech (hTop : IsAffineOpen (⊤ : X.Opens))
    (f : Fin (q + 1) → Sec s ⊤) (ω : deRhamSec s ⊤ p) :
    ClosedCech ((basicOpenSup s f).ι ≫ s) (basicOpenCover s hTop f) p q :=
  familyClosedCechPullback rfl (basicOpenFam s f) (basicOpenCover s hTop f)
    id (fun _ ↦ le_rfl) (firstPowerCechCochain s f ω) (firstPowerCechCochain_closed s f ω)
    (affineFamily_deRham_closed s hTopZero (basicOpenFam s f)
      (fun i ↦ hTop.basicOpen (secToΓ s ⊤ (f i))) (firstPowerCechCochain s f ω))

/-- The principal-cover representative gives the same canonical class. -/
theorem firstPowerDeRhamClass_eq (hTop : IsAffineOpen (⊤ : X.Opens))
    (f : Fin (q + 1) → Sec s ⊤)
    (hU : Nonempty (FinAffineCover (basicOpenSup s f).toScheme)) (ω : deRhamSec s ⊤ p) :
    firstPowerDeRhamClass s hTopZero hTop f hU ω =
      H_dR_equiv _ hU (basicOpenCover s hTop f) _
        (firstPowerClosedCech s hTopZero hTop f ω).toTotalClass := rfl

end TopFamilies

section DeterminantLaw

private theorem unionRows_left {A : Type} [CommRing A] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) A) (i : Fin n) :
    matrixUnionRows M (finSumFinEquiv (Sum.inl i)) = (1 : Matrix (Fin n) (Fin n) A) i := by
  simp only [matrixUnionRows, Equiv.symm_apply_apply]
  rfl

private theorem unionRows_right {A : Type} [CommRing A] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) A) (i : Fin n) :
    matrixUnionRows M (finSumFinEquiv (Sum.inr i)) = M i := by
  simp only [matrixUnionRows, Equiv.symm_apply_apply]
  rfl

private theorem rowOpen_le {K : Type} [CommRing K] {X : Scheme}
    (s : X ⟶ Spec (CommRingCat.of K)) {a b n : ℕ}
    (R : Matrix (Fin a) (Fin n) (Sec s ⊤)) (S : Matrix (Fin b) (Fin n) (Sec s ⊤))
    (f : Fin n → Sec s ⊤) (ρ : Fin b → Fin a) (hrows : ∀ i, R (ρ i) = S i) (i : Fin b) :
    basicOpenFam s (S.mulVec f) i ≤ basicOpenFam s (R.mulVec f) (ρ i) :=
  le_of_eq (congrArg (fun a ↦ X.basicOpen (secToΓ s ⊤ a))
    (congrArg (fun r ↦ r ⬝ᵥ f) (hrows i).symm))

variable {K : Type} [CommRing K] {X : Scheme} [X.IsSeparated]
variable (s : X ⟶ Spec (CommRingCat.of K)) (hTop : IsAffineOpen (⊤ : X.Opens))
variable {p q : ℕ}
variable (hTopZero : ∀ U : X.Opens, IsAffineOpen U → Subsingleton (deRhamSec s U (p + 1)))
variable (M : Matrix (Fin (q + 1)) (Fin (q + 1)) (Sec s ⊤))
variable (f : Fin (q + 1) → Sec s ⊤)

omit [X.IsSeparated] in
/-- The inclusion of principal complements attached to an arbitrary square matrix. -/
theorem matrixComplement_le : basicOpenSup s (M.mulVec f) ≤ basicOpenSup s f :=
  basicOpenSup_le_of_span_le s _ _ (span_range_mulVec_le M f)

/-- Canonical restriction multiplies the first-power numerator by the determinant.
No invertibility or regular-sequence hypothesis on the matrix is needed. -/
theorem firstPowerDeRhamClass_det
    (hF : Nonempty (FinAffineCover (basicOpenSup s f).toScheme))
    (hM : Nonempty (FinAffineCover (basicOpenSup s (M.mulVec f)).toScheme))
    (ω : deRhamSec s ⊤ p) :
    H_dR_pullback (f := X.homOfLE (matrixComplement_le s M f))
      (by rw [← Category.assoc, Scheme.homOfLE_ι]) hM hF (Int.ofNat (p + q))
      (firstPowerDeRhamClass s hTopZero hTop f hF ω) =
      firstPowerDeRhamClass s hTopZero hTop (M.mulVec f) hM (M.det • ω) := by
  let R := matrixUnionRows M
  let V := basicOpenFam s (R.mulVec f)
  have hVaff (i) : IsAffineOpen (V i) := hTop.basicOpen (secToΓ s ⊤ (R.mulVec f i))
  have hVcov : ⨆ i, V i = basicOpenSup s f := matrixUnion_basicOpenSup s M f
  have hold (hρ : ∀ i, basicOpenFam s
      ((1 : Matrix (Fin (q + 1)) (Fin (q + 1)) (Sec s ⊤)).mulVec f) i ≤
        V (finSumFinEquiv (Sum.inl i))) := determinantCechCochain_restrict s R
    (1 : Matrix (Fin (q + 1)) (Fin (q + 1)) (Sec s ⊤)) f
    (fun i ↦ finSumFinEquiv (Sum.inl i)) (unionRows_left M) hρ ω
  have hOld : ∀ i, basicOpenFam s f i ≤ V (finSumFinEquiv (Sum.inl i)) := by
    simpa only [Matrix.one_mulVec] using rowOpen_le s R
      (1 : Matrix (Fin (q + 1)) (Fin (q + 1)) (Sec s ⊤)) f _ (unionRows_left M)
  have hold' : familyCechRestriction s V (basicOpenFam s f)
      (fun i ↦ finSumFinEquiv (Sum.inl i)) hOld p q
      (determinantCechCochain s R f ω) = firstPowerCechCochain s f ω := by
    unfold determinantCechCochain at hold
    erw [Matrix.one_mulVec] at hold
    exact hold hOld
  have hOldClass := topFamilyDeRhamClass_refine s hTopZero (basicOpenSup s f)
    V (basicOpenFam s f) hVaff hVcov
    (fun i ↦ hTop.basicOpen (secToΓ s ⊤ (f i))) rfl
    (fun i ↦ finSumFinEquiv (Sum.inl i)) hOld hF
    (determinantCechCochain s R f ω) (determinantCechCochain_closed s R f ω)
    (firstPowerCechCochain s f ω) (firstPowerCechCochain_closed s f ω) hold'
  change topFamilyDeRhamClass s hTopZero (basicOpenSup s f) V hVaff hVcov hF
    (determinantCechCochain s R f ω) (determinantCechCochain_closed s R f ω) =
      firstPowerDeRhamClass s hTopZero hTop f hF ω at hOldClass
  rw [← hOldClass]
  exact topFamilyDeRhamClass_restrict s hTopZero (matrixComplement_le s M f)
    V (basicOpenFam s (M.mulVec f)) hVaff hVcov
    (fun i ↦ hTop.basicOpen (secToΓ s ⊤ (M.mulVec f i))) rfl
    (fun i ↦ finSumFinEquiv (Sum.inr i)) (rowOpen_le s R M f _ (unionRows_right M)) hF hM
    (determinantCechCochain s R f ω) (determinantCechCochain_closed s R f ω)
    (firstPowerCechCochain s (M.mulVec f) (M.det • ω))
    (firstPowerCechCochain_closed s (M.mulVec f) (M.det • ω))
    ((determinantCechCochain_restrict s R M f _ (unionRows_right M) _ ω).trans
      (determinantCechCochain_square s M f ω))

end DeterminantLaw

section PrincipalSupport

variable {K : Type} [CommRing K] {X : Scheme} [X.IsSeparated]
variable (s : X ⟶ Spec (CommRingCat.of K))

/-- Canonical enlargement between the supports complementary to two principal unions. -/
def principalSupportEnlarge {a b : ℕ} (f : Fin a → Sec s ⊤) (m : Fin b → Sec s ⊤)
    (hle : basicOpenSup s m ≤ basicOpenSup s f)
    (hX : Nonempty (FinAffineCover X))
    (hF : Nonempty (FinAffineCover (basicOpenSup s f).toScheme))
    (hM : Nonempty (FinAffineCover (basicOpenSup s m).toScheme)) (n : ℤ) :
    H_dR_support (j := (basicOpenSup s f).ι) (sX := s) rfl hX hF n →ₗ[K]
      H_dR_support (j := (basicOpenSup s m).ι) (sX := s) rfl hX hM n :=
  supportEnlargeAlong (jU := X.homOfLE hle) rfl
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) hX hF hM rfl (X.homOfLE_ι hle) n

variable {p q : ℕ}
variable (hTopZero : ∀ U : X.Opens, IsAffineOpen U → Subsingleton (deRhamSec s U (p + 1)))
variable (hTop : IsAffineOpen (⊤ : X.Opens))

/-- The canonical positive connecting class of the first-power fraction. -/
def firstPowerSupportClass (f : Fin (q + 1) → Sec s ⊤)
    (hX : Nonempty (FinAffineCover X))
    (hF : Nonempty (FinAffineCover (basicOpenSup s f).toScheme))
    (ω : deRhamSec s ⊤ p) :
    H_dR_support (j := (basicOpenSup s f).ι) (sX := s) rfl hX hF (Int.ofNat (p + q) + 1) :=
  positiveConnecting rfl hX hF (Int.ofNat (p + q))
    (firstPowerDeRhamClass s hTopZero hTop f hF ω)

/-- The determinant numerator law in canonical supported de Rham cohomology.
The right side is the positive connecting class, with no extra sign. -/
theorem firstPowerSupportClass_det
    (M : Matrix (Fin (q + 1)) (Fin (q + 1)) (Sec s ⊤)) (f : Fin (q + 1) → Sec s ⊤)
    (hX : Nonempty (FinAffineCover X))
    (hF : Nonempty (FinAffineCover (basicOpenSup s f).toScheme))
    (hM : Nonempty (FinAffineCover (basicOpenSup s (M.mulVec f)).toScheme))
    (ω : deRhamSec s ⊤ p) :
    principalSupportEnlarge s f (M.mulVec f) (matrixComplement_le s M f)
      hX hF hM (Int.ofNat (p + q) + 1)
      (firstPowerSupportClass s hTopZero hTop f hX hF ω) =
      firstPowerSupportClass s hTopZero hTop (M.mulVec f) hX hM (M.det • ω) := by
  unfold principalSupportEnlarge firstPowerSupportClass
  rw [supportEnlargeAlong_positiveConnecting, firstPowerDeRhamClass_det s hTop hTopZero M f]

/-- The canonical restriction law with the new denominator tuple named explicitly. -/
theorem firstPowerDeRhamClass_of_mulVec
    (f m : Fin (q + 1) → Sec s ⊤)
    (M : Matrix (Fin (q + 1)) (Fin (q + 1)) (Sec s ⊤)) (hrel : M.mulVec f = m)
    (hF : Nonempty (FinAffineCover (basicOpenSup s f).toScheme))
    (hM : Nonempty (FinAffineCover (basicOpenSup s m).toScheme))
    (ω : deRhamSec s ⊤ p) :
    H_dR_pullback (f := X.homOfLE
      (basicOpenSup_le_of_span_le s m f (hrel ▸ span_range_mulVec_le M f)))
      (by rw [← Category.assoc, Scheme.homOfLE_ι]) hM hF (Int.ofNat (p + q))
      (firstPowerDeRhamClass s hTopZero hTop f hF ω) =
      firstPowerDeRhamClass s hTopZero hTop m hM (M.det • ω) := by
  subst m
  exact firstPowerDeRhamClass_det s hTop hTopZero M f hF hM ω

/-- The supported determinant law with an explicit matrix relation `M f = m`. -/
theorem firstPowerSupportClass_of_mulVec
    (f m : Fin (q + 1) → Sec s ⊤)
    (M : Matrix (Fin (q + 1)) (Fin (q + 1)) (Sec s ⊤)) (hrel : M.mulVec f = m)
    (hX : Nonempty (FinAffineCover X))
    (hF : Nonempty (FinAffineCover (basicOpenSup s f).toScheme))
    (hM : Nonempty (FinAffineCover (basicOpenSup s m).toScheme))
    (ω : deRhamSec s ⊤ p) :
    principalSupportEnlarge s f m
      (basicOpenSup_le_of_span_le s m f (hrel ▸ span_range_mulVec_le M f))
      hX hF hM (Int.ofNat (p + q) + 1)
      (firstPowerSupportClass s hTopZero hTop f hX hF ω) =
      firstPowerSupportClass s hTopZero hTop m hX hM (M.det • ω) := by
  subst m
  exact firstPowerSupportClass_det s hTopZero hTop M f hX hF hM ω

end PrincipalSupport

section FourNormalForms

open QcrGysinBTCoherentGysin

variable {K A B : Type} [CommRing K] [CommRing A] [CommRing B]
variable [Algebra K A] [Algebra K B]

/-- Repeated and permuted normal tuples carry the same determinant orientation
as the first-power Čech cochain. -/
theorem normalWedge_reindex (f : Fin 4 → A) (α : Fin 4 → Fin 4) :
    normalWedge (K := K) (f ∘ α) =
      ((1 : Matrix (Fin 4) (Fin 4) A).submatrix α id).det • normalWedge (K := K) f := by
  have h := wedge_linearCombination
    (fun i ↦ KaehlerDifferential.D K A (f i))
    ((1 : Matrix (Fin 4) (Fin 4) A).submatrix α id)
  simpa [normalWedge, Module.Basis.constr_apply, Matrix.submatrix, Matrix.one_apply] using h

/-- The ordered normal numerator commutes with restriction of scalars and functions. -/
theorem normalWedge_map (φ : A →ₐ[K] B) (f : Fin 4 → A) :
    deRhamMap φ 4 (normalWedge (K := K) f) = normalWedge (K := K) (φ ∘ f) := by
  simp only [normalWedge, deRhamMap_ιMulti, kaehlerMap_D, Function.comp_apply]

private theorem normalWedge_reindex_map (φ : A →ₐ[K] B) (f : Fin 4 → A)
    (α : Fin 4 → Fin 4) :
    normalWedge (K := K) (φ ∘ f ∘ α) =
      φ (((1 : Matrix (Fin 4) (Fin 4) A).submatrix α id).det) •
        deRhamMap φ 4 (normalWedge (K := K) f) := by
  have h := congrArg (deRhamMap φ 4) (normalWedge_reindex (K := K) f α)
  simpa only [normalWedge_map, deRhamMap_smul, Function.comp_assoc] using h

/-- The logarithmic form on every ordered Čech tuple is its first-power fraction. -/
theorem regularImmersionTheta_tuple (φ : A →ₐ[K] B) (f : Fin 4 → A)
    (α : Fin 4 → Fin 4) (t : Fin 4 → Bˣ) (ht : ∀ i, (t i : B) = φ (f (α i))) :
    regularImmersionTheta (K := K) t =
      (φ (((1 : Matrix (Fin 4) (Fin 4) A).submatrix α id).det) *
        ∏ i, Ring.inverse (φ (f (α i)))) •
          deRhamMap φ 4 (normalWedge (K := K) f) := by
  rw [regularImmersionTheta_eq]
  change (∏ i, (↑((t i)⁻¹) : B)) • normalWedge (K := K) (fun i ↦ (t i : B)) = _
  have he : (fun i ↦ (t i : B)) = φ ∘ f ∘ α := funext ht
  rw [he, normalWedge_reindex_map, smul_smul]
  simp only [← Ring.inverse_unit, ht, mul_comm]

/-- The local total-cup sign is `-1`; the normals-first wedge becomes the
ambient-first numerator without a further sign. -/
theorem fourNormalCup_tuple (φ : A →ₐ[K] B) (f : Fin 4 → A)
    (α : Fin 4 → Fin 4) (t : Fin 4 → Bˣ) (ht : ∀ i, (t i : B) = φ (f (α i)))
    (θ : deRhamModule K A 3) :
    -deRhamWedge K B 4 3 (regularImmersionTheta (K := K) t) (deRhamMap φ 3 θ) =
      -((φ (((1 : Matrix (Fin 4) (Fin 4) A).submatrix α id).det) *
        ∏ i, Ring.inverse (φ (f (α i)))) •
          deRhamMap φ 7 (deRhamWedge K A 3 4 θ (normalWedge f))) := by
  rw [regularImmersionTheta_tuple φ f α t ht, map_smul, LinearMap.smul_apply,
    normalWedge_map]
  have hc : deRhamWedge K B 4 3 (normalWedge (φ ∘ f)) (deRhamMap φ 3 θ) =
      deRhamWedge K B 3 4 (deRhamMap φ 3 θ) (normalWedge (φ ∘ f)) :=
    four_wedge_three_comm _ _
  rw [hc, ← normalWedge_map, ← deRhamMap_wedge]

end FourNormalForms

section FractionPullback

variable {K : Type} [CommRing K] {X Y : Scheme}
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {g : Y ⟶ X} (hg : g ≫ sX = sY)

private theorem principalSection_isUnit (f : Sec sX ⊤) {U : X.Opens}
    (hU : U ≤ X.basicOpen (secToΓ sX ⊤ f)) :
    IsUnit (secRes sX (le_top : U ≤ ⊤) f) := by
  have h : IsUnit (secRes sX (X.basicOpen_le (secToΓ sX ⊤ f)) f) :=
    X.toRingedSpace.isUnit_res_basicOpen (secToΓ sX ⊤ f)
  have h' := h.map (secRes sX hU).toRingHom
  change IsUnit (secRes sX hU (secRes sX _ f)) at h'
  rw [← AlgHom.comp_apply, secRes_comp] at h'
  exact h'

private theorem secPullback_secRes_top (U : X.Opens) (W : Y.Opens)
    (h : W ≤ g ⁻¹ᵁ U) :
    (secPullback hg h).comp (secRes sX (le_top : U ≤ ⊤)) =
      secPullback hg (le_preimage_top g W) := by
  ext x
  change (X.presheaf.map _ ≫ g.appLE _ _ _).hom x = (g.appLE _ _ _).hom x
  rw [Scheme.Hom.map_appLE]

/-- The pulled-back oriented fraction on an arbitrary refining affine cover. -/
theorem firstPowerCech_pullback_apply {p q : ℕ} (f : Fin (q + 1) → Sec sX ⊤)
    (C : FinAffineCover Y) (ρ : Fin C.m → Fin (q + 1))
    (hρ : ∀ i, C.open_ i ≤ g ⁻¹ᵁ basicOpenFam sX f (ρ i))
    (ω : deRhamSec sX ⊤ p) (α : Fin (q + 1) → Fin C.m) :
    familyCechPullback hg (basicOpenFam sX f) C.open_ ρ hρ p q
        (firstPowerCechCochain sX f ω) α =
      let φ := secPullback hg (le_preimage_top g (C.inter α))
      (φ (((1 : Matrix (Fin (q + 1)) (Fin (q + 1)) (Sec sX ⊤)).submatrix (ρ ∘ α) id).det) *
        ∏ i, Ring.inverse (φ (f (ρ (α i))))) • deRhamMap φ p ω := by
  let U := opensInter (basicOpenFam sX f) (ρ ∘ α)
  let ψ := secPullback hg (familyPullback_inter_le (basicOpenFam sX f) C.open_ ρ hρ α)
  let φ := secPullback hg (le_preimage_top g (C.inter α))
  have hcomp : ψ.comp (secRes sX (le_top : U ≤ ⊤)) = φ :=
    secPullback_secRes_top hg U (C.inter α) _
  change deRhamMap ψ p
    ((secRes sX (le_top : U ≤ ⊤)
      (((1 : Matrix (Fin (q + 1)) (Fin (q + 1)) (Sec sX ⊤)).submatrix (ρ ∘ α) id).det) *
      ∏ i, Ring.inverse (secRes sX (le_top : U ≤ ⊤) (f (ρ (α i))))) •
        deRhamSecRes sX (le_top : U ≤ ⊤) p ω) = _
  rw [deRhamMap_smul, map_mul, map_prod]
  have hu (i : Fin (q + 1)) : IsUnit (secRes sX (le_top : U ≤ ⊤) (f (ρ (α i)))) :=
    principalSection_isUnit _ (opensInter_le (basicOpenFam sX f) (ρ ∘ α) i)
  simp_rw [(hu _).map_ringInverse ψ, ← AlgHom.comp_apply, hcomp]
  rw [← deRhamMap_comp_apply, hcomp]

end FractionPullback

section LocalCupCochain

open QcrGysinBTCoherentGysin

variable {K : Type} [Field K] [CharZero K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K)) (hTop : IsAffineOpen (⊤ : X.Opens))
variable (f : Fin 4 → Sec s ⊤)

/-- The single `(7,3)` term of the local four-normal right cup. -/
def localFourNormalCupCochain (θ : deRhamSec s ⊤ 3) :
    cechObj ((basicOpenSup s f).ι ≫ s) (basicOpenCover s hTop f).open_ 7 3 :=
  fun α ↦ -deRhamWedge K (Sec ((basicOpenSup s f).ι ≫ s)
      ((basicOpenCover s hTop f).inter α)) 4 3
    ((localRegularImmersionCech s hTop f).val α)
    (deRhamMap (secPullback (f := (basicOpenSup s f).ι) rfl
      (le_preimage_top _ ((basicOpenCover s hTop f).inter α))) 3 θ)

omit [CharZero K] in
private theorem localNormalUnit_value (α : Fin 4 → Fin 4) (i : Fin 4) :
    (logarithmicCechUnit ((basicOpenSup s f).ι ≫ s) (basicOpenCover s hTop f)
      (principalComplementGenerators s f) (principalComplementGenerators_isUnit s hTop f) α i :
        Sec ((basicOpenSup s f).ι ≫ s) ((basicOpenCover s hTop f).inter α)) =
      secPullback (f := (basicOpenSup s f).ι) rfl
        (le_preimage_top _ ((basicOpenCover s hTop f).inter α)) (f (α i)) := by
  rw [logarithmicCechUnit_val]
  change ((basicOpenSup s f).ι.appLE ⊤ ⊤ _ ≫
    (basicOpenSup s f).toScheme.presheaf.map _).hom (f (α i)) =
      ((basicOpenSup s f).ι.appLE ⊤ ((basicOpenCover s hTop f).inter α) _).hom (f (α i))
  rw [Scheme.Hom.appLE_map]

/-- On the actual principal complement cover, the local right-cup cochain is
the negative oriented first-power fraction. -/
theorem localFourNormalCupCochain_eq (θ : deRhamSec s ⊤ 3) :
    localFourNormalCupCochain s hTop f θ =
      -familyCechPullback (g := (basicOpenSup s f).ι) rfl (basicOpenFam s f)
        (basicOpenCover s hTop f).open_ id (fun _ ↦ le_rfl) 7 3
        (firstPowerCechCochain s f (deRhamWedge K (Sec s ⊤) 3 4 θ (normalWedge f))) := by
  funext α
  have h := firstPowerCech_pullback_apply rfl f (basicOpenCover s hTop f) id
    (fun _ ↦ le_rfl) (deRhamWedge K (Sec s ⊤) 3 4 θ (normalWedge f)) α
  have hc := fourNormalCup_tuple _ f α _ (localNormalUnit_value s hTop f α) θ
  exact hc.trans (congrArg Neg.neg h).symm

variable [X.IsSeparated]
variable (hTopZero : ∀ U : X.Opens, IsAffineOpen U → Subsingleton (deRhamSec s U 8))

/-- Top-form vanishing makes the explicit local right-cup cochain a total cocycle. -/
def localFourNormalCupClosed (θ : deRhamSec s ⊤ 3) :
    ClosedCech ((basicOpenSup s f).ι ≫ s) (basicOpenCover s hTop f) 7 3 where
  val := localFourNormalCupCochain s hTop f θ
  cech_closed := (congrArg (cechDiff _ (basicOpenCover s hTop f).open_ 7 3)
    (localFourNormalCupCochain_eq s hTop f θ)).trans
      (closedCechNeg _ (firstPowerClosedCech s hTopZero hTop f
        (deRhamWedge K (Sec s ⊤) 3 4 θ (normalWedge f)))).cech_closed
  deRham_closed := (congrArg (cechDeRhamDH _ (basicOpenCover s hTop f) 7 3)
    (localFourNormalCupCochain_eq s hTop f θ)).trans
      (closedCechNeg _ (firstPowerClosedCech s hTopZero hTop f
        (deRhamWedge K (Sec s ⊤) 3 4 θ (normalWedge f)))).deRham_closed

private theorem localFourNormalCupClosed_eq (θ : deRhamSec s ⊤ 3) :
    localFourNormalCupClosed s hTop f hTopZero θ =
      closedCechNeg _ (firstPowerClosedCech s hTopZero hTop f
        (deRhamWedge K (Sec s ⊤) 3 4 θ (normalWedge f))) :=
  ClosedCech.ext (localFourNormalCupCochain_eq s hTop f θ)

/-- The positive supported class of the explicit local right-cup representative. -/
def localFourNormalCupSupportClass
    (hX : Nonempty (FinAffineCover X))
    (hF : Nonempty (FinAffineCover (basicOpenSup s f).toScheme)) (θ : deRhamSec s ⊤ 3) :
    H_dR_support (j := (basicOpenSup s f).ι) (sX := s) rfl hX hF 11 :=
  positiveConnecting rfl hX hF 10
    (H_dR_equiv _ hF (basicOpenCover s hTop f) 10
      (localFourNormalCupClosed s hTop f hTopZero θ).toTotalClass)

/-- The supported local right cup is the negative positive-connecting fraction. -/
theorem localFourNormalCupSupportClass_eq
    (hX : Nonempty (FinAffineCover X))
    (hF : Nonempty (FinAffineCover (basicOpenSup s f).toScheme)) (θ : deRhamSec s ⊤ 3) :
    localFourNormalCupSupportClass s hTop f hTopZero hX hF θ =
      -firstPowerSupportClass s hTopZero hTop f hX hF
        (deRhamWedge K (Sec s ⊤) 3 4 θ (normalWedge f)) := by
  unfold localFourNormalCupSupportClass firstPowerSupportClass
  rw [localFourNormalCupClosed_eq, closedCechNeg_toTotalClass, map_neg, map_neg,
    firstPowerDeRhamClass_eq]
  rfl

end LocalCupCochain

section AmbientChart

open QcrGysinBTGlobalBridgeClose QcrGysinBTCoherentGysin

/-- The top-form hypothesis on every affine open of an ambient chart. -/
theorem ambientChart_topZero (W : ambientP5L.Opens) :
    ∀ U : W.toScheme.Opens, IsAffineOpen U →
      Subsingleton (deRhamSec (W.ι ≫ sAmbientP5L) U (7 + 1)) :=
  fun _ hU ↦ ambientOpenAffine_forms_subsingleton W hU 8 (by decide)

/-- Four-normal determinant law on any affine ambient chart, including the cup unit.
The numerator is the ordered form `θ ∧ df₀ ∧ df₁ ∧ df₂ ∧ df₃`. -/
theorem ambientChart_fourNormal_det (W : ambientP5L.Opens)
    (hTop : IsAffineOpen (⊤ : W.toScheme.Opens))
    (f m : Fin 4 → Sec (W.ι ≫ sAmbientP5L) ⊤)
    (M : Matrix (Fin 4) (Fin 4) (Sec (W.ι ≫ sAmbientP5L) ⊤)) (hrel : M.mulVec f = m)
    (hW : Nonempty (FinAffineCover W.toScheme))
    (hF : Nonempty (FinAffineCover (basicOpenSup (W.ι ≫ sAmbientP5L) f).toScheme))
    (hM : Nonempty (FinAffineCover (basicOpenSup (W.ι ≫ sAmbientP5L) m).toScheme))
    (θ : deRhamSec (W.ι ≫ sAmbientP5L) ⊤ 3) :
    principalSupportEnlarge (W.ι ≫ sAmbientP5L) f m
      (basicOpenSup_le_of_span_le _ m f (hrel ▸ span_range_mulVec_le M f)) hW hF hM 11
      ((localCupUnit : GenericField) •
        firstPowerSupportClass (W.ι ≫ sAmbientP5L) (ambientChart_topZero W) hTop f hW hF
          (deRhamWedge GenericField (Sec (W.ι ≫ sAmbientP5L) ⊤) 3 4 θ (normalWedge f))) =
      (localCupUnit : GenericField) •
        firstPowerSupportClass (W.ι ≫ sAmbientP5L) (ambientChart_topZero W) hTop m hW hM
          (M.det • deRhamWedge GenericField (Sec (W.ι ≫ sAmbientP5L) ⊤) 3 4 θ (normalWedge f)) := by
  rw [map_smul]
  exact congrArg ((localCupUnit : GenericField) • ·)
    (firstPowerSupportClass_of_mulVec (p := 7) (q := 3) _ (ambientChart_topZero W) hTop
      f m M hrel hW hF hM _)

/-- Support enlargement of the explicit local four-normal right cup, with its
positive connecting representative and the prescribed unit `localCupUnit = -1`. -/
theorem ambientChart_localCup_det (W : ambientP5L.Opens)
    (hTop : IsAffineOpen (⊤ : W.toScheme.Opens))
    (f m : Fin 4 → Sec (W.ι ≫ sAmbientP5L) ⊤)
    (M : Matrix (Fin 4) (Fin 4) (Sec (W.ι ≫ sAmbientP5L) ⊤)) (hrel : M.mulVec f = m)
    (hW : Nonempty (FinAffineCover W.toScheme))
    (hF : Nonempty (FinAffineCover (basicOpenSup (W.ι ≫ sAmbientP5L) f).toScheme))
    (hM : Nonempty (FinAffineCover (basicOpenSup (W.ι ≫ sAmbientP5L) m).toScheme))
    (θ : deRhamSec (W.ι ≫ sAmbientP5L) ⊤ 3) :
    principalSupportEnlarge (W.ι ≫ sAmbientP5L) f m
      (basicOpenSup_le_of_span_le _ m f (hrel ▸ span_range_mulVec_le M f)) hW hF hM 11
      (localFourNormalCupSupportClass (W.ι ≫ sAmbientP5L) hTop f (ambientChart_topZero W)
        hW hF θ) =
      (localCupUnit : GenericField) •
        firstPowerSupportClass (W.ι ≫ sAmbientP5L) (ambientChart_topZero W) hTop m hW hM
          (M.det • deRhamWedge GenericField (Sec (W.ι ≫ sAmbientP5L) ⊤) 3 4 θ (normalWedge f)) := by
  rw [localFourNormalCupSupportClass_eq, map_neg, localCupUnit_val, neg_one_smul]
  exact congrArg Neg.neg
    (firstPowerSupportClass_of_mulVec (p := 7) (q := 3) _ (ambientChart_topZero W) hTop
      f m M hrel hW hF hM _)

end AmbientChart

section MayerVietoris

variable {K : Type} [CommRing K]

/-- Positive two-open Mayer–Vietoris boundary: connect on the second open,
invert excision on horizontal fibers, then project to the global complex. -/
def mayerVietorisConnecting (S : KChainSquare K) (hS : S.comparison.IsQuasiIso) (n : ℤ) :
    S.D.H n →ₗ[K] S.A.H (n + 1) :=
  ((KComplex.fibProj S.f).mapH (n + 1)).comp
    (((hS.equiv (n + 1)).symm.toLinearMap).comp (KComplex.fibBoundary S.k n))

variable {X Y : Scheme} [X.IsSeparated] [Y.IsSeparated]
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {U V : X.Opens} {U' V' : Y.Opens}
variable {QX : ExcisionCoverQuad U V} {QY : ExcisionCoverQuad U' V'}

/-- The supported Mayer–Vietoris boundary in canonical supported cohomology.
Its only geometric inputs are the two actual open covers of the pair. -/
def supportedMayerVietorisConnecting (E : SupportExcisionCoverMap sX sY QX QY)
    (hX : U ⊔ V = ⊤) (hY : U' ⊔ V' = ⊤) (n : ℤ) :
    E.OverlapClass n →ₗ[K] E.GlobalClass (n + 1) :=
  (E.globalEquiv (n + 1)).toLinearMap.comp
    ((mayerVietorisConnecting E.chainMap.fiber
      (E.chainMap.fiber_comparison_isQuasiIso
        (QX.comparison_isQuasiIso sX hX) (QY.comparison_isQuasiIso sY hY)) n).comp
      (E.overlapEquiv n).symm.toLinearMap)

variable {L : Type} [DistribLattice L] {D E : AffineOpenCoverSystem X L}

/-- Mayer–Vietoris for the coherent covers of a pair of open subschemes. -/
def supportSystemMayerVietorisConnecting (j : D.Inclusion E)
    (s : X ⟶ Spec (CommRingCat.of K)) (U V : L) (n : ℤ) :
    j.Support s (U ⊓ V) n →ₗ[K] j.Support s (U ⊔ V) (n + 1) :=
  (j.supportEquiv s (U ⊔ V) (n + 1)).toLinearMap.comp
    ((mayerVietorisConnecting ((j.chainMap s).fiber.square U V)
      ((j.chainMap s).fiber_excision (D.restrictionSystem_excision s)
        (E.restrictionSystem_excision s) U V) n).comp
      (j.supportEquiv s (U ⊓ V) n).symm.toLinearMap)

/-- Excision with the complement written as an open of the neighbourhood. -/
def openComplementExcision (s : X ⟶ Spec (CommRingCat.of K))
    (U V : X.Opens) (hcov : U ⊔ V = ⊤)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme))
    (hV : Nonempty (FinAffineCover V.toScheme))
    (hI : Nonempty (FinAffineCover (U ⊓ V).toScheme))
    (hW : Nonempty (FinAffineCover (V.ι ⁻¹ᵁ U).toScheme)) (n : ℤ) :
    H_dR_support (j := U.ι) (sX := s) rfl hX hU n ≃ₗ[K]
      H_dR_support (j := (V.ι ⁻¹ᵁ U).ι) (sX := V.ι ≫ s) rfl hV hW n := by
  let W := V.ι ⁻¹ᵁ U
  have him : V.ι ''ᵁ W = U ⊓ V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm]
  let e : W.toScheme ≅ (U ⊓ V).toScheme := (V.ι.isoImage W).trans (X.isoOfEq him)
  have he : e.hom ≫ (U ⊓ V).ι = W.ι ≫ V.ι := by
    simp only [e, Iso.trans_hom, Category.assoc, Scheme.isoOfEq_hom_ι, Scheme.Hom.isoImage_hom_ι]
  have hs : e.hom ≫ X.homOfLE (inf_le_right : U ⊓ V ≤ V) = W.ι := by
    apply (cancel_mono V.ι).mp
    rw [Category.assoc, Scheme.homOfLE_ι, he]
  exact (H_dR_support_excision s hcov hX hU hV hI n).trans
    (H_dR_support_iso (sX₁ := V.ι ≫ s) (sX₂ := V.ι ≫ s)
      (sU₁ := W.ι ≫ V.ι ≫ s) (sU₂ := (U ⊓ V).ι ≫ s)
      rfl (by rw [← Category.assoc, Scheme.homOfLE_ι]) (Iso.refl _) e
      (Category.id_comp _) (by rw [← Category.assoc, he, Category.assoc])
      (by simpa only [Iso.refl_hom, Category.comp_id] using hs) hV hV hW hI n)

end MayerVietoris

section MonicExcision

open QcrPfaffianFamily QcrCurveIncidence QcrHypersurfaceResidue QcrCurveSmooth
open QcrGysinBTMonicProjectiveTraceFinal QcrGysinBTMonicProjectiveTraceSeal
open QcrGysinBTGlobalBridgeClose
open QcrGysinClass (projectionOpen projectionForms_map)

private theorem fieldProjectionCoordinates_homogeneous (i : Fin 6) :
    (projectionCoordinates PfaffianField i).IsHomogeneous 1 := by
  fin_cases i <;> dsimp [projectionCoordinates]
  · exact ((MvPolynomial.isHomogeneous_X _ _).add
      (MvPolynomial.isHomogeneous_X _ _)).add (MvPolynomial.isHomogeneous_X _ _)
  · exact ((MvPolynomial.isHomogeneous_X _ _).add
      (MvPolynomial.isHomogeneous_X _ _)).add (MvPolynomial.isHomogeneous_X _ _)
  all_goals exact MvPolynomial.isHomogeneous_X _ _

private def fieldProjectionGraded : ProjGrad PfaffianField 5 →+*ᵍ ProjGrad PfaffianField 5 where
  toRingHom := (projectionPolynomialEquiv PfaffianField).toRingHom
  map_mem {i} {x} hx := by
    change (MvPolynomial.aeval (projectionCoordinates PfaffianField) x).IsHomogeneous i
    simpa only [one_mul] using hx.aeval _ fieldProjectionCoordinates_homogeneous

private def fieldProjectionChange : ProjSpace PfaffianField 5 ⟶ ProjSpace PfaffianField 5 :=
  Proj.map fieldProjectionGraded
    (irrelevant_le_map_of_graded_surj _ (projectionPolynomialEquiv PfaffianField).surjective)

private theorem ambient_projectionOpen (a : Fin 2) :
    ambientP5LIsoProj.hom ⁻¹ᵁ fieldMonicBasicOpen (projectionForms (R := PfaffianField) a) =
      projectivePr5 ⁻¹ᵁ projectionOpen a := by
  have hf : fieldToGeneric ⁻¹ᵁ projectionOpen a =
      fieldMonicBasicOpen (projectionForms (R := PfaffianField) a) := by
    change Proj.basicOpen (ProjGrad PfaffianField 5)
      (coefficientGraded (projectionForms (R := GenericField) a)) = _
    rw [show coefficientGraded (projectionForms (R := GenericField) a) =
      projectionForms (R := PfaffianField) a from projectionForms_map a]
    rfl
  have hi : ambientP5LIsoProj.inv ⁻¹ᵁ (projectivePr5 ⁻¹ᵁ projectionOpen a) =
      fieldMonicBasicOpen (projectionForms (R := PfaffianField) a) := by
    rw [← Scheme.Hom.comp_preimage, ambientP5LIsoProj_inv_projectivePr5, hf]
  have he := congrArg (fun O ↦ ambientP5LIsoProj.hom ⁻¹ᵁ O) hi
  simpa only [← Scheme.Hom.comp_preimage, Iso.hom_inv_id_assoc] using he.symm

private def originalSixOpen (i : Fin 6) : ambientP5L.Opens :=
  ambientP5LIsoProj.hom ⁻¹ᵁ (fieldProjectionChange ⁻¹ᵁ
    Proj.basicOpen (ProjGrad PfaffianField 5) (QcrGysinBTMonicCover.monicCoverPolynomial i))

private theorem originalSixOpen_covers : (⨆ i, originalSixOpen i) = ⊤ := by
  have h : (⨆ i : Fin 6, Proj.basicOpen (ProjGrad PfaffianField 5)
      (QcrGysinBTMonicCover.monicCoverPolynomial i)) = ⊤ :=
    QcrGysinBTMonicCover.monicAffineCover.covers
  unfold originalSixOpen
  rw [← Scheme.Hom.preimage_iSup, ← Scheme.Hom.preimage_iSup,
    h, Scheme.Hom.preimage_top, Scheme.Hom.preimage_top]

private theorem originalSixOpen_left (a : Fin 2) :
    originalSixOpen (Fin.castAdd 4 a) = projectivePr5 ⁻¹ᵁ projectionOpen a := by
  unfold originalSixOpen fieldProjectionChange QcrGysinBTMonicCover.monicCoverPolynomial
  rw [Fin.addCases_left, Proj.map_preimage_basicOpen]
  change ambientP5LIsoProj.hom ⁻¹ᵁ fieldMonicBasicOpen
    (projectionPolynomialEquiv PfaffianField (MvPolynomial.X (Fin.castAdd 4 a))) = _
  rw [projectionPolynomialEquiv_first, ambient_projectionOpen]

private theorem originalSixOpen_right (k : Fin 4) :
    originalSixOpen (Fin.natAdd 2 k) = monicComplementOpen k := by
  unfold originalSixOpen fieldProjectionChange QcrGysinBTMonicCover.monicCoverPolynomial
  rw [Fin.addCases_right, Proj.map_preimage_basicOpen]
  change ambientP5LIsoProj.hom ⁻¹ᵁ fieldMonicBasicOpen (originalMonicHomogPoly k) = _
  exact (monicComplementOpen_eq_preimage k).symm

/-- The two projection opens form an excision neighbourhood of the full monic support. -/
theorem monicComplement_sup_projectionNeighbourhood :
    monicComplementUnion ⊔ projectiveProjectionNeighbourhood = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (show x ∈ ⨆ i, originalSixOpen i from originalSixOpen_covers.symm ▸ trivial)
  refine Fin.addCases (m := 2) (n := 4) (fun a ha ↦ ?_) (fun k hk ↦ ?_) i hi
  · exact Or.inr (le_iSup (fun a : Fin 2 ↦ projectivePr5 ⁻¹ᵁ projectionOpen a) a
      (originalSixOpen_left a ▸ ha))
  · exact Or.inl (le_iSup monicComplementOpen k (originalSixOpen_right k ▸ hk))

/-- The monic complement inside the two-open projection neighbourhood. -/
abbrev projectionMonicComplement : projectiveProjectionNeighbourhood.toScheme.Opens :=
  projectiveProjectionNeighbourhood.ι ⁻¹ᵁ monicComplementUnion

private def projectionMonicComplementCover : FinAffineCover projectionMonicComplement.toScheme :=
  regularImmersionCoverPullbackIso
    (projectiveProjectionNeighbourhood.ι.isoImage projectionMonicComplement)
    (Classical.choice (hProjectiveOpen
      (projectiveProjectionNeighbourhood.ι ''ᵁ projectionMonicComplement)))

/-- Excision of the full monic support to the two projection opens. -/
def monicSupportExcision (n : ℤ) :
    H_dR_support (j := monicComplementUnion.ι) (sX := sAmbientP5L)
      rfl hAmbientP5L ⟨monicComplementFourCover⟩ n ≃ₗ[GenericField]
    H_dR_support (j := projectionMonicComplement.ι)
      (sX := projectiveProjectionNeighbourhood.ι ≫ sAmbientP5L)
      rfl (hProjectiveOpen projectiveProjectionNeighbourhood) ⟨projectionMonicComplementCover⟩ n :=
  openComplementExcision sAmbientP5L monicComplementUnion projectiveProjectionNeighbourhood
    monicComplement_sup_projectionNeighbourhood hAmbientP5L ⟨monicComplementFourCover⟩
    (hProjectiveOpen projectiveProjectionNeighbourhood)
    (hProjectiveOpen (monicComplementUnion ⊓ projectiveProjectionNeighbourhood))
    ⟨projectionMonicComplementCover⟩ n

private abbrev projectionMonicInclusion :=
  finiteAffineSupportInclusion projectiveProjectionCover projectionMonicComplement
    projectionMonicComplementCover

private abbrev projectionLabel (a : Fin 2) := affineChartLabel projectiveProjectionCover a

private theorem projectionLabel_sup : projectionLabel 0 ⊔ projectionLabel 1 = ⊤ := by
  apply le_antisymm le_top
  intro b _
  obtain ⟨i, hi⟩ := b.down.property
  have hb : b ∈ affineChartLabel projectiveProjectionCover i := Finset.singleton_subset_iff.mpr hi
  fin_cases i
  · exact Or.inl hb
  · exact Or.inr hb

/-- The supported degree-eleven group on the overlap of the actual two projection
charts, presented using coherent affine refinements of that overlap. -/
abbrev MonicOverlapSupport :=
  projectionMonicInclusion.Support (projectiveProjectionNeighbourhood.ι ≫ sAmbientP5L)
    (projectionLabel 0 ⊓ projectionLabel 1) 11

/-- The ambient open in the coherent overlap presentation is the actual overlap. -/
theorem monicOverlap_open :
    (affineIntersectionCoverSystem projectiveProjectionCover).open_
      (projectionLabel 0 ⊓ projectionLabel 1) =
      projectiveProjectionCover.open_ (0 : Fin 2) ⊓ projectiveProjectionCover.open_ (1 : Fin 2) := by
  rw [map_inf]
  exact congrArg₂ (· ⊓ ·) (affineIntersection_open_chart projectiveProjectionCover (0 : Fin 2))
    (affineIntersection_open_chart projectiveProjectionCover (1 : Fin 2))

/-- The actual two-open supported Mayer–Vietoris boundary, followed by inverse
excision, lands in the monic-supported degree-twelve ambient group. -/
def monicMayerVietorisConnecting : MonicOverlapSupport →ₗ[GenericField]
    H_dR_support (j := monicComplementUnion.ι) (sX := sAmbientP5L)
      rfl hAmbientP5L ⟨monicComplementFourCover⟩ 12 := by
  let mv := supportSystemMayerVietorisConnecting projectionMonicInclusion
    (projectiveProjectionNeighbourhood.ι ≫ sAmbientP5L) (projectionLabel 0) (projectionLabel 1) 11
  rw [projectionLabel_sup] at mv
  exact (monicSupportExcision 12).symm.toLinearMap.comp
    ((finiteAffineGlobalSupportEquiv projectiveProjectionCover projectionMonicComplement
      projectionMonicComplementCover (projectiveProjectionNeighbourhood.ι ≫ sAmbientP5L)
      (hProjectiveOpen projectiveProjectionNeighbourhood) ⟨projectionMonicComplementCover⟩
      12).toLinearMap.comp mv)

/-- The ambient Mayer–Vietoris map, using the proved monic forget-support equivalence. -/
def δ_MV : MonicOverlapSupport →ₗ[GenericField] H_dR sAmbientP5L hAmbientP5L 12 :=
  forgetSupport_monicComplementEquiv.toLinearMap.comp monicMayerVietorisConnecting

end MonicExcision

section MonicSupport

/-- Since forgetting monic support is bijective, the supported comparison is
equivalent to its actual ambient comparison. -/
theorem curveToMonicSupportEnlarge_eq_iff
    (z : H_dR_support (j := projectiveCurveComplement.ι) (sX := sAmbientP5L)
      rfl hAmbientP5L (hProjectiveOpen projectiveCurveComplement) 12)
    (a : H_dR sAmbientP5L hAmbientP5L 12) :
    curveToMonicSupportEnlarge z = forgetSupport_monicComplementEquiv.symm a ↔
      H_dR_support_to_H_dR (j := projectiveCurveComplement.ι) (sX := sAmbientP5L)
        rfl hAmbientP5L (hProjectiveOpen projectiveCurveComplement) 12 z = a := by
  rw [← forgetSupport_monicComplementEquiv.injective.eq_iff,
    LinearEquiv.apply_symm_apply]
  exact iff_of_eq (congrArg (· = a) (curveToMonicSupportEnlarge_forget z))

end MonicSupport

end QcrGysinBTGlobalEnlargeDet

end

end

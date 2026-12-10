import Proposal.QcrGysinBTGlobalCurveGysinClose
import Proposal.QcrGysinClassFinal

/-!
# Principal descent and regular incidence charts

Principal restrictions are expressed by localization of the fraction module.
All statements concern the coefficient module before de Rham cohomology.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open QcrGysinBTMonicFractions QcrGysinBTGlobalCurveGysinClose
open QcrSymbols QcrGysinClass QcrGysinClassClosing
open scoped BigOperators TensorProduct Matrix

namespace QcrGysinBTCoherentDescent

section Faithfulness

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]

/-- Restriction to a principal open, using base change of the fraction module. -/
def fractionLocalization (t : Fin 3 → A) (g : A) :
    GenFrac M t →ₗ[A] LocalizedModule (Submonoid.powers g) (GenFrac M t) :=
  LocalizedModule.mkLinearMap (Submonoid.powers g) (GenFrac M t)

instance fractionLocalization_isLocalizedModule (t : Fin 3 → A) (g : A) :
    IsLocalizedModule (Submonoid.powers g) (fractionLocalization (M := M) t g) :=
  inferInstanceAs (IsLocalizedModule (Submonoid.powers g)
    (LocalizedModule.mkLinearMap (Submonoid.powers g) (GenFrac M t)))

/-- A module element vanishes if it vanishes on a principal cover. -/
theorem module_eq_zero_of_localization (g : Set A) (hg : 1 ∈ Ideal.span g)
    (x : M) (hx : ∀ a ∈ g,
      LocalizedModule.mkLinearMap (Submonoid.powers a) M x = 0) : x = 0 := by
  apply (Submodule.mem_bot A).mp
  apply Submodule.mem_of_span_eq_top_of_smul_pow_mem (⊥ : Submodule A M) g
    ((Ideal.eq_top_iff_one _).mpr hg) x
  rintro ⟨a, ha⟩
  obtain ⟨⟨b, hb⟩, hbx⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers a)
    (LocalizedModule.mkLinearMap (Submonoid.powers a) M)).mp (hx a ha)
  obtain ⟨n, rfl⟩ := hb
  exact ⟨n, hbx⟩

/-- Generalized fractions are faithful on a finite principal affine cover. -/
theorem genFrac_eq_zero_of_localization {k : ℕ} (t : Fin 3 → A) (g : Fin k → A)
    (hg : 1 ∈ Ideal.span (Set.range g)) (x : GenFrac M t)
    (hx : ∀ i, fractionLocalization t (g i) x = 0) : x = 0 := by
  exact module_eq_zero_of_localization (Set.range g) hg x
    (fun _ ⟨i, hi⟩ ↦ hi ▸ hx i)

/-- Equality can be checked after base change to every member of a principal cover. -/
theorem genFrac_eq_of_principal_cover {k : ℕ} (t : Fin 3 → A) (g : Fin k → A)
    (hg : 1 ∈ Ideal.span (Set.range g)) (x y : GenFrac M t)
    (hxy : ∀ i, fractionLocalization t (g i) x = fractionLocalization t (g i) y) :
    x = y := by
  apply sub_eq_zero.mp
  apply genFrac_eq_zero_of_localization t g hg (x - y)
  intro i
  rw [map_sub, hxy i, sub_self]

/-- Every fraction is killed by a power of each equation, including at higher poles. -/
theorem genFrac_equation_torsion (t : Fin 3 → A) (i : Fin 3) (x : GenFrac M t) :
    ∃ n : ℕ, t i ^ n • x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    change ∃ n : ℕ, t i ^ n • (fractionBoundaries M t).mkQ z = 0
    induction z using TensorProduct.inductionOn with
    | add z w hz hw =>
      obtain ⟨n, hn⟩ := hz
      obtain ⟨m, hm⟩ := hw
      refine ⟨n + m, ?_⟩
      rw [map_add, smul_add]
      have hn' : t i ^ (n + m) • (fractionBoundaries M t).mkQ z = 0 := by
        rw [Nat.add_comm n m, pow_add, mul_smul, hn, smul_zero]
      have hm' : t i ^ (n + m) • (fractionBoundaries M t).mkQ w = 0 := by
        rw [pow_add, mul_smul, hm, smul_zero]
      rw [hn', hm', add_zero]
    | tmul r m =>
      obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (∏ j, t j) r
      have hr : r = IsLocalization.Away.invSelf (∏ j, t j) ^ n *
          algebraMap A (Localization.Away (∏ j, t j)) a := by
        calc
          r = r * (algebraMap A (Localization.Away (∏ j, t j)) (∏ j, t j) ^ n *
              IsLocalization.Away.invSelf (∏ j, t j) ^ n) := by
            rw [← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]
          _ = _ := by rw [← mul_assoc, ha, mul_comm]
      refine ⟨n, ?_⟩
      rw [← map_smul]
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      apply (le_iSup (fun j : Fin 3 ↦ LinearMap.range (dropFace (T := M) t j)) i)
      refine ⟨((IsLocalization.Away.invSelf (faceProduct t i) :
        Localization.Away (faceProduct t i)) ^ n) ⊗ₜ[A] (a • m), ?_⟩
      simp only [dropFace, TensorProduct.map_tmul, LinearMap.id_apply,
        AlgHom.toLinearMap_apply, map_pow, faceLocalization_invSelf, mul_pow]
      rw [hr, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def,
        TensorProduct.smul_tmul', Algebra.smul_def, map_pow]
      congr 1
      ring

/-- Inverting any listed equation kills the entire fraction module. -/
theorem fractionLocalization_equation (t : Fin 3 → A) (i : Fin 3) (x : GenFrac M t) :
    fractionLocalization t (t i) x = 0 := by
  obtain ⟨n, hn⟩ := genFrac_equation_torsion t i x
  exact (IsLocalizedModule.eq_zero_iff (Submonoid.powers (t i))
    (fractionLocalization t (t i))).mpr ⟨⟨t i ^ n, n, rfl⟩, hn⟩

/-- The base change of the fraction module to an equation open is zero. -/
theorem localizedFraction_equation_subsingleton (t : Fin 3 → A) (i : Fin 3) :
    Subsingleton (LocalizedModule (Submonoid.powers (t i)) (GenFrac M t)) := by
  apply subsingleton_of_forall_eq 0
  intro x
  obtain ⟨⟨m, s⟩, rfl⟩ := IsLocalizedModule.mk'_surjective
    (Submonoid.powers (t i)) (fractionLocalization t (t i)) x
  exact (IsLocalizedModule.mk'_eq_zero (f := fractionLocalization t (t i)) s).mpr
    (fractionLocalization_equation t i m)

end Faithfulness

section BaseChange

variable {A B C M : Type*} [CommRing A] [CommRing B] [CommRing C]
variable [AddCommGroup M] [Module A M]

/-- The coefficient restriction map under scalar extension. -/
def moduleBaseChange (φ : A →+* B) :
    M →ₗ[A] (letI := φ.toAlgebra; B ⊗[A] M) :=
  letI := φ.toAlgebra
  TensorProduct.mk A B M 1

/-- Vanishing under base change persists under a further ring map. -/
theorem moduleBaseChange_zero_trans (φ : A →+* B) (ψ : B →+* C) (x : M)
    (hx : moduleBaseChange φ x = 0) : moduleBaseChange (ψ.comp φ) x = 0 := by
  let := φ.toAlgebra
  let := (ψ.comp φ).toAlgebra
  let f : B →ₗ[A] C :=
    { toFun := ψ
      map_add' := map_add ψ
      map_smul' := fun a b ↦ map_mul ψ (φ a) b }
  have ht := congrArg (TensorProduct.map f (LinearMap.id : M →ₗ[A] M)) hx
  change TensorProduct.map f LinearMap.id (1 ⊗ₜ[A] x) = TensorProduct.map f LinearMap.id 0 at ht
  change (1 : C) ⊗ₜ[A] x = 0
  simpa only [TensorProduct.map_tmul, LinearMap.id_apply, map_zero, show f 1 = 1 from map_one ψ]
    using ht

/-- Scalar extension of any module is faithful on an open cover of an affine open. -/
theorem module_eq_zero_of_open_cover {X : Scheme} {W : X.Opens} (hW : IsAffineOpen W)
    {ι : Type*} (V : ι → X.Opens) (hV : ∀ i, V i ≤ W) (hcov : ⨆ i, V i = W)
    {T : Type*} [AddCommGroup T] [Module Γ(X, W) T] (x : T)
    (hx : ∀ i, moduleBaseChange (X.presheaf.map (homOfLE (hV i)).op).hom x = 0) : x = 0 := by
  let g : Set Γ(X, W) := {a | ∃ i, X.basicOpen a ≤ V i}
  have hg : 1 ∈ Ideal.span g := by
    apply (Ideal.eq_top_iff_one _).mp
    apply hW.self_le_iSup_basicOpen_iff.mp
    intro z hz
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcov.symm ▸ hz)
    obtain ⟨a, ha, hza⟩ := hW.exists_basicOpen_le ⟨z, hi⟩ hz
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨a, i, ha⟩, hza⟩
  apply module_eq_zero_of_localization g hg x
  rintro a ⟨i, ha⟩
  have ht := moduleBaseChange_zero_trans
    (X.presheaf.map (homOfLE (hV i)).op).hom
    (X.presheaf.map (homOfLE ha).op).hom x (hx i)
  have hc : (X.presheaf.map (homOfLE ha).op).hom.comp
      (X.presheaf.map (homOfLE (hV i)).op).hom =
      (X.presheaf.map (homOfLE (X.basicOpen_le a)).op).hom := by
    rw [← CommRingCat.hom_comp, ← Functor.map_comp]
    rfl
  rw [hc] at ht
  let := (X.presheaf.map (homOfLE (X.basicOpen_le a)).op).hom.toAlgebra
  have := hW.isLocalization_basicOpen a
  have ht' : (TensorProduct.mk Γ(X, W) Γ(X, X.basicOpen a) T 1) x = 0 := ht
  obtain ⟨b, hb⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers a)
    (TensorProduct.mk Γ(X, W) Γ(X, X.basicOpen a) T 1)).mp ht'
  exact (IsLocalizedModule.eq_zero_iff (Submonoid.powers a)
    (LocalizedModule.mkLinearMap (Submonoid.powers a) T)).mpr ⟨b, hb⟩

private instance sectionFractionModule {K : Type} [CommRing K] {X : Scheme}
    (s : X ⟶ Spec (CommRingCat.of K)) (W : X.Opens) (t : Fin 3 → Sec s W) (p : ℕ) :
    Module Γ(X, W) (GenFrac (deRhamSec s W p) t) :=
  inferInstanceAs (Module (Sec s W) (GenFrac (deRhamSec s W p) t))

/-- Fractions with differential-form coefficients descend on any affine open cover.
The restrictions use scalar extension of the full fraction module. -/
theorem genFrac_eq_of_cover {K : Type} [CommRing K] {X : Scheme}
    (s : X ⟶ Spec (CommRingCat.of K)) {W : X.Opens} (hW : IsAffineOpen W)
    {ι : Type*} (V : ι → X.Opens) (hV : ∀ i, V i ≤ W) (hcov : ⨆ i, V i = W)
    (t : Fin 3 → Sec s W) (p : ℕ) (x y : GenFrac (deRhamSec s W p) t)
    (hxy : ∀ i, moduleBaseChange (X.presheaf.map (homOfLE (hV i)).op).hom x =
      moduleBaseChange (X.presheaf.map (homOfLE (hV i)).op).hom y) : x = y := by
  apply sub_eq_zero.mp
  apply module_eq_zero_of_open_cover hW V hV hcov (x - y)
  intro i
  rw [map_sub, hxy i, sub_self]

end BaseChange

section Matrices

variable {A : Type*} [CommRing A]

/-- Inclusion of the generated ideals gives a matrix of coefficients. -/
theorem exists_transition_matrix (t t' : Fin 3 → A)
    (h : Ideal.span (Set.range t') ≤ Ideal.span (Set.range t)) :
    ∃ P : Matrix (Fin 3) (Fin 3) A, P.mulVec t = t' := by
  have hc (i : Fin 3) : ∃ c : Fin 3 → A, ∑ j, c j * t j = t' i :=
    Ideal.mem_span_range_iff_exists_fun.mp (h (Ideal.subset_span ⟨i, rfl⟩))
  choose P hP using hc
  exact ⟨P, funext hP⟩

/-- Equal equation ideals give coefficient matrices in both directions. -/
theorem exists_transition_matrices (t t' : Fin 3 → A)
    (h : Ideal.span (Set.range t) = Ideal.span (Set.range t')) :
    ∃ P Q : Matrix (Fin 3) (Fin 3) A, P.mulVec t = t' ∧ Q.mulVec t' = t := by
  obtain ⟨P, hP⟩ := exists_transition_matrix t t' h.ge
  obtain ⟨Q, hQ⟩ := exists_transition_matrix t' t h.le
  exact ⟨P, Q, hP, hQ⟩

/-- Every coefficient of a relation among regular equations belongs to their ideal. -/
theorem relation_coeff_mem {t : Fin 3 → A} (ht : IsPermRegular A t)
    (c : Fin 3 → A) (hc : ∑ j, c j * t j = 0) (i : Fin 3) :
    c i ∈ Ideal.span (Set.range t) := by
  classical
  let S := Finset.univ.erase i
  have hm : t i * c i ∈ Ideal.span (t '' (S : Set (Fin 3))) := by
    have hs : (∑ j ∈ S, c j * t j) + c i * t i = 0 :=
      (Finset.sum_erase_add Finset.univ (fun j ↦ c j * t j) (Finset.mem_univ i)).trans hc
    have hmem : ∑ j ∈ S, c j * t j ∈ Ideal.span (t '' (S : Set (Fin 3))) := by
      apply Ideal.sum_mem
      intro j hj
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, hj, rfl⟩)
    rw [mul_comm, eq_neg_of_add_eq_zero_right hs]
    exact neg_mem hmem
  exact (Ideal.span_mono (Set.image_subset_range _ _))
    (ht S i (Finset.notMem_erase i Finset.univ) (c i) hm)

/-- Composing the coefficient expressions is the identity modulo the incidence ideal. -/
theorem transition_mul_sub_one_mem {t t' : Fin 3 → A}
    (ht' : IsPermRegular A t') (P Q : Matrix (Fin 3) (Fin 3) A)
    (hP : P.mulVec t = t') (hQ : Q.mulVec t' = t) (i j : Fin 3) :
    (P * Q - 1) i j ∈ Ideal.span (Set.range t') := by
  have hrel : (P * Q - 1).mulVec t' = 0 := by
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hQ, hP, Matrix.one_mulVec, sub_self]
  exact relation_coeff_mem ht' ((P * Q - 1) i) (congrFun hrel i) j

/-- The determinants of the two expressions are inverse modulo the incidence ideal. -/
theorem transition_det_mul_sub_one_mem {t t' : Fin 3 → A}
    (ht' : IsPermRegular A t') (P Q : Matrix (Fin 3) (Fin 3) A)
    (hP : P.mulVec t = t') (hQ : Q.mulVec t' = t) :
    P.det * Q.det - 1 ∈ Ideal.span (Set.range t') := by
  let I := Ideal.span (Set.range t')
  let π := Ideal.Quotient.mk I
  have heq : (P * Q).map π = 1 := by
    ext i j
    exact (Ideal.Quotient.eq.mpr (transition_mul_sub_one_mem ht' P Q hP hQ i j)).trans
      (congrFun (congrFun (Matrix.map_one π (map_zero π) (map_one π)) i) j)
  apply Ideal.Quotient.eq.mp
  change π (P.det * Q.det) = π 1
  rw [← Matrix.det_mul, π.map_det]
  change ((P * Q).map π).det = π 1
  rw [heq, Matrix.det_one, map_one]

/-- Four principal opens suffice: the determinant open and the three equation opens. -/
theorem span_eq_det_cover {t t' : Fin 3 → A}
    (h : Ideal.span (Set.range t) = Ideal.span (Set.range t'))
    (ht' : IsPermRegular A t') (P Q : Matrix (Fin 3) (Fin 3) A)
    (hP : P.mulVec t = t') (hQ : Q.mulVec t' = t) :
    1 ∈ Ideal.span ({P.det} ∪ Set.range t) := by
  let J := Ideal.span ({P.det} ∪ Set.range t)
  have hd : P.det * Q.det ∈ J :=
    J.mul_mem_right _ (Ideal.subset_span (Or.inl rfl))
  have hi : P.det * Q.det - 1 ∈ J :=
    (Ideal.span_mono (Set.subset_union_right))
      (h.symm ▸ transition_det_mul_sub_one_mem ht' P Q hP hQ)
  simpa only [sub_sub_cancel] using J.sub_mem hd hi

/-- Equality on the determinant open determines arbitrary fractions globally. -/
theorem eq_of_eq_on_det_open {T : Type*} [AddCommGroup T] [Module A T]
    {t t' : Fin 3 → A}
    (h : Ideal.span (Set.range t) = Ideal.span (Set.range t'))
    (ht' : IsPermRegular A t') (P Q : Matrix (Fin 3) (Fin 3) A)
    (hP : P.mulVec t = t') (hQ : Q.mulVec t' = t)
    (x y : GenFrac T t)
    (hxy : fractionLocalization t P.det x = fractionLocalization t P.det y) : x = y := by
  apply sub_eq_zero.mp
  apply module_eq_zero_of_localization ({P.det} ∪ Set.range t)
    (span_eq_det_cover h ht' P Q hP hQ) (x - y)
  rintro a (ha | ⟨i, rfl⟩)
  · obtain rfl : a = P.det := ha
    exact (map_sub (fractionLocalization t P.det) x y).trans (sub_eq_zero.mpr hxy)
  · exact fractionLocalization_equation t i (x - y)

/-- The transition matrix is invertible over the determinant principal open. -/
theorem transition_matrix_isUnit_on_det (P : Matrix (Fin 3) (Fin 3) A) :
    IsUnit (P.map (algebraMap A (Localization.Away P.det))) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  change IsUnit (((algebraMap A (Localization.Away P.det)).mapMatrix P).det)
  rw [← RingHom.map_det]
  exact IsLocalization.Away.algebraMap_isUnit P.det

/-- The corresponding four principal opens cover the affine spectrum. -/
theorem det_principal_opens_cover {t t' : Fin 3 → A}
    (h : Ideal.span (Set.range t) = Ideal.span (Set.range t'))
    (ht' : IsPermRegular A t') (P Q : Matrix (Fin 3) (Fin 3) A)
    (hP : P.mulVec t = t') (hQ : Q.mulVec t' = t) :
    PrimeSpectrum.basicOpen P.det ⊔ (⨆ i, PrimeSpectrum.basicOpen (t i)) = ⊤ := by
  classical
  apply top_unique
  intro z _
  by_cases hd : P.det ∈ z.asIdeal
  · have hex : ∃ i, t i ∉ z.asIdeal := by
      by_contra! hall
      have hle : Ideal.span ({P.det} ∪ Set.range t) ≤ z.asIdeal := by
        apply Ideal.span_le.mpr
        rintro a (ha | ⟨i, rfl⟩)
        · exact ha ▸ hd
        · exact hall i
      exact z.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr
        (hle (span_eq_det_cover h ht' P Q hP hQ)))
    obtain ⟨i, hi⟩ := hex
    exact Or.inr (TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩)
  · exact Or.inl hd

/-- The equations are related by the localized invertible transition matrix. -/
theorem transition_on_det_open {t t' : Fin 3 → A}
    (P : Matrix (Fin 3) (Fin 3) A) (hP : P.mulVec t = t') :
    (P.map (algebraMap A (Localization.Away P.det))).mulVec
        (fun i ↦ algebraMap A (Localization.Away P.det) (t i)) =
      (fun i ↦ algebraMap A (Localization.Away P.det) (t' i)) := by
  ext i
  change (∑ j, algebraMap A (Localization.Away P.det) (P i j) *
    algebraMap A (Localization.Away P.det) (t j)) = _
  have hp : ∑ j, P i j * t j = t' i := congrFun hP i
  simpa only [← map_mul, ← map_sum] using
    congrArg (algebraMap A (Localization.Away P.det)) hp

end Matrices

section CurveCharts

/-- Pullback along the identity is ordinary section restriction. -/
theorem secPullback_identity {K : Type} [CommRing K] {X : Scheme}
    (s : X ⟶ Spec (CommRingCat.of K)) {W V : X.Opens} (h : W ≤ V) :
    secPullback (f := 𝟙 X) (Category.id_comp s) h = secRes s h := by
  ext a
  change (Scheme.Hom.appLE (𝟙 X) _ _ _).hom a = (X.presheaf.map _).hom a
  simp only [Scheme.Hom.appLE]
  change (𝟙 _ ≫ X.presheaf.map _).hom a = (X.presheaf.map _).hom a
  rw [Category.id_comp]
  rfl

/-- Restrict an actual incidence chart to any smaller affine open. -/
def curveChart_restrict {V W : ambientXL.Opens} (c : CurveDifferentialChart V)
    (hW : IsAffineOpen W) (h : W ≤ V) : CurveDifferentialChart W where
  isAffine := hW
  generators := secRes sAmbientXL h ∘ c.generators
  ideal_eq :=
    (iC.ker.map_ideal (U := ⟨W, hW⟩) (V := ⟨V, c.isAffine⟩) h).symm.trans
      ((congrArg (Ideal.map (secRes sAmbientXL h).toRingHom) c.ideal_eq).trans
        ((Ideal.map_span (secRes sAmbientXL h).toRingHom (Set.range c.generators)).trans
          (congrArg Ideal.span (Set.range_comp _ _).symm)))
  coordinates := by
    obtain ⟨b, hb⟩ := c.coordinates
    obtain ⟨bW, hbW⟩ := exists_differentialBasis_of_openPullback sAmbientXL sAmbientXL
      (𝟙 ambientXL) (Category.id_comp sAmbientXL) hW c.isAffine h b c.generators Sum.inl hb
    exact ⟨bW, fun k ↦ (hbW k).trans
      (congrArg (KaehlerDifferential.D GenericField (Sec sAmbientXL W))
        (AlgHom.congr_fun (secPullback_identity sAmbientXL h) (c.generators k)))⟩

/-- Every non-complement cover intersection inherits a concrete incidence chart. -/
def curveInterChart {q : ℕ} (α : Fin (q + 1) → Fin curveCover.m)
    (hα : ¬ curveCover.inter α ≤ U_C) : CurveDifferentialChart (curveCover.inter α) :=
  curveChart_restrict
    (curveDifferentialChart (α 0) (fun h ↦ hα ((opensInter_le curveCover.open_ α 0).trans h)))
    (curveCover.inter_isAffine α) (opensInter_le curveCover.open_ α 0)

/-- Every intersection lies in the curve complement or carries regular three-equation data. -/
theorem curveCover_inter_chartData {q : ℕ} (α : Fin (q + 1) → Fin curveCover.m) :
    curveCover.inter α ≤ U_C ∨
      ∃ c : CurveDifferentialChart (curveCover.inter α),
        IsPermRegular (Sec sAmbientXL (curveCover.inter α)) c.generators := by
  by_cases hα : curveCover.inter α ≤ U_C
  · exact Or.inl hα
  · exact Or.inr ⟨curveInterChart α hα, curveChart_generators_regular (curveInterChart α hα)⟩

/-- Regularity of the selected concrete equations on a non-complement intersection. -/
theorem curveInterChart_regular {q : ℕ} (α : Fin (q + 1) → Fin curveCover.m)
    (hα : ¬ curveCover.inter α ≤ U_C) :
    IsPermRegular (Sec sAmbientXL (curveCover.inter α)) (curveInterChart α hα).generators :=
  curveChart_generators_regular (curveInterChart α hα)

/-- Expanded chart data: ideal, regular sequence, complement and cotangent coordinates. -/
theorem curveCover_inter_regular_data {q : ℕ} (α : Fin (q + 1) → Fin curveCover.m) :
    curveCover.inter α ≤ U_C ∨
      ∃ t : Fin 3 → Sec sAmbientXL (curveCover.inter α),
        IsPermRegular (Sec sAmbientXL (curveCover.inter α)) t ∧
        iC.ker.ideal ⟨curveCover.inter α, curveCover.inter_isAffine α⟩ = Ideal.span (Set.range t) ∧
        (U_C ⊓ curveCover.inter α = ⨆ i, ambientXL.basicOpen
          (secToΓ sAmbientXL (curveCover.inter α) (t i))) ∧
        ∃ b : Module.Basis (Fin 3 ⊕ Fin 3) (Sec sAmbientXL (curveCover.inter α))
            (KaehlerDifferential GenericField (Sec sAmbientXL (curveCover.inter α))),
          ∀ i, b (Sum.inl i) = KaehlerDifferential.D GenericField
            (Sec sAmbientXL (curveCover.inter α)) (t i) := by
  obtain hα | ⟨c, hc⟩ := curveCover_inter_chartData α
  · exact Or.inl hα
  · exact Or.inr ⟨c.generators, hc, c.ideal_eq,
      curveComplement_eq_basicOpenSup_of_span _ c.isAffine c.generators c.ideal_eq, c.coordinates⟩

end CurveCharts

end QcrGysinBTCoherentDescent

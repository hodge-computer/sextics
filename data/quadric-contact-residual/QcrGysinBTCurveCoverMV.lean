import Proposal.QcrGysinBTGlobalCurveGysinClose
import Proposal.QcrGysinClassFinal
import Proposal.QcrGysinBTCurveMVSign
import Proposal.QcrGysinBTMVSourceGlue

/-!
# QcrGysinBTCurveCoverMV

Consolidated module combining: `QcrGysinBTCoherentDescent`, `QcrGysinBTCurveCoverMV`.
-/

set_option autoImplicit false

section

/-!
# Principal descent and regular incidence charts

Principal restrictions are expressed by localization of the fraction module.
All statements concern the coefficient module before de Rham cohomology.
-/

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

end

end

section

/-!
# Affine restrictions of the incidence cover on the projection square

The union vertex uses the affine refinement `Xᵢ ∩ curveCoverⱼ`. Intersecting
an arbitrary affine with a union of two affines would not preserve affineness.
All four vertices retain the same indices, including empty and repeated opens.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open HodgeComputer.CechDeRham
open QcrSymbols QcrPfaffianFamily QcrCurveIncidence QcrTraceForm QcrTraceFormInstance
open QcrGysinClass QcrGysinClassClosing QcrGysinClassFinal
open QcrGysinBT QcrGysinBTFinal QcrGysinBTCoherentDescent
open QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalCurveGysinClose
open QcrGysinBTCurveMVSign QcrGysinBTRegularNumerator
open QcrGysinBTFourNormal QcrGysinBTFourNormalClose
open QcrGysinBTRegularNumeratorSeal QcrGysinBTMVSourceGlue

attribute [local implicit_reducible] FinAffineCover.ofIsAffineOpen FinAffineCover.ofOpensFamily

namespace QcrGysinBTCurveCoverMV

/-- The projective projection opens, before imposing the hypersurface equation. -/
abbrev V (i : Fin 2) : ambientP5L.Opens := projectionAmbientOpen i

/-- The corresponding actual affine opens of the hypersurface product. -/
abbrev X (i : Fin 2) : ambientXL.Opens := ambientProjectionOpen i

abbrev V₀ : ambientP5L.Opens := V 0
abbrev V₁ : ambientP5L.Opens := V 1

abbrev X₀ : ambientXL.Opens := X 0
abbrev X₁ : ambientXL.Opens := X 1
abbrev N_X : ambientXL.Opens := X₀ ⊔ X₁
abbrev X₀₁ : ambientXL.Opens := X₀ ⊓ X₁

theorem X_isAffine (i : Fin 2) : IsAffineOpen (X i) :=
  ambientProjectionOpen_isAffineOpen i

theorem X₀₁_isAffine : IsAffineOpen X₀₁ := (X_isAffine 0).inf (X_isAffine 1)

theorem X_eq_preimage (i : Fin 2) : X i = ambientToProjective ⁻¹ᵁ V i :=
  (Scheme.Hom.comp_preimage prX QcrHypersurfaceBridge.iX (projectionOpen i)).symm.trans
    (productDivisorChart_preimage (projectionOpen i))

/-- Exact pullback of the overlap, with the original ordering of the two opens. -/
theorem overlap_preimage : iC ⁻¹ᵁ X₀₁ = curveOpen0 ⊓ curveOpen1 := by
  rw [Scheme.Hom.preimage_inf, iC_preimage_ambientProjectionOpen,
    iC_preimage_ambientProjectionOpen]

/-- The complete regular-data proposition on an affine open. -/
def RegularData (W : ambientXL.Opens) (hW : IsAffineOpen W) : Prop :=
  W ≤ U_C ∨ ∃ t : Fin 3 → Sec sAmbientXL W,
    IsPermRegular (Sec sAmbientXL W) t ∧
    iC.ker.ideal ⟨W, hW⟩ = Ideal.span (Set.range t) ∧
    (U_C ⊓ W = ⨆ i, ambientXL.basicOpen (secToΓ sAmbientXL W (t i))) ∧
    ∃ b : Module.Basis (Fin 3 ⊕ Fin 3) (Sec sAmbientXL W)
        (KaehlerDifferential GenericField (Sec sAmbientXL W)),
      ∀ i, b (Sum.inl i) = KaehlerDifferential.D GenericField (Sec sAmbientXL W) (t i)

/-- Restrict the frozen regular-data theorem along any affine subopen. -/
theorem regularData_restrict {q : ℕ} (α : Fin (q + 1) → Fin curveCover.m)
    {W : ambientXL.Opens} (hW : IsAffineOpen W) (h : W ≤ curveCover.inter α) :
    RegularData W hW := by
  obtain hα | ⟨t, _, ht, _, b, hb⟩ := curveCover_inter_regular_data α
  · exact Or.inl (h.trans hα)
  · let c : CurveDifferentialChart (curveCover.inter α) :=
      ⟨curveCover.inter_isAffine α, t, ht, ⟨b, hb⟩⟩
    let d := curveChart_restrict c hW h
    exact Or.inr ⟨d.generators, curveChart_generators_regular d, d.ideal_eq,
      curveComplement_eq_basicOpenSup_of_span W hW d.generators d.ideal_eq, d.coordinates⟩

/-- In particular the original fixed-index family restricts on either affine vertex. -/
theorem X_inter_regular_data (i : Fin 2) {q : ℕ}
    (α : Fin (q + 1) → Fin curveCover.m) :
    RegularData (X i ⊓ curveCover.inter α)
      ((X_isAffine i).inf (curveCover.inter_isAffine α)) :=
  regularData_restrict α _ inf_le_right

theorem overlap_inter_regular_data {q : ℕ} (α : Fin (q + 1) → Fin curveCover.m) :
    RegularData (X₀₁ ⊓ curveCover.inter α)
      (X₀₁_isAffine.inf (curveCover.inter_isAffine α)) :=
  regularData_restrict α _ inf_le_right

/-- One index set for all four vertices of the square. -/
abbrev coverSize : ℕ := 2 * curveCover.m

def affineFamily (k : Fin coverSize) : ambientXL.Opens :=
  X (finProdFinEquiv.symm k).1 ⊓ curveCover.open_ (finProdFinEquiv.symm k).2

theorem affineFamily_isAffine (k : Fin coverSize) : IsAffineOpen (affineFamily k) :=
  (X_isAffine _).inf (curveCover.isAffine _)

theorem affineFamily_le (k : Fin coverSize) : affineFamily k ≤ N_X :=
  inf_le_left.trans (by
    have hi : (finProdFinEquiv.symm k).1 = 0 ∨ (finProdFinEquiv.symm k).1 = 1 := by omega
    rcases hi with hi | hi
    · rw [hi]; exact le_sup_left
    · rw [hi]; exact le_sup_right)

theorem affineFamily_covers : ⨆ k, affineFamily k = N_X := by
  apply le_antisymm (iSup_le affineFamily_le)
  intro x hx
  have hc : x ∈ ⨆ j, curveCover.open_ j := by rw [curveCover.covers]; trivial
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hc
  rcases hx with hx | hx
  · exact Opens.mem_iSup.mpr ⟨finProdFinEquiv (0, j), by
      change x ∈ affineFamily (finProdFinEquiv (_, j))
      simpa only [affineFamily, Equiv.symm_apply_apply] using
        (show x ∈ X _ ⊓ curveCover.open_ j from ⟨hx, hj⟩)⟩
  · exact Opens.mem_iSup.mpr ⟨finProdFinEquiv (1, j), by
      change x ∈ affineFamily (finProdFinEquiv (_, j))
      simpa only [affineFamily, Equiv.symm_apply_apply] using
        (show x ∈ X _ ⊓ curveCover.open_ j from ⟨hx, hj⟩)⟩

/-- The four Mayer–Vietoris vertices. -/
inductive Vertex | union | left | right | overlap

def vertexOpen : Vertex → ambientXL.Opens
  | .union => N_X
  | .left => X₀
  | .right => X₁
  | .overlap => X₀₁

theorem vertexOpen_le (v : Vertex) : vertexOpen v ≤ N_X := by
  cases v
  · exact le_rfl
  · exact le_sup_left
  · exact le_sup_right
  · exact inf_le_left.trans le_sup_left

/-- Fixed-index ambient families for use as outer Čech families. -/
def restrictedFamily (v : Vertex) (k : Fin coverSize) : ambientXL.Opens :=
  vertexOpen v ⊓ affineFamily k

theorem restrictedFamily_isAffine (v : Vertex) (k : Fin coverSize) :
    IsAffineOpen (restrictedFamily v k) := by
  cases v with
  | union =>
    change IsAffineOpen (N_X ⊓ affineFamily k)
    rw [inf_eq_right.mpr (affineFamily_le k)]
    exact affineFamily_isAffine k
  | left => exact (X_isAffine 0).inf (affineFamily_isAffine k)
  | right => exact (X_isAffine 1).inf (affineFamily_isAffine k)
  | overlap => exact X₀₁_isAffine.inf (affineFamily_isAffine k)

theorem restrictedFamily_covers (v : Vertex) : ⨆ k, restrictedFamily v k = vertexOpen v := by
  change (⨆ k, vertexOpen v ⊓ affineFamily k) = vertexOpen v
  rw [← inf_iSup_eq, affineFamily_covers,
    inf_eq_left.mpr (vertexOpen_le v)]

def restrictedCover (v : Vertex) : FinAffineCover (vertexOpen v).toScheme :=
  FinAffineCover.ofOpensFamily (restrictedFamily v) (fun _ ↦ inf_le_left)
    (restrictedFamily_isAffine v) (restrictedFamily_covers v)

theorem restrictedInter_isAffine (v : Vertex) {q : ℕ}
    (α : Fin (q + 1) → Fin coverSize) :
    IsAffineOpen (opensInter (restrictedFamily v) α) :=
  IsAffineOpen.iInf (fun k ↦ restrictedFamily_isAffine v (α k))

theorem restrictedInter_le_curveInter (v : Vertex) {q : ℕ}
    (α : Fin (q + 1) → Fin coverSize) :
    opensInter (restrictedFamily v) α ≤
      curveCover.inter (fun k ↦ (finProdFinEquiv.symm (α k)).2) := by
  intro x hx
  exact (mem_opensInter _ _ _).mpr fun k ↦
    (opensInter_le (restrictedFamily v) α k hx).2.2

/-- Every tuple at every vertex has the full regular-sequence and basis data. -/
theorem restrictedInter_regular_data (v : Vertex) {q : ℕ}
    (α : Fin (q + 1) → Fin coverSize) :
    RegularData (opensInter (restrictedFamily v) α) (restrictedInter_isAffine v α) :=
  regularData_restrict _ _ (restrictedInter_le_curveInter v α)

/-- Every restriction uses the identity function on the fixed index set. -/
theorem restrictedFamily_refinement {v w : Vertex} (h : vertexOpen w ≤ vertexOpen v)
    (k : Fin coverSize) : restrictedFamily w k ≤ restrictedFamily v (id k) :=
  inf_le_inf_right _ h

theorem restriction_cube (k : Fin coverSize) :
    restrictedFamily .left k ≤ restrictedFamily .union k ∧
    restrictedFamily .right k ≤ restrictedFamily .union k ∧
    restrictedFamily .overlap k ≤ restrictedFamily .left k ∧
    restrictedFamily .overlap k ≤ restrictedFamily .right k :=
  ⟨restrictedFamily_refinement le_sup_left k,
    restrictedFamily_refinement le_sup_right k,
    restrictedFamily_refinement inf_le_left k,
    restrictedFamily_refinement inf_le_right k⟩

/-- Intersecting a larger vertex family with a smaller vertex is exact equality. -/
theorem restrictedFamily_restrict {v w : Vertex} (h : vertexOpen w ≤ vertexOpen v) :
    (fun k ↦ vertexOpen w ⊓ restrictedFamily v k) = restrictedFamily w := by
  funext k
  change vertexOpen w ⊓ (vertexOpen v ⊓ affineFamily k) = vertexOpen w ⊓ affineFamily k
  rw [← inf_assoc, inf_eq_left.mpr h]

/-- The tuple intersections are exactly the intersections used by outer restrictions. -/
theorem restrictedInter_eq (v : Vertex) {q : ℕ} (α : Fin (q + 1) → Fin coverSize) :
    opensInter (restrictedFamily v) α = vertexOpen v ⊓ opensInter affineFamily α :=
  opensInter_inf_left_fam _ _ _

/-- The two paths through the restriction square are literally the same index map. -/
theorem restriction_cube_indices :
    (id : Fin coverSize → Fin coverSize) ∘ id = id := rfl

/-- Pullback of every retained overlap member, in the original curve scheme. -/
def sourceOverlapFamily (k : Fin coverSize) : genericCurveScheme.Opens :=
  iC ⁻¹ᵁ restrictedFamily .overlap k

theorem sourceOverlapFamily_le (k : Fin coverSize) :
    sourceOverlapFamily k ≤ curveOpen0 ⊓ curveOpen1 :=
  (iC.preimage_mono inf_le_left).trans overlap_preimage.le

theorem sourceOverlapFamily_isAffine (k : Fin coverSize) :
    IsAffineOpen (sourceOverlapFamily k) :=
  (restrictedFamily_isAffine .overlap k).preimage iC

theorem sourceOverlapFamily_covers :
    ⨆ k, sourceOverlapFamily k = curveOpen0 ⊓ curveOpen1 := by
  change (⨆ k, iC ⁻¹ᵁ restrictedFamily .overlap k) = _
  rw [← Scheme.Hom.preimage_iSup, restrictedFamily_covers]
  exact overlap_preimage

/-- The actual pulled-back affine cover of the single affine curve overlap. -/
def sourceOverlapCover : FinAffineCover (curveOpen0 ⊓ curveOpen1).toScheme :=
  FinAffineCover.ofOpensFamily sourceOverlapFamily sourceOverlapFamily_le
    sourceOverlapFamily_isAffine sourceOverlapFamily_covers

/-- Strict comparison with the single affine open uses the constant index `0`. -/
abbrev overlapSingleCover : FinAffineCover (curveOpen0 ⊓ curveOpen1).toScheme :=
  FinAffineCover.ofIsAffineOpen (curveOpen0_isAffine.inf curveOpen1_isAffine)

theorem sourceOverlap_refines_single (k : Fin coverSize) :
    sourceOverlapCover.open_ k ≤ overlapSingleCover.open_ ⟨0, by change 0 < 1; decide⟩ := by
  intro x _
  exact x.property

/-- The strict chain comparison from the single affine overlap to its pulled-back cover. -/
def sourceOverlapComparison :
    KChainMap (cechDeRhamComplex ((curveOpen0 ⊓ curveOpen1).ι ≫ curveToK) overlapSingleCover)
      (cechDeRhamComplex ((curveOpen0 ⊓ curveOpen1).ι ≫ curveToK) sourceOverlapCover) :=
  refinementMap _ overlapSingleCover sourceOverlapCover
    (fun _ ↦ ⟨0, by change 0 < 1; decide⟩) sourceOverlap_refines_single

/-- Restriction of any three-form is a closed `(3,0)` Čech cochain. -/
def overlapThreeCocycle
    (θ : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3) :
    ClosedCech ((curveOpen0 ⊓ curveOpen1).ι ≫ curveToK) sourceOverlapCover 3 0 :=
  curveOverlapThreeCocycle sourceOverlapCover θ

/-- The component is direct restriction of the original overlap form. -/
theorem overlapThreeCocycle_apply
    (θ : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3)
    (α : Fin 1 → Fin coverSize) :
    (overlapThreeCocycle θ).val α =
      deRhamSecRes ((curveOpen0 ⊓ curveOpen1).ι ≫ curveToK) le_top 3
        (deRhamMap (secPullback (f := (curveOpen0 ⊓ curveOpen1).ι) rfl
          (show (⊤ : (curveOpen0 ⊓ curveOpen1).toScheme.Opens) ≤
            (curveOpen0 ⊓ curveOpen1).ι ⁻¹ᵁ (curveOpen0 ⊓ curveOpen1)
            from fun x _ ↦ x.property)) 3 θ) := rfl

/-- The normalization-chart open immersion into the hypersurface product. -/
abbrev normalizationMap : ambientProjectionChart 0 ⟶ ambientXL :=
  CategoryTheory.Limits.pullback.fst (prX ≫ QcrHypersurfaceBridge.iX) (projectionChartι 0)

private theorem normalizationMap_range : normalizationMap.opensRange = X₀ := by
  rw [Scheme.Hom.opensRange_pullbackFst, Proj.opensRange_awayι]
  rfl

/-- The second projection form, as a section on normalization chart zero. -/
def overlapParameterSection : Γ(ambientProjectionChart 0, ⊤) :=
  ambientPolynomialMap 0 (projectionForms 1)

private theorem overlapParameterSection_basicOpen :
    (ambientProjectionChart 0).basicOpen overlapParameterSection =
      normalizationMap ⁻¹ᵁ X₁ := by
  have he : overlapParameterSection = projectiveToAmbientSections 0
      (projectivePolynomialMap 0 (projectionForms (R := GenericField) 1)) := by
    change relativeToAmbientSections 0 (normalizedPolynomialMap 0 (projectionForms 1)) = _
    rw [← projectionForms_map 1, normalizedPolynomialMap_map]
    exact RingHom.congr_fun (relativeToAmbientSections_includeRight 0) _
  rw [he]
  change (ambientProjectionChart 0).basicOpen
    ((ambientChartToProjectiveSpec 0).appTop
      ((Scheme.ΓSpecIso _).inv (projectivePolynomialMap 0 (projectionForms 1)))) = _
  rw [← Scheme.preimage_basicOpen_top, basicOpen_eq_of_affine]
  have hp : projectionChartι 0 ⁻¹ᵁ projectionOpen 1 =
      PrimeSpectrum.basicOpen (projectivePolynomialMap 0 (projectionForms 1)) := by
    rw [projectionOpen, Proj.awayι_preimage_basicOpen projectiveGrading
      (projectionForms_mem_grading 0) Nat.zero_lt_one (projectionForms_mem_grading 1)
      Nat.zero_lt_one]
    congr 1
    apply HomogeneousLocalization.val_injective
    rw [projectivePolynomialMap_homogeneousFraction 0 1 _ (projectionForms_mem_grading 1)]
    simp only [HomogeneousLocalization.Away.isLocalizationElem,
      HomogeneousLocalization.Away.val_mk, pow_one]
  calc
    _ = ambientChartToProjectiveSpec 0 ⁻¹ᵁ (projectionChartι 0 ⁻¹ᵁ projectionOpen 1) :=
      congrArg (fun U ↦ ambientChartToProjectiveSpec 0 ⁻¹ᵁ U) hp.symm
    _ = (ambientChartToProjectiveSpec 0 ≫ projectionChartι 0) ⁻¹ᵁ projectionOpen 1 :=
      (Scheme.Hom.comp_preimage _ _ _).symm
    _ = _ := congrArg (fun f ↦ f ⁻¹ᵁ projectionOpen 1)
      (CategoryTheory.Limits.pullback.condition).symm

/-- The affine overlap inside normalization chart zero. -/
abbrev normalizationOverlap : (ambientProjectionChart 0).Opens :=
  (ambientProjectionChart 0).basicOpen overlapParameterSection

private theorem normalizationOverlap_image : normalizationMap ''ᵁ normalizationOverlap = X₀₁ := by
  change normalizationMap ''ᵁ ((ambientProjectionChart 0).basicOpen overlapParameterSection) = _
  rw [overlapParameterSection_basicOpen, Scheme.Hom.image_preimage_eq_opensRange_inf,
    normalizationMap_range]

private theorem normalizationOverlap_isAffine : IsAffineOpen normalizationOverlap :=
  (isAffineOpen_top _).basicOpen _

/-- Evaluation of the original six coordinates on the overlap. -/
def overlapPolynomialSections : SpatialPolynomial →+* Γ(ambientProjectionChart 0, normalizationOverlap) :=
  ((ambientProjectionChart 0).presheaf.map (homOfLE (le_top : normalizationOverlap ≤ ⊤)).op).hom.comp
    (ambientPolynomialMap 0)

private theorem overlapPolynomialSections_normalization :
    overlapPolynomialSections (projectionForms 0) = 1 := by
  unfold overlapPolynomialSections
  rw [RingHom.comp_apply]
  have h : ambientPolynomialMap 0 (projectionForms 0) = 1 := by
    change relativeToAmbientSections 0 (normalizedPolynomialMap 0 (projectionForms 0)) = 1
    rw [normalizedPolynomialMap_normalization, map_one]
  rw [h, map_one]

private def overlapParameterPolynomialMap : Polynomial PfaffianField →+*
    Γ(ambientProjectionChart 0, normalizationOverlap) :=
  Polynomial.eval₂RingHom (overlapPolynomialSections.comp MvPolynomial.C)
    (overlapPolynomialSections (projectionForms 1))

private def overlapLaurentMap : R →+* Γ(ambientProjectionChart 0, normalizationOverlap) :=
  IsLocalization.Away.lift (Polynomial.X : Polynomial PfaffianField)
    (g := overlapParameterPolynomialMap) (by
    rw [overlapParameterPolynomialMap, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    exact (ambientProjectionChart 0).toRingedSpace.isUnit_res_basicOpen overlapParameterSection)

/-- The Laurent overlap algebra evaluated on the actual hypersurface overlap. -/
def overlapChartSections : S →+* Γ(ambientProjectionChart 0, normalizationOverlap) :=
  MvPolynomial.eval₂Hom overlapLaurentMap
    (fun k ↦ overlapPolynomialSections (MvPolynomial.X (Fin.natAdd 2 k)))

private theorem overlapChartSections_C_algebraMap (p : Polynomial PfaffianField) :
    overlapChartSections (MvPolynomial.C (algebraMap (Polynomial PfaffianField) R p)) =
      overlapParameterPolynomialMap p := by
  simp only [overlapChartSections, MvPolynomial.eval₂Hom_C, overlapLaurentMap,
    IsLocalization.Away.lift_eq]

private theorem overlapChartSections_C_field (c : PfaffianField) :
    overlapChartSections (MvPolynomial.C (algebraMap PfaffianField R c)) =
      overlapPolynomialSections (MvPolynomial.C c) := by
  rw [IsScalarTower.algebraMap_apply PfaffianField (Polynomial PfaffianField) R]
  change overlapChartSections (MvPolynomial.C
    (algebraMap (Polynomial PfaffianField) R (Polynomial.C c))) = _
  rw [overlapChartSections_C_algebraMap]
  exact Polynomial.eval₂_C _ _

private theorem overlapChartSections_C_parameter :
    overlapChartSections (MvPolynomial.C overlapParameter) =
      overlapPolynomialSections (projectionForms 1) := by
  rw [overlapParameter, overlapChartSections_C_algebraMap]
  exact Polynomial.eval₂_X _ _

private theorem overlapChartSections_X (k : Fin 4) :
    overlapChartSections (MvPolynomial.X k) =
      overlapPolynomialSections (MvPolynomial.X (Fin.natAdd 2 k)) :=
  MvPolynomial.eval₂_X _ _ _

attribute [local irreducible] overlapPolynomialSections overlapChartSections

/-- The split coordinates evaluate to the original normalized coordinates. -/
theorem overlapChartSections_polynomial (p : SpatialPolynomial) :
    overlapChartSections (overlapPolynomialMap p) = overlapPolynomialSections p := by
  apply RingHom.congr_fun (f := overlapChartSections.comp overlapPolynomialMap)
    (g := overlapPolynomialSections) _ p
  apply MvPolynomial.ringHom_ext
  · intro c
    simpa only [RingHom.comp_apply, overlapPolynomialMap, splitProjectionPolynomialMap,
      MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C] using overlapChartSections_C_field c
  · intro k
    have hn := overlapPolynomialSections_normalization
    change overlapPolynomialSections
      (MvPolynomial.X 0 + MvPolynomial.X 2 + MvPolynomial.X 4) = 1 at hn
    rw [map_add, map_add] at hn
    simp only [RingHom.comp_apply, overlapPolynomialMap, splitProjectionPolynomialMap,
      MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
    fin_cases k
    · change overlapChartSections (1 - MvPolynomial.X 0 - MvPolynomial.X 2) =
        overlapPolynomialSections (MvPolynomial.X 0)
      rw [map_sub, map_sub, map_one, overlapChartSections_X, overlapChartSections_X]
      change 1 - overlapPolynomialSections (MvPolynomial.X 2) -
        overlapPolynomialSections (MvPolynomial.X 4) = overlapPolynomialSections (MvPolynomial.X 0)
      linear_combination -hn
    · change overlapChartSections
        (MvPolynomial.C overlapParameter - MvPolynomial.X 1 - MvPolynomial.X 3) =
          overlapPolynomialSections (MvPolynomial.X 1)
      rw [map_sub, map_sub, overlapChartSections_C_parameter,
        overlapChartSections_X, overlapChartSections_X]
      change overlapPolynomialSections
        (MvPolynomial.X 1 + MvPolynomial.X 3 + MvPolynomial.X 5) - _ - _ = _
      rw [map_add, map_add]
      change overlapPolynomialSections (MvPolynomial.X 1) +
        overlapPolynomialSections (MvPolynomial.X 3) + overlapPolynomialSections (MvPolynomial.X 5) -
        overlapPolynomialSections (MvPolynomial.X 3) - overlapPolynomialSections (MvPolynomial.X 5) =
          overlapPolynomialSections (MvPolynomial.X 1)
      abel
    · exact overlapChartSections_X 0
    · exact overlapChartSections_X 1
    · exact overlapChartSections_X 2
    · exact overlapChartSections_X 3

/-- Sections on the actual overlap, without changing its geometric open. -/
def overlapSections : S →+* Γ(ambientXL, normalizationMap ''ᵁ normalizationOverlap) :=
  ((normalizationMap.appIso normalizationOverlap).inv.hom).comp overlapChartSections

/-- Principal localization of the hypersurface overlap at an overlap polynomial. -/
def W (g : S) : ambientXL.Opens := ambientXL.basicOpen (overlapSections g)

theorem W_le_overlap (g : S) : W g ≤ X₀₁ :=
  (ambientXL.basicOpen_le _).trans normalizationOverlap_image.le

theorem W_isAffine (g : S) : IsAffineOpen (W g) :=
  (normalizationOverlap_isAffine.image_of_isOpenImmersion normalizationMap).basicOpen _

private theorem normalization_curveIdeal :
    (curveAffineIdeal 0).map (ambientPolynomialMap 0) =
      (iC.ker.comap normalizationMap).ideal ⟨⊤, isAffineOpen_top _⟩ := by
  rw [curveIdeal_comap_normalization, curveIntoAmbientChart_ker_eq_span,
    ← ambientCurveSectionEval_ker_eq_span, ambientCurveSectionEval_ker_eq_map_incidenceIdeal]
  rw [curveAffineIdeal, Ideal.map_sup, Ideal.map_span, Set.image_singleton]
  have hn : ambientPolynomialMap 0 (projectionForms 0) = 1 := by
    change relativeToAmbientSections 0 (normalizedPolynomialMap 0 (projectionForms 0)) = 1
    rw [normalizedPolynomialMap_normalization, map_one]
  rw [map_sub, hn, map_one, sub_self, Ideal.span_singleton_zero, sup_bot_eq]

/-- The Laurent overlap ideal is the actual scheme-theoretic incidence ideal. -/
theorem overlapChartSections_ideal :
    overlapCurveIdeal.map overlapChartSections =
      (iC.ker.comap normalizationMap).ideal
        ⟨normalizationOverlap, normalizationOverlap_isAffine⟩ := by
  rw [overlapCurveIdeal, Ideal.map_map]
  have he : overlapChartSections.comp overlapPolynomialMap = overlapPolynomialSections :=
    RingHom.ext overlapChartSections_polynomial
  rw [he, overlapPolynomialSections, ← Ideal.map_map, normalization_curveIdeal]
  exact (iC.ker.comap normalizationMap).map_ideal
    (U := ⟨normalizationOverlap, normalizationOverlap_isAffine⟩)
    (V := ⟨⊤, isAffineOpen_top _⟩) (show normalizationOverlap ≤ ⊤ from le_top)

/-- Transport through the open-chart isomorphism preserves the exact ideal. -/
theorem overlapSections_ideal :
    overlapCurveIdeal.map overlapSections =
      iC.ker.ideal ⟨normalizationMap ''ᵁ normalizationOverlap,
        normalizationOverlap_isAffine.image_of_isOpenImmersion normalizationMap⟩ := by
  rw [overlapSections, ← Ideal.map_map, overlapChartSections_ideal,
    Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  exact Ideal.map_comap_of_surjective _
    (ConcreteCategory.bijective_of_isIso (normalizationMap.appIso normalizationOverlap).inv).2 _

/-- Inverting any member of the curve ideal removes the curve. -/
theorem W_le_complement (g : S) (hg : g ∈ overlapCurveIdeal) : W g ≤ U_C := by
  have hm : overlapSections g ∈ iC.ker.ideal
      ⟨normalizationMap ''ᵁ normalizationOverlap,
        normalizationOverlap_isAffine.image_of_isOpenImmersion normalizationMap⟩ :=
    overlapSections_ideal ▸ Ideal.mem_map_of_mem overlapSections hg
  intro x hx
  apply (mem_U_C_iff x).mpr
  intro hC
  have hz := (Scheme.IdealSheafData.mem_support_iff_of_mem (I := iC.ker)
    (U := ⟨normalizationMap ''ᵁ normalizationOverlap,
      normalizationOverlap_isAffine.image_of_isOpenImmersion normalizationMap⟩)
    (ambientXL.basicOpen_le (overlapSections g) hx)).mp hC
  exact (ambientXL.mem_zeroLocus_iff _ x).mp hz (overlapSections g) hm hx

/-- Coherent support sections vanish on every one of those principal opens. -/
theorem W_coherentTwo_eq_zero (g : S) (hg : g ∈ overlapCurveIdeal) (p : ℕ)
    (x : coherentTwo sAmbientXL CW.toAmbient p (W g)) : x = 0 :=
  ambientCoherentTwo_eq_zero_of_le p (W_isAffine g) (W_le_complement g hg) x

attribute [local implicit_reducible] Sec Sec.commRing Sec.algebra W

/-- The overlap presentation restricted to a smaller geometric open. -/
def overlapOn {T : ambientXL.Opens} (hT : T ≤ X₀₁) : S →+* Sec sAmbientXL T :=
  (secRes sAmbientXL (hT.trans normalizationOverlap_image.ge)).toRingHom.comp overlapSections

/-- This is precisely the principal open of the evaluated section on `X₀ ∩ X₁`. -/
theorem W_eq_basicOpen (g : S) :
    W g = ambientXL.basicOpen (secToΓ sAmbientXL X₀₁ (overlapOn le_rfl g)) := by
  change W g = ambientXL.basicOpen
    ((ambientXL.presheaf.map (homOfLE normalizationOverlap_image.ge).op).hom (overlapSections g))
  rw [Scheme.basicOpen_res]
  exact (inf_eq_right.mpr (W_le_overlap g)).symm

theorem overlapOn_ideal {T : ambientXL.Opens} (hT : T ≤ X₀₁) (hA : IsAffineOpen T) :
    overlapCurveIdeal.map (overlapOn hT) = iC.ker.ideal ⟨T, hA⟩ := by
  erw [overlapOn, ← Ideal.map_map, overlapSections_ideal]
  exact iC.ker.map_ideal (U := ⟨T, hA⟩)
    (V := ⟨normalizationMap ''ᵁ normalizationOverlap,
      normalizationOverlap_isAffine.image_of_isOpenImmersion normalizationMap⟩)
    (hT.trans normalizationOverlap_image.ge)

private theorem overlapOn_unit (g : S) {T : ambientXL.Opens} (hT : T ≤ W g) :
    IsUnit (overlapOn (hT.trans (W_le_overlap g)) g) := by
  have hu : IsUnit (secRes sAmbientXL (ambientXL.basicOpen_le (overlapSections g))
      (overlapSections g)) := ambientXL.toRingedSpace.isUnit_res_basicOpen (overlapSections g)
  have h := hu.map (secRes sAmbientXL hT).toRingHom
  change IsUnit (secRes sAmbientXL hT (secRes sAmbientXL _ (overlapSections g))) at h
  rw [← AlgHom.comp_apply, secRes_comp] at h
  exact h

/-- The ambient smooth-chart algebra evaluated on any smaller principal open. -/
def chartToSections (a : SmoothIncidenceChart) {T : ambientXL.Opens}
    (hT : T ≤ W (chartDenominator a)) : SmoothIncidenceRing a →+* Sec sAmbientXL T :=
  IsLocalization.Away.lift (chartDenominator a)
    (g := overlapOn (hT.trans (W_le_overlap _))) (overlapOn_unit _ hT)

theorem chartToSections_algebraMap (a : SmoothIncidenceChart) {T : ambientXL.Opens}
    (hT : T ≤ W (chartDenominator a)) (g : S) :
    chartToSections a hT (algebraMap S (SmoothIncidenceRing a) g) =
      overlapOn (hT.trans (W_le_overlap _)) g :=
  IsLocalization.Away.lift_eq _ _ _

/-- Localized chart evaluation commutes strictly with section restriction. -/
theorem chartToSections_restrict (a : SmoothIncidenceChart) {T U : ambientXL.Opens}
    (hU : U ≤ W (chartDenominator a)) (h : T ≤ U) :
    (secRes sAmbientXL h).toRingHom.comp (chartToSections a hU) =
      chartToSections a (h.trans hU) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (chartDenominator a))
  apply RingHom.ext
  intro g
  change secRes sAmbientXL h (chartToSections a hU (algebraMap S _ g)) =
    chartToSections a (h.trans hU) (algebraMap S _ g)
  rw [chartToSections_algebraMap, chartToSections_algebraMap]
  change secRes sAmbientXL h (secRes sAmbientXL _ (overlapSections g)) =
    secRes sAmbientXL _ (overlapSections g)
  rw [← AlgHom.comp_apply, secRes_comp]

/-- The four ambient equations restrict to the exact hypersurface incidence ideal. -/
theorem chartToSections_ideal (a : SmoothIncidenceChart) {T : ambientXL.Opens}
    (hT : T ≤ W (chartDenominator a)) (hA : IsAffineOpen T) :
    Ideal.span (Set.range (chartToSections a hT ∘ chartNormals a)) =
      iC.ker.ideal ⟨T, hA⟩ := by
  rw [Set.range_comp, ← Ideal.map_span, ← chartNormals_curveIdeal, Ideal.map_map]
  have he : (chartToSections a hT).comp (algebraMap S (SmoothIncidenceRing a)) =
      overlapOn (hT.trans (W_le_overlap _)) := RingHom.ext (chartToSections_algebraMap a hT)
  rw [he, overlapOn_ideal]

private theorem overlapChartSections_hypersurface (a : SmoothIncidenceChart) :
    overlapChartSections (chartNormalPolynomial a 0) = 0 := by
  change overlapChartSections (overlapPolynomialMap pfaffianGenericF) = 0
  rw [overlapChartSections_polynomial, overlapPolynomialSections, RingHom.comp_apply,
    ambientPolynomialMap_sextic_eq_zero, map_zero]

/-- The first retained ambient normal is exactly the hypersurface equation. -/
theorem chartToSections_hypersurface (a : SmoothIncidenceChart) {T : ambientXL.Opens}
    (hT : T ≤ W (chartDenominator a)) : chartToSections a hT (chartNormals a 0) = 0 := by
  rw [chartNormals, chartToSections_algebraMap]
  change secRes sAmbientXL _
    ((normalizationMap.appIso normalizationOverlap).inv.hom
      (overlapChartSections (chartNormalPolynomial a 0))) = 0
  rw [overlapChartSections_hypersurface, map_zero, map_zero]

/-- The ordered three incidence equations after imposing the first ambient equation. -/
def chartThree (a : SmoothIncidenceChart) {T : ambientXL.Opens}
    (hT : T ≤ W (chartDenominator a)) : Fin 3 → Sec sAmbientXL T :=
  fun k ↦ chartToSections a hT (chartNormals a k.succ)

/-- The ordered four normals become `(0,t₀,t₁,t₂)` on the hypersurface. -/
theorem chartToSections_normals (a : SmoothIncidenceChart) {T : ambientXL.Opens}
    (hT : T ≤ W (chartDenominator a)) :
    chartToSections a hT ∘ chartNormals a = Fin.cons 0 (chartThree a hT) := by
  funext i
  exact Fin.cases (chartToSections_hypersurface a hT) (fun _ ↦ rfl) i

theorem chartThree_ideal (a : SmoothIncidenceChart) {T : ambientXL.Opens}
    (hT : T ≤ W (chartDenominator a)) (hA : IsAffineOpen T) :
    Ideal.span (Set.range (chartThree a hT)) = iC.ker.ideal ⟨T, hA⟩ := by
  rw [← chartToSections_ideal a hT hA, chartToSections_normals]
  apply le_antisymm
  · exact Ideal.span_mono (fun _ ⟨k, hk⟩ ↦ ⟨k.succ, hk⟩)
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Fin.cases (Ideal.zero_mem _) (fun k ↦ Ideal.subset_span ⟨k, rfl⟩) i

/-- Each smooth-chart intersection retains the fixed cover index. -/
def smoothChartFamily (a : SmoothIncidenceChart) (k : Fin coverSize) : ambientXL.Opens :=
  W (chartDenominator a) ⊓ restrictedFamily .overlap k

theorem smoothChartFamily_covers (a : SmoothIncidenceChart) :
    ⨆ k, smoothChartFamily a k = W (chartDenominator a) := by
  change (⨆ k, W (chartDenominator a) ⊓ restrictedFamily .overlap k) = _
  rw [← inf_iSup_eq, restrictedFamily_covers]
  exact inf_eq_left.mpr (W_le_overlap _)

def smoothChartCover (a : SmoothIncidenceChart) :
    FinAffineCover (W (chartDenominator a)).toScheme :=
  FinAffineCover.ofOpensFamily (smoothChartFamily a) (fun _ ↦ inf_le_left)
    (fun k ↦ (W_isAffine _).inf (restrictedFamily_isAffine .overlap k))
    (smoothChartFamily_covers a)

/-- Every tuple on every smooth chart inherits the complete regular data. -/
theorem smoothChartInter_regular_data (a : SmoothIncidenceChart) {q : ℕ}
    (α : Fin (q + 1) → Fin coverSize) :
    RegularData (opensInter (smoothChartFamily a) α)
      (IsAffineOpen.iInf (fun k ↦ (W_isAffine _).inf (restrictedFamily_isAffine .overlap (α k)))) :=
  regularData_restrict (fun k ↦ (finProdFinEquiv.symm (α k)).2) _ (by
    intro x hx
    exact (mem_opensInter _ _ _).mpr fun k ↦
      (opensInter_le (smoothChartFamily a) α k hx).2.2.2)

/-- Exact comparison with any of the three regular curve equations selected by
restriction of the frozen incidence charts. -/
theorem smoothChart_equations_compatibility (a : SmoothIncidenceChart)
    {T : ambientXL.Opens} (hT : T ≤ W (chartDenominator a)) (c : CurveDifferentialChart T) :
    chartToSections a hT ∘ chartNormals a = Fin.cons 0 (chartThree a hT) ∧
    Ideal.span (Set.range (chartThree a hT)) = Ideal.span (Set.range c.generators) ∧
    IsPermRegular (Sec sAmbientXL T) c.generators :=
  ⟨chartToSections_normals a hT, (chartThree_ideal a hT c.isAffine).trans c.ideal_eq,
    curveChart_generators_regular c⟩

/-- Smooth-chart tuples lie in their denominator principal open. -/
theorem smoothChartInter_le (a : SmoothIncidenceChart) {q : ℕ}
    (α : Fin (q + 1) → Fin coverSize) :
    opensInter (smoothChartFamily a) α ≤ W (chartDenominator a) :=
  (opensInter_le _ α 0).trans inf_le_left

/-- Concrete compatibility for every tuple, with no chart data assumed from the caller. -/
theorem smoothChartInter_compatibility (a : SmoothIncidenceChart) {q : ℕ}
    (α : Fin (q + 1) → Fin coverSize) :
    opensInter (smoothChartFamily a) α ≤ U_C ∨
      ∃ c : CurveDifferentialChart (opensInter (smoothChartFamily a) α),
        IsPermRegular (Sec sAmbientXL _) c.generators ∧
        chartToSections a (smoothChartInter_le a α) ∘ chartNormals a =
          Fin.cons 0 (chartThree a (smoothChartInter_le a α)) ∧
        Ideal.span (Set.range (chartThree a (smoothChartInter_le a α))) =
          Ideal.span (Set.range c.generators) := by
  obtain h | ⟨t, ht, hI, _, hb⟩ := smoothChartInter_regular_data a α
  · exact Or.inl h
  · let c : CurveDifferentialChart (opensInter (smoothChartFamily a) α) :=
      ⟨IsAffineOpen.iInf (fun k ↦ (W_isAffine _).inf (restrictedFamily_isAffine .overlap (α k))),
        t, hI, hb⟩
    exact Or.inr ⟨c, ht, chartToSections_normals a _,
      (chartThree_ideal a _ c.isAffine).trans c.ideal_eq⟩

private theorem matrix_of_span_le {A : Type} [CommRing A] (t u : Fin 3 → A)
    (h : Ideal.span (Set.range u) ≤ Ideal.span (Set.range t)) :
    ∃ P : Matrix (Fin 3) (Fin 3) A, P.mulVec t = u := by
  have hu (i : Fin 3) : u i ∈ Ideal.span (Set.range t) := h (Ideal.subset_span ⟨i, rfl⟩)
  choose P hP using fun i ↦ Ideal.mem_span_range_iff_exists_fun.mp (hu i)
  exact ⟨P, funext hP⟩

/-- The two three-equation presentations have actual transition matrices in both directions. -/
theorem smoothChart_transitionMatrices (a : SmoothIncidenceChart)
    {T : ambientXL.Opens} (hT : T ≤ W (chartDenominator a)) (c : CurveDifferentialChart T) :
    ∃ P Q : Matrix (Fin 3) (Fin 3) (Sec sAmbientXL T),
      P.mulVec c.generators = chartThree a hT ∧ Q.mulVec (chartThree a hT) = c.generators := by
  have h := ((chartThree_ideal a hT c.isAffine).trans c.ideal_eq)
  obtain ⟨P, hP⟩ := matrix_of_span_le c.generators (chartThree a hT) h.le
  obtain ⟨Q, hQ⟩ := matrix_of_span_le (chartThree a hT) c.generators h.ge
  exact ⟨P, Q, hP, hQ⟩

/-- Complement compatibility also holds after any smooth-chart localization. -/
theorem smoothChart_complement (a : SmoothIncidenceChart) (g : S)
    (hg : g ∈ overlapCurveIdeal) (p : ℕ)
    (x : coherentTwo sAmbientXL CW.toAmbient p (W (chartDenominator a) ⊓ W g)) :
    W (chartDenominator a) ⊓ W g ≤ U_C ∧ x = 0 :=
  ⟨inf_le_right.trans (W_le_complement g hg),
    ambientCoherentTwo_eq_zero_of_le p ((W_isAffine _).inf (W_isAffine _))
      (inf_le_right.trans (W_le_complement g hg)) x⟩

end QcrGysinBTCurveCoverMV

end

end

import Proposal.QcrGysinBTGlobalSupportEnlarge
import Proposal.QcrGysinBTMonicTraceEval

/-!
# QcrGysinBTMVImage

Consolidated module combining: `QcrGysinBTMVImage`, `QcrGysinBTMVImageClose`.
-/

set_option autoImplicit false

section

/-!
# First-power numerator descent on the monic projection overlap

The actual projection overlap is affine, and inverse coordinate change pulls it
back to `D(x) ∩ D(z)`. The serialized numerator identity holds for every element
of the regular monic quotient. Signed-minor primitives prove that the positive
first-power supported class depends only on the numerator modulo its denominator
ideal; `mappedMonicFractionClass_eq_of_mk` specializes this to any affine
presentation map from the regular polynomial ring.

The identification of that affine presentation with the frozen
`MonicOverlapSupport`, and the comparison of its Mayer–Vietoris image with the
six-open stage-zero class, remain unproved. This module does not export
`monicOverlapFractionClass`, `mvImageUnit`, or `δ_MV_regularNumerator`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped BigOperators
open HodgeComputer.CechDeRham
open QcrSymbols QcrPfaffianFamily QcrCurveIncidence
open QcrGysinBT QcrGysinBTFinal QcrGysinBTTheorem
open QcrGysinBTGlobalBridge QcrGysinBTGlobalBridgeClose QcrGysinBTGlobalBridgeSeal
open QcrGysinBTGlobalSupportEnlarge QcrGysinBTGlobalEnlargeDet
open QcrGysinBTMonicCover QcrGysinBTRegularNumerator QcrGysinBTNumeratorBridge
open QcrGysinBTMonicProjectiveTrace QcrGysinBTMonicProjectiveTraceSeal
open QcrGysinBTMonicProjectiveTraceFinal QcrGysinBTMonicProjectiveTraceComplete
open QcrGysinBTMonicTraceEval QcrGysinBTProductEval
open QcrHypersurfaceResidue

attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] KChainMap.mapH KComplex.fibMap KComplex.fibProj
attribute [local irreducible] H_dR_support_equiv H_dR_equiv pullbackChainMap
attribute [local irreducible] sAmbientP5L ambientToProjective
attribute [local irreducible] projectiveCurveComplement projectiveHypersurfaceComplement

namespace QcrGysinBTMVImage

/-- The actual intersection of the two projection opens in the original coordinates. -/
def monicOverlapOpen : ambientP5L.Opens :=
  (projectivePr5 ⁻¹ᵁ QcrGysinClass.projectionOpen 0) ⊓
    (projectivePr5 ⁻¹ᵁ QcrGysinClass.projectionOpen 1)

/-- The overlap is an affine open of the ambient scheme. -/
theorem monicOverlapOpen_isAffine : IsAffineOpen monicOverlapOpen := by
  exact ((Proj.isAffineOpen_basicOpen QcrGysinClass.projectiveGrading
    (projectionForms (R := GenericField) 0) (QcrGysinClass.projectionForms_mem_grading 0)
    Nat.zero_lt_one).preimage projectivePr5).inf
      ((Proj.isAffineOpen_basicOpen QcrGysinClass.projectiveGrading
        (projectionForms (R := GenericField) 1) (QcrGysinClass.projectionForms_mem_grading 1)
        Nat.zero_lt_one).preimage projectivePr5)

/-- Inverse coordinate change identifies each projection open with its coordinate open. -/
theorem productInverseChange_preimage_projectionOpen (a : Fin 2) :
    productInverseChange ⁻¹ᵁ (projectivePr5 ⁻¹ᵁ QcrGysinClass.projectionOpen a) =
      projectiveProductCover.open_ (Fin.castAdd 4 a) := by
  change productInverseChange ⁻¹ᵁ (projectivePr5 ⁻¹ᵁ QcrGysinClass.projectionOpen a) =
    projectivePr5 ⁻¹ᵁ projOpen GenericField 5 (Fin.castAdd 4 a)
  rw [← Scheme.Hom.comp_preimage, show productInverseChange ≫ projectivePr5 =
    projectivePr5 ≫ projChange.inv from CategoryTheory.Limits.pullback.lift_snd _ _ _]
  rw [Scheme.Hom.comp_preimage, show QcrGysinClass.projectionOpen a =
    projChange.hom ⁻¹ᵁ projOpen GenericField 5 (Fin.castAdd 4 a) from
      (projChange_preimage_first a).symm]
  rw [← Scheme.Hom.comp_preimage projChange.inv projChange.hom,
    Iso.inv_hom_id, Scheme.Hom.id_preimage]

/-- The transported overlap is precisely `D(x) ∩ D(z)`. -/
theorem productInverseChange_preimage_monicOverlapOpen :
    productInverseChange ⁻¹ᵁ monicOverlapOpen =
      projectiveProductCover.open_ (0 : Fin 6) ⊓
        projectiveProductCover.open_ (1 : Fin 6) := by
  exact congrArg₂ (· ⊓ ·) (productInverseChange_preimage_projectionOpen 0)
    (productInverseChange_preimage_projectionOpen 1)

/-- The bounded representative maps back to the given quotient element. -/
theorem monicQuotient_regularNormalForm (u : B) :
    monicQuotient m_R (regularNormalForm u) = u := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
  exact monicQuotient_normalForm m_R m_R_monic m_R_degree_pos p

/-- Dehomogenization of the serialized numerator for every regular quotient element. -/
theorem homogeneousNumerator_boundedNumeratorOfB_dehomog0 (u : B) :
    let h := boundedNumeratorOfB u
    let b := coordinatePole h
    numeratorDehomog0 (homogeneousNumerator h b b) =
      MvPolynomial.C ((regularParameterUnit : R) ^ b) * regularNormalForm u := by
  dsimp only
  rw [homogeneousNumerator_dehomog0 _ _ _
    (fun m hm ↦ (coordinatePole_bounds _ m hm).2),
    boundedLaurentPolynomial_boundedNumeratorOfB]
  rfl

section FirstPowerBoundary

variable {A : Type} [CommRing A] {n : ℕ}

/-- Laplace expansion with one coordinate column replaced by the denominator vector. -/
theorem signed_minors_component (f : Fin (n + 1) → A)
    (α : Fin (n + 1) → Fin (n + 1)) (k : Fin (n + 1)) :
    (∑ i : Fin (n + 1), (-1 : A) ^ (i.val + k.val) * f (α i) *
      ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) A).submatrix
        (α ∘ i.succAbove) k.succAbove).det) =
      f k * ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) A).submatrix α id).det := by
  let N := (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) A).submatrix α id
  have hvec : (fun j ↦ ∑ i, f i • N j i) = f ∘ α := by
    funext j
    simp [N, Matrix.submatrix, Matrix.one_apply, eq_comm]
  have h := Matrix.det_updateCol_sum N k f
  rw [hvec, Matrix.det_succ_column _ k] at h
  simpa only [Matrix.updateCol_apply, ite_true, Matrix.submatrix_updateCol_succAbove,
    Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp, Function.comp_apply,
    smul_eq_mul, N] using h

private theorem inverse_face_product (f : Fin (n + 1) → A)
    (hf : ∀ i, IsUnit (f i)) (i : Fin (n + 1)) :
    (∏ j : Fin n, Ring.inverse (f (i.succAbove j))) =
      f i * ∏ j : Fin (n + 1), Ring.inverse (f j) := by
  rw [Fin.prod_univ_succAbove _ i, ← mul_assoc,
    Ring.mul_inverse_cancel _ (hf i), one_mul]

/-- Cancelling one denominator gives the precise signed Čech primitive. -/
theorem denominator_component_boundary (f : Fin (n + 1) → A)
    (α : Fin (n + 1) → Fin (n + 1)) (hf : ∀ i, IsUnit (f (α i)))
    (k : Fin (n + 1)) :
    (∑ i : Fin (n + 1), (-1 : A) ^ i.val *
      ((-1 : A) ^ k.val *
        ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) A).submatrix
          (α ∘ i.succAbove) k.succAbove).det *
        ∏ j : Fin n, Ring.inverse (f (α (i.succAbove j))))) =
      f k * ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) A).submatrix α id).det *
        ∏ j : Fin (n + 1), Ring.inverse (f (α j)) := by
  calc
    _ = (∑ i : Fin (n + 1), (-1 : A) ^ (i.val + k.val) * f (α i) *
        ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) A).submatrix
          (α ∘ i.succAbove) k.succAbove).det) *
          ∏ j : Fin (n + 1), Ring.inverse (f (α j)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [show (∏ j : Fin n, Ring.inverse (f (α (i.succAbove j)))) =
        f (α i) * ∏ j : Fin (n + 1), Ring.inverse (f (α j)) from
          inverse_face_product (f ∘ α) hf i, pow_add]
      ring
    _ = _ := congrArg (· * ∏ j : Fin (n + 1), Ring.inverse (f (α j)))
      (signed_minors_component f α k)

end FirstPowerBoundary

section PrincipalBoundary

variable {K : Type} [CommRing K] {X : Scheme}
variable (s : X ⟶ Spec (CommRingCat.of K))

private theorem section_isUnit_on_principal (f : Sec s ⊤) {U : X.Opens}
    (hU : U ≤ X.basicOpen (secToΓ s ⊤ f)) :
    IsUnit (secRes s (le_top : U ≤ ⊤) f) := by
  have h₀ : IsUnit (secRes s (X.basicOpen_le (secToΓ s ⊤ f)) f) :=
    X.toRingedSpace.isUnit_res_basicOpen (secToΓ s ⊤ f)
  have h := h₀.map (secRes s hU).toRingHom
  change IsUnit (secRes s hU (secRes s (X.basicOpen_le (secToΓ s ⊤ f)) f)) at h
  rw [← AlgHom.comp_apply, secRes_comp] at h
  exact h

attribute [local irreducible] Sec.commRing Sec.algebra

private def orientedFaceFraction {m l p : ℕ} (U : X.Opens)
    (f : Fin m → Sec s ⊤) (α β : Fin l → Fin m) (ω : deRhamSec s ⊤ p) :
    deRhamSec s U p :=
  (secRes s (le_top : U ≤ ⊤)
      ((1 : Matrix (Fin m) (Fin m) (Sec s ⊤)).submatrix α β).det *
    ∏ i, Ring.inverse (secRes s (le_top : U ≤ ⊤) (f (α i)))) •
      deRhamSecRes s (le_top : U ≤ ⊤) p ω

private theorem orientedFaceFraction_res {m l p : ℕ} {U V : X.Opens} (h : U ≤ V)
    (f : Fin m → Sec s ⊤) (α β : Fin l → Fin m) (ω : deRhamSec s ⊤ p)
    (hV : ∀ i, V ≤ basicOpenFam s f (α i)) :
    deRhamSecRes s h p (orientedFaceFraction s V f α β ω) =
      orientedFaceFraction s U f α β ω := by
  unfold orientedFaceFraction
  rw [deRhamSecRes_smul, map_mul, map_prod, deRhamSecRes_comp_apply]
  simp_rw [(section_isUnit_on_principal s _ (hV _)).map_ringInverse (secRes s h),
    ← AlgHom.comp_apply, secRes_comp]

/-- An explicit primitive for multiplication of a first-power numerator by one equation. -/
def firstPowerComponentPrimitive {q p : ℕ} (f : Fin (q + 2) → Sec s ⊤)
    (k : Fin (q + 2)) (ω : deRhamSec s ⊤ p) :
    cechObj s (basicOpenFam s f) p q :=
  fun α ↦ (-1 : ℤ) ^ k.val •
    orientedFaceFraction s (opensInter (basicOpenFam s f) α) f α k.succAbove ω

private theorem map_identity_minor {A T : Type} [CommRing A] [CommRing T]
    (φ : A →+* T) {m l : ℕ} (α β : Fin l → Fin m) :
    φ ((1 : Matrix (Fin m) (Fin m) A).submatrix α β).det =
      ((1 : Matrix (Fin m) (Fin m) T).submatrix α β).det := by
  simpa only [Matrix.map_one _ (map_zero φ) (map_one φ)] using
    φ.map_det_submatrix (1 : Matrix (Fin m) (Fin m) A) α β

/-- The primitive has boundary exactly the numerator multiplied by the chosen equation. -/
theorem firstPowerComponentPrimitive_diff {q p : ℕ} (f : Fin (q + 2) → Sec s ⊤)
    (k : Fin (q + 2)) (ω : deRhamSec s ⊤ p) :
    cechDiff s (basicOpenFam s f) p q (firstPowerComponentPrimitive s f k ω) =
      firstPowerCechCochain s f (f k • ω) := by
  funext α
  let U := opensInter (basicOpenFam s f) α
  have hres (i : Fin (q + 2)) :
      deRhamSecRes s (opensInter_le_face (basicOpenFam s f) α i) p
        (orientedFaceFraction s (opensInter (basicOpenFam s f) (α ∘ i.succAbove))
          f (α ∘ i.succAbove) k.succAbove ω) =
        orientedFaceFraction s U f (α ∘ i.succAbove) k.succAbove ω :=
    orientedFaceFraction_res s _ f _ _ ω
      (fun j ↦ opensInter_le (basicOpenFam s f) (α ∘ i.succAbove) j)
  change (∑ i : Fin (q + 2), (-1 : ℤ) ^ i.val •
    deRhamSecRes s (opensInter_le_face (basicOpenFam s f) α i) p
      ((-1 : ℤ) ^ k.val • orientedFaceFraction s
        (opensInter (basicOpenFam s f) (α ∘ i.succAbove)) f
        (α ∘ i.succAbove) k.succAbove ω)) = orientedFaceFraction s U f α id (f k • ω)
  simp_rw [map_zsmul, hres]
  have hminor {l : ℕ} (a b : Fin l → Fin (q + 2)) :
      secRes s (le_top : U ≤ ⊤)
        ((1 : Matrix (Fin (q + 2)) (Fin (q + 2)) (Sec s ⊤)).submatrix a b).det =
      ((1 : Matrix (Fin (q + 2)) (Fin (q + 2)) (Sec s U)).submatrix a b).det :=
    map_identity_minor (secRes s (le_top : U ≤ ⊤)).toRingHom a b
  simp only [orientedFaceFraction, deRhamSecRes_smul, hminor]
  simp only [← Int.cast_smul_eq_zsmul (Sec s U), Int.cast_pow,
    Int.cast_neg, Int.cast_one, ← mul_smul]
  rw [← Finset.sum_smul]
  congr 1
  calc
    _ = secRes s (le_top : U ≤ ⊤) (f k) *
        ((1 : Matrix (Fin (q + 2)) (Fin (q + 2)) (Sec s U)).submatrix α id).det *
          ∏ j, Ring.inverse (secRes s (le_top : U ≤ ⊤) (f (α j))) := by
      simpa only [Function.comp_apply, mul_assoc] using
        denominator_component_boundary (fun j ↦ secRes s (le_top : U ≤ ⊤) (f j)) α
          (fun i ↦ section_isUnit_on_principal s _ (opensInter_le (basicOpenFam s f) α i)) k
    _ = _ := by ring

/-- The oriented first-power cochain preserves finite sums of numerators. -/
theorem firstPowerCechCochain_sum {q p : ℕ} {ι : Type} [Fintype ι]
    (f : Fin (q + 1) → Sec s ⊤) (ω : ι → deRhamSec s ⊤ p) :
    firstPowerCechCochain s f (∑ i, ω i) = ∑ i, firstPowerCechCochain s f (ω i) := by
  funext α
  rw [show (∑ i, firstPowerCechCochain s f (ω i)) α =
    ∑ i, firstPowerCechCochain s f (ω i) α from
      Finset.sum_apply α Finset.univ (fun i ↦ firstPowerCechCochain s f (ω i))]
  let U := opensInter (basicOpenFam s f) α
  let a : Sec s U := secRes s (le_top : U ≤ ⊤)
    ((1 : Matrix (Fin (q + 1)) (Fin (q + 1)) (Sec s ⊤)).submatrix α id).det *
      ∏ j, Ring.inverse (secRes s (le_top : U ≤ ⊤) (f (α j)))
  change a • deRhamSecRes s (le_top : U ≤ ⊤) p (∑ i, ω i) =
    ∑ i, a • deRhamSecRes s (le_top : U ≤ ⊤) p (ω i)
  rw [map_sum, Finset.smul_sum]

/-- Subtraction of numerator forms is subtraction of the oriented cochains. -/
theorem firstPowerCechCochain_sub {q p : ℕ} (f : Fin (q + 1) → Sec s ⊤)
    (ω η : deRhamSec s ⊤ p) :
    firstPowerCechCochain s f (ω - η) =
      firstPowerCechCochain s f ω - firstPowerCechCochain s f η := by
  funext α
  let U := opensInter (basicOpenFam s f) α
  let a : Sec s U := secRes s (le_top : U ≤ ⊤)
    ((1 : Matrix (Fin (q + 1)) (Fin (q + 1)) (Sec s ⊤)).submatrix α id).det *
      ∏ j, Ring.inverse (secRes s (le_top : U ≤ ⊤) (f (α j)))
  change a • deRhamSecRes s (le_top : U ≤ ⊤) p (ω - η) =
    a • deRhamSecRes s (le_top : U ≤ ⊤) p ω -
      a • deRhamSecRes s (le_top : U ≤ ⊤) p η
  rw [map_sub, smul_sub]

/-- A zero numerator gives the zero oriented cochain. -/
theorem firstPowerCechCochain_zero {q p : ℕ} (f : Fin (q + 1) → Sec s ⊤) :
    firstPowerCechCochain s f (0 : deRhamSec s ⊤ p) = 0 := by
  simpa only [Finset.univ_eq_empty, Finset.sum_empty] using
    firstPowerCechCochain_sum (ι := Fin 0) s f (fun i ↦ Fin.elim0 i : Fin 0 → deRhamSec s ⊤ p)

/-- Every numerator in the denominator ideal has an explicit Čech primitive. -/
theorem firstPowerCechCochain_boundary_of_mem_span {q p : ℕ}
    (f : Fin (q + 2) → Sec s ⊤) (a : Sec s ⊤)
    (ha : a ∈ Ideal.span (Set.range f)) (ω : deRhamSec s ⊤ p) :
    ∃ η : cechObj s (basicOpenFam s f) p q,
      cechDiff s (basicOpenFam s f) p q η = firstPowerCechCochain s f (a • ω) := by
  classical
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp ha
  refine ⟨∑ i, firstPowerComponentPrimitive s f i (c i • ω), ?_⟩
  rw [map_sum]
  simp_rw [firstPowerComponentPrimitive_diff]
  rw [← firstPowerCechCochain_sum]
  congr 1
  simp_rw [smul_smul, mul_comm (f _) (c _)]
  rw [← Finset.sum_smul, hc]

attribute [local semireducible] cechDeRhamComplex cechDeRhamBicomplex in
private theorem closedCech_toTotalClass_zero {p q : ℕ} {C : FinAffineCover X}
    (c : ClosedCech s C p q) (hc : c.val = 0) : c.toTotalClass = 0 := by
  have ht : c.toTotal = 0 := by
    change (cechDeRhamBicomplex s C).totSingle (p₀ := p) (q₀ := q) rfl c.val = 0
    funext i j h
    by_cases hi : i = p
    · subst i
      have hj : j = q := by have := h.down; omega
      subst j
      simp only [KBicomplex.totSingle, ↓reduceDIte, Pi.zero_apply]
      exact hc
    · simp only [KBicomplex.totSingle, dite_eq_right hi, Pi.zero_apply]
  apply ((cechDeRhamComplex s C).mkH_eq_zero_iff _ _ _).mpr
  rw [ht]
  exact (cechDeRhamComplex s C).boundaries _ |>.zero_mem

variable [X.IsSeparated]

/-- The positive supported first-power fraction has zero class for a zero numerator. -/
theorem firstPowerSupportClass_zero {q p : ℕ}
    (hTop : IsAffineOpen (⊤ : X.Opens))
    (hTopZero : ∀ U : X.Opens, IsAffineOpen U → Subsingleton (deRhamSec s U (p + 1)))
    (f : Fin (q + 1) → Sec s ⊤)
    (hX : Nonempty (FinAffineCover X))
    (hF : Nonempty (FinAffineCover (basicOpenSup s f).toScheme)) :
    firstPowerSupportClass s hTopZero hTop f hX hF (0 : deRhamSec s ⊤ p) = 0 := by
  have hc : (firstPowerClosedCech s hTopZero hTop f (0 : deRhamSec s ⊤ p)).toTotalClass = 0 := by
    apply closedCech_toTotalClass_zero
    exact (congrArg (familyCechPullback (g := (basicOpenSup s f).ι) rfl
      (basicOpenFam s f) (basicOpenCover s hTop f).open_ id (fun _ ↦ le_rfl) p q)
        (firstPowerCechCochain_zero s f)).trans (map_zero _)
  unfold firstPowerSupportClass
  rw [firstPowerDeRhamClass_eq, hc, map_zero, map_zero]

/-- Polynomial representatives congruent modulo the denominator ideal give the same
canonical first-power de Rham class. -/
theorem firstPowerDeRhamClass_eq_of_sub_mem_span {q p : ℕ}
    (hTop : IsAffineOpen (⊤ : X.Opens))
    (hTopZero : ∀ U : X.Opens, IsAffineOpen U → Subsingleton (deRhamSec s U (p + 1)))
    (f : Fin (q + 2) → Sec s ⊤)
    (hF : Nonempty (FinAffineCover (basicOpenSup s f).toScheme))
    (a b : Sec s ⊤) (hab : a - b ∈ Ideal.span (Set.range f)) (ω : deRhamSec s ⊤ p) :
    firstPowerDeRhamClass s hTopZero hTop f hF (a • ω) =
      firstPowerDeRhamClass s hTopZero hTop f hF (b • ω) := by
  have hnum : firstPowerCechCochain s f ((a - b) • ω) =
      firstPowerCechCochain s f (a • ω) - firstPowerCechCochain s f (b • ω) :=
    (congrArg (firstPowerCechCochain s f) (sub_smul a b ω)).trans
      (firstPowerCechCochain_sub s f (a • ω) (b • ω))
  obtain ⟨η, hη⟩ := firstPowerCechCochain_boundary_of_mem_span s f (a - b) hab ω
  let C := basicOpenCover s hTop f
  have hρ (i : Fin C.m) : C.open_ i ≤
      (basicOpenSup s f).ι ⁻¹ᵁ basicOpenFam s f (id i) := le_rfl
  let ηC := familyCechPullback (g := (basicOpenSup s f).ι) rfl (basicOpenFam s f)
    C.open_ id hρ p q η
  rw [firstPowerDeRhamClass_eq, firstPowerDeRhamClass_eq]
  apply congrArg (H_dR_equiv _ hF C _)
  apply ClosedCech.toTotalClass_eq_of_closed_boundary _ _ ηC
  · funext α
    change deRhamDiff K _ p (deRhamMap (secPullback rfl _) p (η (id ∘ α))) = 0
    rw [← deRhamMap_diff,
      affineFamily_deRham_closed s hTopZero (basicOpenFam s f)
        (fun i ↦ hTop.basicOpen (secToΓ s ⊤ (f i))) η, map_zero]
  · exact (familyCechPullback_diff (g := (basicOpenSup s f).ι) rfl
      (basicOpenFam s f) C.open_ id hρ p q η).trans
        ((congrArg (familyCechPullback (g := (basicOpenSup s f).ι) rfl
          (basicOpenFam s f) C.open_ id hρ p (q + 1)) (hη.trans hnum)).trans
            (map_sub _ _ _))

/-- The positive supported class also depends only on the numerator modulo the ideal. -/
theorem firstPowerSupportClass_eq_of_sub_mem_span {q p : ℕ}
    (hTop : IsAffineOpen (⊤ : X.Opens))
    (hTopZero : ∀ U : X.Opens, IsAffineOpen U → Subsingleton (deRhamSec s U (p + 1)))
    (f : Fin (q + 2) → Sec s ⊤)
    (hX : Nonempty (FinAffineCover X))
    (hF : Nonempty (FinAffineCover (basicOpenSup s f).toScheme))
    (a b : Sec s ⊤) (hab : a - b ∈ Ideal.span (Set.range f)) (ω : deRhamSec s ⊤ p) :
    firstPowerSupportClass s hTopZero hTop f hX hF (a • ω) =
      firstPowerSupportClass s hTopZero hTop f hX hF (b • ω) :=
  congrArg (positiveConnecting rfl hX hF (Int.ofNat (p + (q + 1))))
    (firstPowerDeRhamClass_eq_of_sub_mem_span s hTop hTopZero f hF a b hab ω)

/-- The denominator ideal annihilates the positive supported first-power class.
The primitive is the signed-minor Čech primitive, transported to the actual complement cover. -/
theorem firstPowerSupportClass_smul_mem_span {q p : ℕ}
    (hTop : IsAffineOpen (⊤ : X.Opens))
    (hTopZero : ∀ U : X.Opens, IsAffineOpen U → Subsingleton (deRhamSec s U (p + 1)))
    (f : Fin (q + 2) → Sec s ⊤)
    (hX : Nonempty (FinAffineCover X))
    (hF : Nonempty (FinAffineCover (basicOpenSup s f).toScheme))
    (a : Sec s ⊤) (ha : a ∈ Ideal.span (Set.range f)) (ω : deRhamSec s ⊤ p) :
    firstPowerSupportClass s hTopZero hTop f hX hF (a • ω) = 0 := by
  have h := firstPowerSupportClass_eq_of_sub_mem_span s hTop hTopZero f hX hF
    a 0 ((sub_zero a).symm ▸ ha) ω
  exact h.trans ((congrArg (firstPowerSupportClass s hTopZero hTop f hX hF)
    (zero_smul (Sec s ⊤) ω)).trans (firstPowerSupportClass_zero s hTop hTopZero f hX hF))

end PrincipalBoundary

section MonicRepresentativeIndependence

variable {X : Scheme} [X.IsSeparated]
variable (s : X ⟶ Spec (CommRingCat.of GenericField))
variable (φ : S →ₐ[GenericField] Sec s ⊤)

/-- The four regular monic equations, mapped to the given affine presentation. -/
def mappedOverlapMonics : Fin 4 → Sec s ⊤ := fun k ↦ φ (mPoly m_R k)

/-- First-power supported class of the canonical regular representative in an affine
presentation. The geometric identification with `MonicOverlapSupport` is separate. -/
def mappedMonicFractionClass
    (hTop : IsAffineOpen (⊤ : X.Opens))
    (hTopZero : ∀ U : X.Opens, IsAffineOpen U → Subsingleton (deRhamSec s U 8))
    (hX : Nonempty (FinAffineCover X))
    (hF : Nonempty (FinAffineCover (basicOpenSup s (mappedOverlapMonics s φ)).toScheme))
    (ω : deRhamSec s ⊤ 7) (u : B) :
    H_dR_support (j := (basicOpenSup s (mappedOverlapMonics s φ)).ι) (sX := s)
      rfl hX hF 11 :=
  firstPowerSupportClass s hTopZero hTop (mappedOverlapMonics s φ) hX hF
    (φ (regularNormalForm u) • ω)

/-- Any polynomial lifting `u` gives the same positive supported fraction, with no
regular-sequence or injectivity hypothesis on the affine presentation map. -/
theorem mappedMonicFractionClass_eq_of_mk
    (hTop : IsAffineOpen (⊤ : X.Opens))
    (hTopZero : ∀ U : X.Opens, IsAffineOpen U → Subsingleton (deRhamSec s U 8))
    (hX : Nonempty (FinAffineCover X))
    (hF : Nonempty (FinAffineCover (basicOpenSup s (mappedOverlapMonics s φ)).toScheme))
    (ω : deRhamSec s ⊤ 7) (u : B) (p : S) (hp : monicQuotient m_R p = u) :
    firstPowerSupportClass s hTopZero hTop (mappedOverlapMonics s φ) hX hF (φ p • ω) =
      mappedMonicFractionClass s φ hTop hTopZero hX hF ω u := by
  have hmem : p - regularNormalForm u ∈ Ideal.span (Set.range (mPoly m_R)) := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change monicQuotient m_R (p - regularNormalForm u) = 0
    rw [map_sub, hp, monicQuotient_regularNormalForm, sub_self]
  have hmap : φ p - φ (regularNormalForm u) ∈
      Ideal.span (Set.range (mappedOverlapMonics s φ)) := by
    change φ p - φ (regularNormalForm u) ∈
      Ideal.span (Set.range (fun k : Fin 4 ↦ φ (mPoly m_R k)))
    have h := Ideal.mem_map_of_mem φ.toRingHom hmem
    rw [Ideal.map_span, ← Set.range_comp] at h
    have h' : φ (p - regularNormalForm u) ∈
        Ideal.span (Set.range (fun k : Fin 4 ↦ φ (mPoly m_R k))) := h
    exact φ.map_sub p (regularNormalForm u) ▸ h'
  exact firstPowerSupportClass_eq_of_sub_mem_span s hTop hTopZero
    (mappedOverlapMonics s φ) hX hF _ _ hmap ω

end MonicRepresentativeIndependence

end QcrGysinBTMVImage

end

end

section

/-!
# Concrete monic overlap fractions

The regular Laurent polynomial presentation maps to the actual projection
overlap. Its four denominator opens agree exactly with the frozen monic
complement. Canonical geometric support transport constructs
`monicOverlapFractionClass` in `MonicOverlapSupport`, and polynomial lifts give
the same class.

`mayerVietorisConnecting_of_lift` records the positive connecting convention at
the cocycle level. The comparison of the concrete fraction with the six-open
projective class is not established here. In particular, this module does not
select `mvImageUnit` or export `δ_MV_monicOverlapFractionClass` or
`δ_MV_regularNumerator`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped BigOperators
open HodgeComputer.CechDeRham
open QcrSymbols QcrPfaffianFamily QcrCurveIncidence
open QcrGysinBT QcrGysinBTFinal QcrGysinBTTheorem
open QcrGysinBTGlobalBridge QcrGysinBTGlobalBridgeClose QcrGysinBTGlobalBridgeSeal
open QcrGysinBTGlobalSupportEnlarge QcrGysinBTGlobalEnlargeDet
open QcrGysinBTMonicCover QcrGysinBTRegularNumerator QcrGysinBTNumeratorBridge
open QcrGysinBTMonicProjectiveTrace QcrGysinBTMonicProjectiveTraceSeal
open QcrGysinBTMonicProjectiveTraceFinal QcrGysinBTMonicProjectiveTraceComplete
open QcrGysinBTMonicTraceEval QcrGysinBTProductEval
open QcrHypersurfaceResidue

attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] KChainMap.mapH KComplex.fibMap KComplex.fibProj
attribute [local irreducible] H_dR_support_equiv H_dR_equiv pullbackChainMap
attribute [local irreducible] sAmbientP5L ambientToProjective
attribute [local irreducible] projectiveCurveComplement projectiveHypersurfaceComplement

open QcrGysinBTMonicFractions
open QcrGysinBTMVImage

namespace QcrGysinBTMVImageClose

section ConnectingFormula

attribute [local semireducible] KComplex.fib

variable {K : Type} [CommRing K]

/-- A cocycle lift through the horizontal-fiber comparison computes the positive
Mayer–Vietoris boundary, including its sign. -/
theorem mayerVietorisConnecting_of_lift (T : KChainSquare K)
    (hT : T.comparison.IsQuasiIso) (n : ℤ)
    (b : T.D.obj n) (hb : T.D.d n b = 0)
    (z : (KComplex.fib T.f).obj (n + 1))
    (hz : (KComplex.fib T.f).d (n + 1) z = 0)
    (hlift : T.comparison.f (n + 1) z =
      (0, T.D.objEq (add_sub_cancel_right n 1).symm b)) :
    mayerVietorisConnecting T hT n (T.D.mkH n b hb) =
      (KComplex.fibProj T.f).mapH (n + 1)
        ((KComplex.fib T.f).mkH (n + 1) z hz) := by
  unfold mayerVietorisConnecting
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  apply congrArg ((KComplex.fibProj T.f).mapH (n + 1))
  apply (hT.equiv (n + 1)).injective
  rw [LinearEquiv.apply_symm_apply]
  change KComplex.fibBoundary T.k n (T.D.mkH n b hb) =
    T.comparison.mapH (n + 1) ((KComplex.fib T.f).mkH (n + 1) z hz)
  rw [KChainMap.mapH_mkH]
  unfold KComplex.fibBoundary
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, KComplex.H_equiv_mkH,
    KComplex.fibConnecting_mkH]
  congr 1
  exact hlift.symm

end ConnectingFormula

/-- The forward product coordinate change, inverse to `productInverseChange`. -/
def productForwardChange : ambientP5L ⟶ ambientP5L :=
  CategoryTheory.Limits.pullback.lift projectivePrP (projectivePr5 ≫ projChange.hom)
    (by rw [Category.assoc, projChange_comp_sP5]
        exact CategoryTheory.Limits.pullback.condition)

theorem productForwardChange_comp_structure :
    productForwardChange ≫ sAmbientP5L = sAmbientP5L := by
  unfold sAmbientP5L
  exact CategoryTheory.Limits.pullback.lift_fst_assoc _ _ _ QcrGysinClass.sP

/-- The forward and frozen inverse product changes are mutually inverse. -/
theorem productForwardChange_comp_inverse :
    productForwardChange ≫ productInverseChange = 𝟙 ambientP5L := by
  apply CategoryTheory.Limits.pullback.hom_ext
  · simp only [productForwardChange, productInverseChange, Category.assoc,
      CategoryTheory.Limits.pullback.lift_fst, Category.id_comp]
  · simp only [productForwardChange, productInverseChange, Category.assoc,
      projectivePr5, CategoryTheory.Limits.pullback.lift_snd, Category.id_comp]
    rw [← Category.assoc]
    erw [CategoryTheory.Limits.pullback.lift_snd]
    rw [Category.assoc, projChange.hom_inv_id, Category.comp_id]

theorem productInverseChange_comp_forward :
    productInverseChange ≫ productForwardChange = 𝟙 ambientP5L := by
  apply CategoryTheory.Limits.pullback.hom_ext
  · simp only [productForwardChange, productInverseChange, Category.assoc,
      CategoryTheory.Limits.pullback.lift_fst, Category.id_comp]
  · simp only [productForwardChange, productInverseChange, Category.assoc,
      projectivePr5, CategoryTheory.Limits.pullback.lift_snd, Category.id_comp]
    rw [← Category.assoc]
    erw [CategoryTheory.Limits.pullback.lift_snd]
    rw [Category.assoc, projChange.inv_hom_id, Category.comp_id]

/-- The isomorphism whose hom is exactly the frozen inverse coordinate change. -/
def productInverseChangeIso : ambientP5L ≅ ambientP5L where
  hom := productInverseChange
  inv := productForwardChange
  hom_inv_id := productInverseChange_comp_forward
  inv_hom_id := productForwardChange_comp_inverse

theorem productForwardChange_preimage_first (a : Fin 2) :
    productForwardChange ⁻¹ᵁ projectiveProductCover.open_ (Fin.castAdd 4 a) =
      projectivePr5 ⁻¹ᵁ QcrGysinClass.projectionOpen a := by
  change productForwardChange ⁻¹ᵁ
    (projectivePr5 ⁻¹ᵁ projOpen GenericField 5 (Fin.castAdd 4 a)) = _
  rw [← Scheme.Hom.comp_preimage,
    show productForwardChange ≫ projectivePr5 = projectivePr5 ≫ projChange.hom from
      CategoryTheory.Limits.pullback.lift_snd _ _ _, Scheme.Hom.comp_preimage,
    projChange_preimage_first]
  rfl

section HomogeneousOpens

private theorem homogeneousSection_isUnit {A σ : Type} [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    (f : A) (z : HomogeneousLocalization.NumDenSameDeg 𝒜 (Submonoid.powers f))
    (x : Proj 𝒜) (hx : x ∈ Proj.basicOpen 𝒜 f) :
    IsUnit ((Proj 𝒜).presheaf.germ (Proj.basicOpen 𝒜 f) x hx
      ((Proj.awayToSection 𝒜 f).hom (HomogeneousLocalization.mk z))) ↔
      (z.num : A) ∉ x.asHomogeneousIdeal := by
  have he := congrArg (fun ψ ↦ ψ.hom (HomogeneousLocalization.mk z))
    (ProjectiveSpectrum.Proj.awayToSection_germ 𝒜 f x hx)
  change (Proj 𝒜).presheaf.germ (Proj.basicOpen 𝒜 f) x hx
      ((Proj.awayToSection 𝒜 f).hom (HomogeneousLocalization.mk z)) =
    (Proj.stalkIso' 𝒜 x).toCommRingCatIso.inv.hom
      (HomogeneousLocalization.mapId 𝒜 (Submonoid.powers_le.mpr hx)
        (HomogeneousLocalization.mk z)) at he
  rw [he]
  change IsUnit ((Proj.stalkIso' 𝒜 x).symm
    (HomogeneousLocalization.mapId 𝒜 (Submonoid.powers_le.mpr hx)
      (HomogeneousLocalization.mk z))) ↔ _
  erw [MulEquiv.isUnit_map (f := (Proj.stalkIso' 𝒜 x).symm),
    ← HomogeneousLocalization.isUnit_iff_isUnit_val,
    HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk,
    Localization.mk_eq_mk', IsLocalization.AtPrime.isUnit_mk'_iff]
  rfl

/-- The distinguished open of a homogeneous quotient section is the intersection
of the denominator chart and numerator distinguished open. -/
theorem homogeneousSection_basicOpen {A σ : Type} [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    (f : A) (z : HomogeneousLocalization.NumDenSameDeg 𝒜 (Submonoid.powers f)) :
    (Proj 𝒜).basicOpen ((Proj.awayToSection 𝒜 f).hom (HomogeneousLocalization.mk z)) =
      Proj.basicOpen 𝒜 f ⊓ Proj.basicOpen 𝒜 (z.num : A) := by
  ext x
  by_cases hx : x ∈ Proj.basicOpen 𝒜 f
  · erw [Scheme.mem_basicOpen _ _ x hx, homogeneousSection_isUnit]
    exact (and_iff_right hx).symm
  · exact iff_of_false
      (fun h ↦ hx ((Proj 𝒜).basicOpen_le _ h)) (fun h ↦ hx h.1)

private theorem fieldChartPolynomial_basicOpen (j : Fin 6)
    {F : MvPolynomial (Fin 6) PfaffianField} {d : ℕ} (hF : F.IsHomogeneous d) :
    (ProjSpace PfaffianField 5).basicOpen
      (projBasicOpenSecEquiv (projZeroEquiv PfaffianField 5)
        (mem_ProjGrad_X PfaffianField 5 j) Nat.zero_lt_one
        ((projAwayEquivPoly PfaffianField 5 j).symm
          (dehomogPoly PfaffianField 5 j F))) =
      projOpen PfaffianField 5 j ⊓ fieldMonicBasicOpen F := by
  have hF' : F ∈ ProjGrad PfaffianField 5 (d • 1) := by
    change F.IsHomogeneous (d • 1)
    simpa only [smul_eq_mul, mul_one] using hF
  have he : (projAwayEquivPoly PfaffianField 5 j).symm
      (dehomogPoly PfaffianField 5 j F) =
      ProjSecAway.mk (projZeroEquiv PfaffianField 5)
        (mem_ProjGrad_X PfaffianField 5 j) d F hF' := by
    apply (projAwayEquivPoly PfaffianField 5 j).injective
    rw [AlgEquiv.apply_symm_apply, projAwayEquivPoly_mk]
  rw [he]
  exact homogeneousSection_basicOpen (ProjGrad PfaffianField 5) (MvPolynomial.X j)
    ⟨d • 1, ⟨F, hF'⟩,
      ⟨MvPolynomial.X j ^ d, SetLike.pow_mem_graded d (mem_ProjGrad_X PfaffianField 5 j)⟩,
      ⟨d, rfl⟩⟩

/-- Normalized homogeneous polynomials have the exact expected distinguished
open on a product chart. -/
theorem productChartBasicOpen_eq (j : Fin 6)
    {F : MvPolynomial (Fin 6) PfaffianField} {d : ℕ} (hF : F.IsHomogeneous d) :
    productChartBasicOpen j F = projectiveProductCover.open_ j ⊓
      ambientP5LIsoProj.hom ⁻¹ᵁ fieldMonicBasicOpen F := by
  have hchart : ambientP5LIsoProj.inv ⁻¹ᵁ projectiveProductCover.open_ j =
      projOpen PfaffianField 5 j := by
    rw [← ambientP5LIsoProj_preimage_projOpen, ← Scheme.Hom.comp_preimage,
      Iso.inv_hom_id, Scheme.Hom.id_preimage]
  have he := congrArg (fun a : Γ(ProjSpace PfaffianField 5, projOpen PfaffianField 5 j) ↦
      (ProjSpace PfaffianField 5).basicOpen a)
    (productChartPolynomialEquiv_pullback j (dehomogPoly PfaffianField 5 j F))
  erw [Scheme.basicOpen_appLE, fieldChartPolynomial_basicOpen j hF] at he
  have hle := ambientP5LIsoProj.inv.preimage_mono (productChartBasicOpen_le j F)
  rw [hchart] at hle
  have hi := (inf_eq_right.mpr hle).symm.trans he
  have hh := congrArg (fun O ↦ ambientP5LIsoProj.hom ⁻¹ᵁ O) hi
  simpa only [← Scheme.Hom.comp_preimage, Iso.hom_inv_id, Scheme.Hom.id_preimage,
    Scheme.Hom.preimage_inf, ambientP5LIsoProj_preimage_projOpen] using hh

end HomogeneousOpens

section OverlapRing

/-- Coordinate change from the original overlap to the standard product charts. -/
def overlapChartMorphism : monicOverlapOpen.toScheme ⟶ ambientP5L :=
  monicOverlapOpen.ι ≫ productForwardChange

theorem overlapChartMorphism_comp_structure :
    overlapChartMorphism ≫ sAmbientP5L = monicOverlapOpen.ι ≫ sAmbientP5L := by
  rw [overlapChartMorphism, Category.assoc, productForwardChange_comp_structure]

private theorem overlapChartMorphism_le (a : Fin 2) :
    (⊤ : monicOverlapOpen.toScheme.Opens) ≤
      overlapChartMorphism ⁻¹ᵁ projectiveProductCover.open_ (Fin.castAdd 4 a) := by
  rw [overlapChartMorphism, Scheme.Hom.comp_preimage, productForwardChange_preimage_first]
  intro x _
  fin_cases a
  · exact x.property.1
  · exact x.property.2

/-- Chart-zero polynomials on the original projection overlap. -/
def overlapChartPolynomial : MvPolynomial (Fin 5) PfaffianField →ₐ[GenericField]
    Sec (monicOverlapOpen.ι ≫ sAmbientP5L) ⊤ :=
  (secPullback overlapChartMorphism_comp_structure (overlapChartMorphism_le 0)).comp
    (productChartPolynomialEquiv 0).toAlgHom

/-- The chart-zero parameter is invertible on the actual projection overlap. -/
theorem overlapChartPolynomial_parameter_isUnit :
    IsUnit (overlapChartPolynomial (MvPolynomial.X 0)) := by
  have hopen : productChartBasicOpen 0 (MvPolynomial.X (1 : Fin 6)) =
      projectiveProductCover.open_ (0 : Fin 6) ⊓ projectiveProductCover.open_ (1 : Fin 6) := by
    rw [productChartBasicOpen_eq (0 : Fin 6) (MvPolynomial.isHomogeneous_X _ _)]
    exact congrArg₂ (· ⊓ ·) rfl (ambientP5LIsoProj_preimage_projOpen 1)
  have hpoly : productChartPolynomial 0 (MvPolynomial.X (1 : Fin 6)) =
      productChartPolynomialEquiv 0 (MvPolynomial.X 0) := by
    simp [productChartPolynomial, dehomogPoly, chartVar]
  have hle : (⊤ : monicOverlapOpen.toScheme.Opens) ≤
      overlapChartMorphism ⁻¹ᵁ productChartBasicOpen 0 (MvPolynomial.X (1 : Fin 6)) := by
    rw [hopen, Scheme.Hom.preimage_inf]
    exact le_inf (overlapChartMorphism_le 0) (overlapChartMorphism_le 1)
  have hu := (productChartDenominator_isUnit 0 (MvPolynomial.X (1 : Fin 6))).map
    (secPullback overlapChartMorphism_comp_structure hle).toRingHom
  change IsUnit (secPullback overlapChartMorphism_comp_structure hle
    (secRes sAmbientP5L (productChartBasicOpen_le 0 (MvPolynomial.X (1 : Fin 6)))
      (productChartPolynomial 0 (MvPolynomial.X (1 : Fin 6))))) at hu
  rw [hpoly] at hu
  have hcomp : (secPullback overlapChartMorphism_comp_structure hle).comp
      (secRes sAmbientP5L (productChartBasicOpen_le 0 (MvPolynomial.X (1 : Fin 6)))) =
        secPullback overlapChartMorphism_comp_structure (overlapChartMorphism_le 0) := by
    ext a
    exact congrArg (fun f ↦ f.hom a)
      (Scheme.Hom.map_appLE overlapChartMorphism hle
        (homOfLE (productChartBasicOpen_le 0 (MvPolynomial.X (1 : Fin 6)))).op)
  exact (congrArg (fun f ↦ IsUnit (f (productChartPolynomialEquiv 0 (MvPolynomial.X 0))))
    hcomp) ▸ hu

attribute [local irreducible] overlapChartPolynomial

/-- Coefficient-field sections on the original overlap. -/
def overlapFieldHom : PfaffianField →ₐ[GenericField]
    Sec (monicOverlapOpen.ι ≫ sAmbientP5L) ⊤ :=
  overlapChartPolynomial.comp
    (IsScalarTower.toAlgHom GenericField PfaffianField (MvPolynomial (Fin 5) PfaffianField))

attribute [local irreducible] overlapFieldHom

/-- Polynomial evaluation at the invertible projection parameter. -/
def overlapPolynomialParameterHom : Polynomial PfaffianField →ₐ[GenericField]
    Sec (monicOverlapOpen.ι ≫ sAmbientP5L) ⊤ :=
  Polynomial.eval₂AlgHom overlapFieldHom (overlapChartPolynomial (MvPolynomial.X 0))
    (fun _ ↦ Commute.all _ _)

attribute [local irreducible] overlapPolynomialParameterHom

/-- The Laurent coefficient ring acts on the actual overlap. -/
def overlapParameterHom : R →ₐ[GenericField]
    Sec (monicOverlapOpen.ι ≫ sAmbientP5L) ⊤ :=
  IsLocalization.Away.liftAlgHom (Polynomial.X : Polynomial PfaffianField)
    (f := overlapPolynomialParameterHom)
    (by simpa only [overlapPolynomialParameterHom, Polynomial.eval₂AlgHom_apply,
      Polynomial.eval₂_X] using overlapChartPolynomial_parameter_isUnit)

attribute [local irreducible] overlapParameterHom

private def overlapRingMap : S →+*
    Sec (monicOverlapOpen.ι ≫ sAmbientP5L) ⊤ :=
  MvPolynomial.eval₂Hom overlapParameterHom.toRingHom
    (fun k ↦ overlapChartPolynomial (MvPolynomial.X k.succ))

private theorem overlapRingMap_commutes (a : GenericField) :
    overlapRingMap (algebraMap GenericField S a) =
      algebraMap GenericField (Sec (monicOverlapOpen.ι ≫ sAmbientP5L) ⊤) a := by
  rw [MvPolynomial.algebraMap_apply, overlapRingMap, MvPolynomial.eval₂Hom_C]
  exact overlapParameterHom.commutes a

/-- The exact affine presentation map on the projection overlap. -/
def overlapRingHom : S →ₐ[GenericField]
    Sec (monicOverlapOpen.ι ≫ sAmbientP5L) ⊤ where
  toRingHom := overlapRingMap
  commutes' := overlapRingMap_commutes

@[simp] theorem overlapRingHom_C (r : R) :
    overlapRingHom (MvPolynomial.C r) = overlapParameterHom r :=
  MvPolynomial.eval₂_C _ _ _

@[simp] theorem overlapRingHom_X (k : Fin 4) :
    overlapRingHom (MvPolynomial.X k) = overlapChartPolynomial (MvPolynomial.X k.succ) :=
  MvPolynomial.eval₂_X _ _ _

@[simp] theorem overlapParameterHom_algebraMap (p : Polynomial PfaffianField) :
    overlapParameterHom (algebraMap (Polynomial PfaffianField) R p) =
      overlapPolynomialParameterHom p := by
  simp only [overlapParameterHom, IsLocalization.Away.coe_liftAlgHom,
    IsLocalization.Away.lift_eq]
  rfl

@[simp] theorem overlapRingHom_parameter :
    overlapRingHom (MvPolynomial.C (regularParameterUnit : R)) =
      overlapChartPolynomial (MvPolynomial.X 0) := by
  rw [overlapRingHom_C, regularParameterUnit_val, overlapParameterHom_algebraMap]
  simp only [overlapPolynomialParameterHom, Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_X]

/-- The canonical seven-form, ordered with the two Pfaffian differentials first,
then the projection parameter and the four affine normal coordinates. -/
def overlapBaseVolume : deRhamSec (monicOverlapOpen.ι ≫ sAmbientP5L) ⊤ 7 :=
  deRhamWedge GenericField _ 2 5
    (deRhamMap overlapFieldHom 2 canonicalPfaffianTwoForm)
    (exteriorPower.ιMulti _ 5 (fun i ↦ KaehlerDifferential.D GenericField _
      (overlapChartPolynomial (MvPolynomial.X i))))

@[simp] theorem overlapRingHom_field (c : PfaffianField) :
    overlapRingHom (MvPolynomial.C (algebraMap PfaffianField R c)) =
      overlapChartPolynomial (MvPolynomial.C c) := by
  rw [IsScalarTower.algebraMap_apply PfaffianField (Polynomial PfaffianField) R,
    overlapRingHom_C, overlapParameterHom_algebraMap]
  simp only [overlapPolynomialParameterHom, Polynomial.eval₂AlgHom_apply,
    Polynomial.algebraMap_eq, Polynomial.eval₂_C, overlapFieldHom]
  rfl

/-- The regular-ring dehomogenization and the geometric chart-zero map agree
on every homogeneous polynomial, before taking any quotient. -/
theorem overlapRingHom_numeratorDehomog0 (P : MvPolynomial (Fin 6) PfaffianField) :
    overlapRingHom (numeratorDehomog0 P) =
      overlapChartPolynomial (dehomogPoly PfaffianField 5 0 P) := by
  apply RingHom.congr_fun (f := overlapRingHom.toRingHom.comp numeratorDehomog0)
    (g := overlapChartPolynomial.toRingHom.comp (dehomogPoly PfaffianField 5 0).toRingHom) _ P
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      numeratorDehomog0_C, overlapRingHom_field]
    simp [dehomogPoly]
  · intro i
    fin_cases i <;>
      simp [numeratorDehomog0, dehomogPoly, chartVar, Fin.append, Fin.addCases,
        overlapRingHom_C, overlapParameterHom_algebraMap, overlapPolynomialParameterHom,
        Polynomial.eval₂AlgHom_apply]

/-- The serialized homogeneous numerator has the exact regular normal-form
image in the geometric chart-zero presentation. -/
theorem overlapRingHom_homogeneousNumerator (u : B) :
    let b := coordinatePole (boundedNumeratorOfB u)
    overlapChartPolynomial (dehomogPoly PfaffianField 5 0
      (homogeneousNumerator (boundedNumeratorOfB u) b b)) =
      overlapChartPolynomial (MvPolynomial.X 0) ^ b * overlapRingHom (regularNormalForm u) := by
  dsimp only
  rw [← overlapRingHom_numeratorDehomog0,
    homogeneousNumerator_boundedNumeratorOfB_dehomog0, map_mul,
    map_pow (MvPolynomial.C : R →+* S), map_pow, overlapRingHom_parameter]

end OverlapRing

section MonicEquations

private def monicParameterEval (k : Fin 4) : Polynomial (Polynomial PfaffianField) →+* S :=
  Polynomial.eval₂RingHom (MvPolynomial.C.comp (algebraMap (Polynomial PfaffianField) R))
    (MvPolynomial.X k)

private theorem monicParameterEval_model (k : Fin 4) :
    monicParameterEval k (fiberMonicModel k) = mPoly m_R k := by
  simp only [monicParameterEval, mPoly, m_R, Polynomial.aeval_def, Polynomial.eval₂_map]
  rfl

/-- The monic homogeneous equations dehomogenize to the regular monic equations
in the Laurent polynomial presentation. -/
theorem numeratorDehomog0_monicHomogPoly (k : Fin 4) :
    numeratorDehomog0 (monicHomogPoly k) = mPoly m_R k := by
  suffices he : numeratorDehomog0 (monicHomogPoly k) =
      monicParameterEval k (monicDehomog0 k (monicHomogPoly k)) by
    rw [he, monicHomogPoly_dehomog0, monicParameterEval_model]
  refine MvPolynomial.hom_congr_vars
    (f₁ := numeratorDehomog0)
    (f₂ := (monicParameterEval k).comp (monicDehomog0 k).toRingHom) ?_ ?_ rfl
  · ext c
    simp only [RingHom.comp_apply, numeratorDehomog0_C]
    simp [monicParameterEval, monicDehomog0, Polynomial.algebraMap_apply,
      IsScalarTower.algebraMap_apply PfaffianField (Polynomial PfaffianField) R]
  · intro i hi _
    have hi' := monicHomogPoly_vars k hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi'
    rcases hi' with rfl | rfl | rfl
    · simp [monicParameterEval, monicDehomog0]
    · simp [monicParameterEval, monicDehomog0]
    · simp [monicParameterEval, monicDehomog0, numeratorDehomog0,
        QcrGysinBTGenFracTransform.normalIndex_ne_zero,
        QcrGysinBTGenFracTransform.normalIndex_ne_one]

end MonicEquations

section CoordinateTransport

private theorem fieldProjectionCoordinates_homogeneous (i : Fin 6) :
    (projectionCoordinates PfaffianField i).IsHomogeneous 1 := by
  fin_cases i <;> dsimp [projectionCoordinates]
  · exact ((MvPolynomial.isHomogeneous_X _ _).add
      (MvPolynomial.isHomogeneous_X _ _)).add (MvPolynomial.isHomogeneous_X _ _)
  · exact ((MvPolynomial.isHomogeneous_X _ _).add
      (MvPolynomial.isHomogeneous_X _ _)).add (MvPolynomial.isHomogeneous_X _ _)
  all_goals exact MvPolynomial.isHomogeneous_X _ _

private def fieldForwardGraded : ProjGrad PfaffianField 5 →+*ᵍ ProjGrad PfaffianField 5 where
  toRingHom := (projectionPolynomialEquiv PfaffianField).toRingHom
  map_mem {i} {x} hx := by
    change (MvPolynomial.aeval (projectionCoordinates PfaffianField) x).IsHomogeneous i
    simpa only [one_mul] using hx.aeval _ fieldProjectionCoordinates_homogeneous

private def fieldForwardChange : ProjSpace PfaffianField 5 ⟶ ProjSpace PfaffianField 5 :=
  Proj.map fieldForwardGraded
    (irrelevant_le_map_of_graded_surj _ (projectionPolynomialEquiv PfaffianField).surjective)

private theorem fieldForwardGraded_coefficient :
    fieldForwardGraded.comp coefficientGraded = coefficientGraded.comp projectionGraded := by
  apply GradedRingHom.ext
  apply RingHom.congr_fun
  apply MvPolynomial.ringHom_ext
  · intro c
    change (projectionPolynomialEquiv PfaffianField)
      (MvPolynomial.map genericToPfaffian (MvPolynomial.C c)) =
      MvPolynomial.map genericToPfaffian ((projectionPolynomialEquiv GenericField) (MvPolynomial.C c))
    rw [MvPolynomial.map_C,
      show projectionPolynomialEquiv PfaffianField (MvPolynomial.C (genericToPfaffian c)) =
        MvPolynomial.C (genericToPfaffian c) from (projectionPolynomialEquiv PfaffianField).commutes _,
      show projectionPolynomialEquiv GenericField (MvPolynomial.C c) = MvPolynomial.C c from
        (projectionPolynomialEquiv GenericField).commutes _, MvPolynomial.map_C]
  · intro i
    change (projectionPolynomialEquiv PfaffianField)
      (MvPolynomial.map genericToPfaffian (MvPolynomial.X i)) =
      MvPolynomial.map genericToPfaffian ((projectionPolynomialEquiv GenericField) (MvPolynomial.X i))
    rw [MvPolynomial.map_X]
    change MvPolynomial.aeval (projectionCoordinates PfaffianField) (MvPolynomial.X i) =
      MvPolynomial.map genericToPfaffian
        (MvPolynomial.aeval (projectionCoordinates GenericField) (MvPolynomial.X i))
    rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    fin_cases i <;> simp [projectionCoordinates]

private theorem fieldForwardChange_comp_structure :
    fieldForwardChange ≫ sProjSpace PfaffianField 5 = sProjSpace PfaffianField 5 := by
  refine projMap_comp_sProj (projZeroEquiv PfaffianField 5) (projZeroEquiv PfaffianField 5)
    fieldForwardGraded _ (fun c ↦ (projectionPolynomialEquiv PfaffianField).commutes c)
    (fun i : Fin 6 ↦ MvPolynomial.X i) (mem_ProjGrad_X PfaffianField 5) ?_
  have h := fieldForwardChange.iSup_preimage_eq_top (iSup_projOpen_eq_top PfaffianField 5)
  simpa only [fieldForwardChange, projOpen, Proj.map_preimage_basicOpen] using h

private theorem fieldForwardChange_comp_fieldToGeneric :
    fieldForwardChange ≫ fieldToGeneric = fieldToGeneric ≫ projChange.hom := by
  change Proj.map fieldForwardGraded _ ≫ Proj.map coefficientGraded _ =
    Proj.map coefficientGraded _ ≫ Proj.map projectionGraded _
  rw [← Proj.map_comp, ← Proj.map_comp]
  congr 1
  exact fieldForwardGraded_coefficient

private theorem ambientForwardChange_comm :
    ambientP5LIsoProj.inv ≫ productForwardChange =
      fieldForwardChange ≫ ambientP5LIsoProj.inv := by
  apply CategoryTheory.Limits.pullback.hom_ext
  · simp only [productForwardChange, Category.assoc,
      CategoryTheory.Limits.pullback.lift_fst, ambientP5LIsoProj_inv_projectivePrP]
    exact fieldForwardChange_comp_structure.symm
  · simp only [productForwardChange, Category.assoc,
      CategoryTheory.Limits.pullback.lift_snd, ambientP5LIsoProj_inv_projectivePr5]
    rw [← Category.assoc, ambientP5LIsoProj_inv_projectivePr5]
    exact fieldForwardChange_comp_fieldToGeneric.symm

/-- Coordinate change transports each monic homogeneous distinguished open to
its original-coordinate equation. -/
theorem productForwardChange_preimage_monic (k : Fin 4) :
    productForwardChange ⁻¹ᵁ
      (ambientP5LIsoProj.hom ⁻¹ᵁ fieldMonicBasicOpen (monicHomogPoly k)) =
        monicComplementOpen k := by
  rw [monicComplementOpen_eq_preimage]
  have hcomp : productForwardChange ≫ ambientP5LIsoProj.hom =
      ambientP5LIsoProj.hom ≫ fieldForwardChange := by
    apply (cancel_epi ambientP5LIsoProj.inv).mp
    rw [← Category.assoc, ambientForwardChange_comm]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← Scheme.Hom.comp_preimage, hcomp, Scheme.Hom.comp_preimage]
  congr 1

/-- The frozen inverse coordinate change transports the original monic opens
back to the ordered monic homogeneous opens. -/
theorem productInverseChange_preimage_monic (k : Fin 4) :
    productInverseChange ⁻¹ᵁ monicComplementOpen k =
      ambientP5LIsoProj.hom ⁻¹ᵁ fieldMonicBasicOpen (monicHomogPoly k) := by
  have h := congrArg (fun U ↦ productInverseChange ⁻¹ᵁ U)
    (productForwardChange_preimage_monic k)
  rw [← Scheme.Hom.comp_preimage productInverseChange productForwardChange,
    productInverseChange_comp_forward, Scheme.Hom.id_preimage] at h
  exact h.symm

/-- The inverse image equality for the frozen overlap also identifies its
forward image, using the verified inverse morphism. -/
theorem productForwardChange_preimage_overlap :
    productForwardChange ⁻¹ᵁ
      (projectiveProductCover.open_ (0 : Fin 6) ⊓ projectiveProductCover.open_ (1 : Fin 6)) =
        monicOverlapOpen := by
  have h := congrArg (fun U ↦ productForwardChange ⁻¹ᵁ U)
    productInverseChange_preimage_monicOverlapOpen
  rw [← Scheme.Hom.comp_preimage productForwardChange productInverseChange,
    productForwardChange_comp_inverse, Scheme.Hom.id_preimage] at h
  exact h.symm

end CoordinateTransport

section ExactComplement

/-- The actual monic complement as an open of the original projection overlap. -/
def monicOverlapComplement : monicOverlapOpen.toScheme.Opens :=
  monicOverlapOpen.ι ⁻¹ᵁ monicComplementUnion

/-- Each mapped monic equation cuts out exactly its actual complement open. -/
theorem overlapRingHom_monic_basicOpen (k : Fin 4) :
    monicOverlapOpen.toScheme.basicOpen
      (secToΓ (monicOverlapOpen.ι ≫ sAmbientP5L) ⊤
        (mappedOverlapMonics (monicOverlapOpen.ι ≫ sAmbientP5L) overlapRingHom k)) =
      monicOverlapOpen.ι ⁻¹ᵁ monicComplementOpen k := by
  unfold mappedOverlapMonics
  rw [← numeratorDehomog0_monicHomogPoly, overlapRingHom_numeratorDehomog0]
  unfold overlapChartPolynomial
  change monicOverlapOpen.toScheme.basicOpen
    (overlapChartMorphism.appLE (projectiveProductCover.open_ (0 : Fin 6)) ⊤
      (overlapChartMorphism_le 0) (productChartPolynomial 0 (monicHomogPoly k))) = _
  erw [Scheme.basicOpen_appLE]
  rw [top_inf_eq]
  change overlapChartMorphism ⁻¹ᵁ productChartBasicOpen 0 (monicHomogPoly k) = _
  erw [productChartBasicOpen_eq 0 (monicHomogPoly_isHomogeneous k), Scheme.Hom.preimage_inf,
    top_unique (overlapChartMorphism_le 0), top_inf_eq,
    overlapChartMorphism, Scheme.Hom.comp_preimage, productForwardChange_preimage_monic]

/-- The denominator complement agrees with the complement in the frozen
supported overlap, before applying any cohomology functor. -/
theorem basicOpenSup_mappedOverlapMonics :
    basicOpenSup (monicOverlapOpen.ι ≫ sAmbientP5L)
      (mappedOverlapMonics (monicOverlapOpen.ι ≫ sAmbientP5L) overlapRingHom) =
        monicOverlapComplement := by
  unfold basicOpenSup monicOverlapComplement monicComplementUnion
  rw [Scheme.Hom.preimage_iSup]
  exact iSup_congr overlapRingHom_monic_basicOpen

end ExactComplement

section OverlapSupport

/-- The actual overlap is an affine scheme. -/
theorem monicOverlap_top_isAffine : IsAffineOpen (⊤ : monicOverlapOpen.toScheme.Opens) := by
  let : IsAffine monicOverlapOpen.toScheme := monicOverlapOpen_isAffine
  exact isAffineOpen_top _

private theorem hMonicOverlap : Nonempty (FinAffineCover monicOverlapOpen.toScheme) :=
  ⟨singleOpenCover monicOverlap_top_isAffine⟩

private theorem hMonicOverlapComplement : Nonempty (FinAffineCover monicOverlapComplement.toScheme) := by
  rw [← basicOpenSup_mappedOverlapMonics]
  exact ⟨basicOpenCover _ monicOverlap_top_isAffine _⟩

private def coherentComplementCover : FinAffineCover projectionMonicComplement.toScheme :=
  regularImmersionCoverPullbackIso
    (projectiveProjectionNeighbourhood.ι.isoImage projectionMonicComplement)
    (Classical.choice (hProjectiveOpen
      (projectiveProjectionNeighbourhood.ι ''ᵁ projectionMonicComplement)))

private abbrev overlapLabel :=
  affineChartLabel projectiveProjectionCover (0 : Fin 2) ⊓
    affineChartLabel projectiveProjectionCover (1 : Fin 2)

private abbrev overlapCoherentOpen :=
  (affineIntersectionCoverSystem projectiveProjectionCover).open_ overlapLabel

private theorem overlapCoherentOpen_eq :
    overlapCoherentOpen = projectiveProjectionNeighbourhood.ι ⁻¹ᵁ monicOverlapOpen := by
  exact monicOverlap_open

private theorem monicOverlap_le_neighbourhood :
    monicOverlapOpen ≤ projectiveProjectionNeighbourhood :=
  inf_le_left.trans (le_iSup (fun a : Fin 2 ↦
    projectivePr5 ⁻¹ᵁ QcrGysinClass.projectionOpen a) 0)

private theorem overlapCoherent_range :
    (overlapCoherentOpen.ι ≫ projectiveProjectionNeighbourhood.ι).opensRange = monicOverlapOpen := by
  rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι, overlapCoherentOpen_eq,
    Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
    inf_eq_right.mpr monicOverlap_le_neighbourhood]

private theorem overlapCoherentComplement_range :
    ((projectionMonicComplement ⊓ overlapCoherentOpen).ι ≫
      projectiveProjectionNeighbourhood.ι).opensRange =
        (monicOverlapComplement.ι ≫ monicOverlapOpen.ι).opensRange := by
  rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι,
    Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι]
  rw [overlapCoherentOpen_eq]
  change projectiveProjectionNeighbourhood.ι ''ᵁ
      (projectiveProjectionNeighbourhood.ι ⁻¹ᵁ (monicComplementUnion ⊓ monicOverlapOpen)) =
    monicOverlapOpen.ι ''ᵁ (monicOverlapOpen.ι ⁻¹ᵁ monicComplementUnion)
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
    Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  exact (inf_eq_right.mpr (inf_le_right.trans monicOverlap_le_neighbourhood)).trans (inf_comm _ _)

/-- Canonical geometric identification of the concrete supported overlap with
the frozen coherent overlap presentation. -/
def monicOverlapSupportEquiv :
    H_dR_support (j := monicOverlapComplement.ι)
      (sX := monicOverlapOpen.ι ≫ sAmbientP5L)
      rfl hMonicOverlap hMonicOverlapComplement 11 ≃ₗ[GenericField] MonicOverlapSupport := by
  let D := affineIntersectionCoverSystem projectiveProjectionCover
  let J := finiteAffineSupportInclusion projectiveProjectionCover projectionMonicComplement
    coherentComplementCover
  let O := overlapCoherentOpen
  let E := projectionMonicComplement ⊓ O
  let eX : O.toScheme ≅ monicOverlapOpen.toScheme :=
    IsOpenImmersion.isoOfRangeEq (O.ι ≫ projectiveProjectionNeighbourhood.ι) monicOverlapOpen.ι
      (by rw [← Scheme.Hom.coe_opensRange, overlapCoherent_range,
              ← Scheme.Hom.coe_opensRange, Scheme.Opens.opensRange_ι])
  let eU : E.toScheme ≅ monicOverlapComplement.toScheme :=
    IsOpenImmersion.isoOfRangeEq (E.ι ≫ projectiveProjectionNeighbourhood.ι)
      (monicOverlapComplement.ι ≫ monicOverlapOpen.ι)
      (congrArg (fun U : ambientP5L.Opens ↦ (U : Set ambientP5L)) overlapCoherentComplement_range)
  have heX : eX.hom ≫ monicOverlapOpen.ι = O.ι ≫ projectiveProjectionNeighbourhood.ι :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have heU : eU.hom ≫ (monicOverlapComplement.ι ≫ monicOverlapOpen.ι) =
      E.ι ≫ projectiveProjectionNeighbourhood.ι :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have hsq : eU.hom ≫ monicOverlapComplement.ι =
      projectiveProjectionNeighbourhood.toScheme.homOfLE (inf_le_right : E ≤ O) ≫ eX.hom := by
    apply (cancel_mono monicOverlapOpen.ι).mp
    simp only [Category.assoc]
    rw [heU, heX, ← Category.assoc, Scheme.homOfLE_ι]
  change _ ≃ₗ[GenericField] J.Support
    (projectiveProjectionNeighbourhood.ι ≫ sAmbientP5L) overlapLabel 11
  exact H_dR_support_iso
    (j₁ := projectiveProjectionNeighbourhood.toScheme.homOfLE (inf_le_right : E ≤ O))
    (sX₁ := O.ι ≫ projectiveProjectionNeighbourhood.ι ≫ sAmbientP5L)
    (sU₁ := E.ι ≫ projectiveProjectionNeighbourhood.ι ≫ sAmbientP5L)
    (by simp only [← Category.assoc, Scheme.homOfLE_ι]) rfl eX eU
    (by simpa only [Category.assoc] using congrArg (fun f ↦ f ≫ sAmbientP5L) heX)
    (by simpa only [Category.assoc] using congrArg (fun f ↦ f ≫ sAmbientP5L) heU) hsq
    ⟨D.cover overlapLabel⟩ hMonicOverlap
    ⟨(D.complementSystem projectionMonicComplement coherentComplementCover).cover overlapLabel⟩
    hMonicOverlapComplement 11

private theorem hMappedOverlapMonics : Nonempty (FinAffineCover
    (basicOpenSup (monicOverlapOpen.ι ≫ sAmbientP5L)
      (mappedOverlapMonics (monicOverlapOpen.ι ≫ sAmbientP5L) overlapRingHom)).toScheme) :=
  ⟨basicOpenCover _ monicOverlap_top_isAffine _⟩

/-- Equality of the complement followed by the geometric coherent-cover
identification; both transports are canonical linear equivalences. -/
def overlapSupportPresentationEquiv :
    H_dR_support
      (j := (basicOpenSup (monicOverlapOpen.ι ≫ sAmbientP5L)
        (mappedOverlapMonics (monicOverlapOpen.ι ≫ sAmbientP5L) overlapRingHom)).ι)
      (sX := monicOverlapOpen.ι ≫ sAmbientP5L) rfl hMonicOverlap hMappedOverlapMonics 11
        ≃ₗ[GenericField] MonicOverlapSupport :=
  (H_dR_support_openEq (monicOverlapOpen.ι ≫ sAmbientP5L)
    basicOpenSup_mappedOverlapMonics hMonicOverlap hMappedOverlapMonics
    hMonicOverlapComplement 11).trans monicOverlapSupportEquiv

/-- The regular first-power monic fraction on the actual projection overlap,
transported to the frozen supported Mayer–Vietoris source. -/
def monicOverlapFractionClass (u : B) : MonicOverlapSupport :=
  overlapSupportPresentationEquiv
    (mappedMonicFractionClass (monicOverlapOpen.ι ≫ sAmbientP5L) overlapRingHom
      monicOverlap_top_isAffine (ambientChart_topZero monicOverlapOpen)
      hMonicOverlap hMappedOverlapMonics overlapBaseVolume u)

/-- Every polynomial lifting the quotient numerator gives the same concrete
supported overlap fraction, in the exact frozen Mayer–Vietoris source. -/
theorem monicOverlapFractionClass_eq_of_mk (u : B) (p : S)
    (hp : monicQuotient m_R p = u) :
    overlapSupportPresentationEquiv
      (firstPowerSupportClass (monicOverlapOpen.ι ≫ sAmbientP5L)
        (ambientChart_topZero monicOverlapOpen) monicOverlap_top_isAffine
        (mappedOverlapMonics (monicOverlapOpen.ι ≫ sAmbientP5L) overlapRingHom)
        hMonicOverlap hMappedOverlapMonics (overlapRingHom p • overlapBaseVolume)) =
      monicOverlapFractionClass u :=
  congrArg overlapSupportPresentationEquiv
    (mappedMonicFractionClass_eq_of_mk (monicOverlapOpen.ι ≫ sAmbientP5L) overlapRingHom
      monicOverlap_top_isAffine (ambientChart_topZero monicOverlapOpen)
      hMonicOverlap hMappedOverlapMonics overlapBaseVolume u p hp)

end OverlapSupport

end QcrGysinBTMVImageClose

end

end

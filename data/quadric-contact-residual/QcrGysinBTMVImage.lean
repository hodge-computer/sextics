import Proposal.QcrGysinBTGlobalEnlargeDet
import Proposal.QcrGysinBTMonicTraceEval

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

set_option autoImplicit false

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

#print axioms QcrGysinBTMVImage.homogeneousNumerator_boundedNumeratorOfB_dehomog0
#print axioms QcrGysinBTMVImage.firstPowerSupportClass_smul_mem_span
#print axioms QcrGysinBTMVImage.mappedMonicFractionClass_eq_of_mk

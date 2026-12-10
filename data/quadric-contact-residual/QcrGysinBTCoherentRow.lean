import Proposal.QcrGysinBTCoherentGysinClose

/-!
# Coherent normal fractions, affine supported cohomology, and local normal Gysin

This module develops the coherent-row model of local supported algebraic de Rham
cohomology and constructs the local geometric normal Gysin map:

1. **Coherent row & top-slot projection** (`QcrGysinBTCoherentRow`): ordered normal
   wedges `normalWedge`, first-denominator normal lifts `normalLiftMap`, the
   coherent fraction differential `d_row`, the shifted bicomplex
   `coherentRowComplex`, and the canonical projection chain map
   `coherentRowProjection`.
2. **Descent to quotient forms** (`QcrGysinBTCoherentRowClose`): presentation of
   quotient de Rham forms by ideal and conormal relations (`deRhamMap_quotient_ker`),
   the descended map `normalRowMap`, its projection formula and differential sign,
   and ideal invariance under invertible matrices (`span_mulVec_eq`).
3. **Naturality & projection quasi-isomorphism** (`QcrGysinBTCoherentRowSeal`):
   algebra-homomorphism localization maps `rowLocalizationMap` and fraction
   pushforwards `genFracMap`, the projection quasi-isomorphism
   `coherentRowProjection_isQuasiIso`, the signed normal chain map
   `normalRowChainMap`, and its strict naturality square.
4. **Matrix congruence & affine comparison** (`QcrGysinBTCoherentRowGlobal`):
   the Leibniz determinant congruence (`normalWedge_mulVec_sub_det`,
   `normalRowMap_of_matrix`), the affine alternating-Čech to augmented-algebraic
   chain isomorphism (`fibAltToAlg`), the supported-cohomology row equivalence
   `affineSupportRowEquiv`, and the local geometric normal Gysin map
   `localNormalGysin`.
5. **Unit normalization & row characterization** (`QcrGysinBTCoherentRowCompat`):
   the constant unit class `deRhamOneClass`, cohomology naturality
   `normalGysinH_natural`, the row characterization `localNormalGysin_row`,
   and the exact unit normalization `localNormalGysin_one` with `gysinUnit c = -1`.
-/

set_option autoImplicit false

noncomputable section

open HodgeComputer.CechDeRham QcrGysinBTMonicFractions
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open scoped TensorProduct BigOperators

universe v

/-! ## Part 1: Coherent row, differential, and top-slot projection -/

namespace QcrGysinBTCoherentRow

private instance fractionGroup {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
    {r : ℕ} (t : Fin r → A) (p : ℕ) : AddCommGroup (GenFrac (deRhamModule K A p) t) :=
  genFracAddCommGroup t

private instance fractionModule {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
    {r : ℕ} (t : Fin r → A) (p : ℕ) : Module K (GenFrac (deRhamModule K A p) t) :=
  inferInstance

section NormalNumerator

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
variable {r : ℕ}

/-- The ordered wedge of the differentials of all the equations. -/
def normalWedge (t : Fin r → A) : deRhamModule K A r :=
  exteriorPower.ιMulti A r (fun i ↦ KaehlerDifferential.D K A (t i))

/-- The first-denominator normal fraction of an ambient form.
Normals precede the ambient form; the displayed output degree uses `r + q`. -/
def normalLiftMap (t : Fin r → A) (q : ℕ) :
    deRhamModule K A q →ₗ[K] GenFrac (deRhamModule K A (r + q)) t :=
  ((genFracLinear t).comp (deRhamWedge K A r q (normalWedge t))).restrictScalars K

/-- Evaluation of the normal numerator in every degree. -/
theorem normalLiftMap_apply (t : Fin r → A) (q : ℕ) (ω : deRhamModule K A q) :
    normalLiftMap t q ω = genFrac (deRhamWedge K A r q (normalWedge t) ω) t := rfl

/-- The ideal of equations kills every first-denominator normal fraction. -/
theorem normalLiftMap_smul_mem_ideal (t : Fin r → A) (q : ℕ) (a : A)
    (ha : a ∈ Ideal.span (Set.range t)) (ω : deRhamModule K A q) :
    normalLiftMap t q (a • ω) = 0 :=
  (congrArg (fun x ↦ genFrac x t)
    ((deRhamWedge K A r q (normalWedge t)).map_smul a ω)).trans
      (genFrac_smul_mem_ideal t a ha _)

private theorem normalWedge_total_closed (t : Fin r → A) :
    deRhamTotalDiff K A (normalWedge (K := K) t).val = 0 := by
  change deRhamTotalDiff K A (ExteriorAlgebra.ιMulti A r
    (fun i ↦ KaehlerDifferential.D K A (t i))) = 0
  induction r with
  | zero =>
    rw [ExteriorAlgebra.ιMulti_zero_apply,
      ← map_one (algebraMap A (DeRhamAlg K A)), deRhamTotalDiff_algebraMap,
      Derivation.map_one_eq_zero, map_zero]
  | succ r ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, deRhamTotalDiff_mul,
      deRhamTotalDiff_ι_D, zero_mul, zero_add]
    exact mul_eq_zero_of_right _ (ih (Matrix.vecTail t))

/-- Ordered normal wedges are closed, without a regularity hypothesis. -/
theorem normalWedge_closed (t : Fin r → A) :
    deRhamDiff K A r (normalWedge t) = 0 :=
  Subtype.ext (normalWedge_total_closed t)

/-- Normal wedges commute with arbitrary algebra homomorphisms. -/
theorem normalWedge_map {B : Type} [CommRing B] [Algebra K B]
    (φ : A →ₐ[K] B) (t : Fin r → A) :
    deRhamMap φ r (normalWedge t) = normalWedge (φ ∘ t) := by
  simpa only [normalWedge, Function.comp_apply, kaehlerMap_D] using
    deRhamMap_ιMulti K A φ r (fun i ↦ KaehlerDifferential.D K A (t i))

theorem normalWedge_mul_differential (t : Fin r → A) (i : Fin r) :
    (normalWedge (K := K) t).val *
      ExteriorAlgebra.ι A (KaehlerDifferential.D K A (t i)) = 0 := by
  let v := fun j ↦ KaehlerDifferential.D K A (t j)
  change ExteriorAlgebra.ιMulti A r v * ExteriorAlgebra.ι A (v i) = 0
  have h1 : ExteriorAlgebra.ιMulti A 1 (fun _ ↦ v i) = ExteriorAlgebra.ι A (v i) := by
    simp
  rw [← h1, ExteriorAlgebra.ιMulti_mul_ιMulti]
  apply (ExteriorAlgebra.ιMulti A (r + 1)).map_eq_zero_of_eq _
    (i := Fin.castAdd 1 i) (j := Fin.natAdd r (0 : Fin 1))
  · simp
  · intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_zero, add_zero] at hv
    exact (Nat.ne_of_lt i.isLt) hv

/-- Wedges containing a normal differential vanish before taking fractions. -/
theorem normalLiftMap_normalDifferential (t : Fin r → A) (q : ℕ) (i : Fin r)
    (ω : deRhamModule K A q) :
    normalLiftMap t (1 + q)
      (deRhamWedge K A 1 q
        (exteriorPower.ιMulti A 1 (fun _ ↦ KaehlerDifferential.D K A (t i))) ω) = 0 := by
  have h : deRhamWedge K A r (1 + q) (normalWedge t)
      (deRhamWedge K A 1 q
        (exteriorPower.ιMulti A 1 (fun _ ↦ KaehlerDifferential.D K A (t i))) ω) = 0 := by
    apply Subtype.ext
    simp only [deRhamWedge_coe, exteriorPower.ιMulti_apply_coe,
      ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one,
      ← mul_assoc, normalWedge_mul_differential, zero_mul, ZeroMemClass.coe_zero]
  rw [normalLiftMap_apply, h]
  exact map_zero (genFracLinear t)

/-- The canonical zero-form with value one. -/
def deRhamOne : deRhamModule K A 0 :=
  exteriorPower.ιMulti A 0 Fin.elim0

/-- Right wedge of a coherent fraction with an ambient form. -/
def rightWedgeGenFrac (t : Fin r → A) (p q : ℕ)
    (x : GenFrac (deRhamModule K A p) t) (ω : deRhamModule K A q) :
    GenFrac (deRhamModule K A (p + q)) t :=
  mapNumerator t ((deRhamWedge K A p q).flip ω) x

/-- The image of the unit zero-form is the ordered normal fraction. -/
theorem normalLiftMap_one (t : Fin r → A) :
    normalLiftMap t 0 (deRhamOne (K := K) (A := A)) = genFrac (normalWedge t) t := by
  have h : deRhamWedge K A r 0 (normalWedge t) deRhamOne = normalWedge t := by
    apply Subtype.ext
    simp only [deRhamWedge_coe, deRhamOne, exteriorPower.ιMulti_apply_coe,
      ExteriorAlgebra.ιMulti_zero_apply, mul_one]
  exact congrArg (fun ω ↦ genFrac ω t) h

/-- The projection formula for ambient lifts, in every form degree. -/
theorem normalLiftMap_projection (t : Fin r → A) (q : ℕ) (ω : deRhamModule K A q) :
    normalLiftMap t q ω =
      rightWedgeGenFrac t r q (normalLiftMap t 0 (deRhamOne (K := K) (A := A))) ω := by
  rw [normalLiftMap_one, rightWedgeGenFrac, mapNumerator_genFrac]
  rfl

end NormalNumerator

section CoherentDifferential

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
variable {r : ℕ} (t : Fin r → A)

private instance localization_formallyEtale (J : Finset (Fin r)) :
    Algebra.FormallyEtale A (LocSub A t J) :=
  Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (prodSub t J))

private instance fullLocalization :
    IsLocalization.Away (∏ i, t i) (LocFull A t) :=
  inferInstanceAs (IsLocalization.Away (prodSub t Finset.univ) (LocFull A t))

/-- Localization of forms, with scalars restricted to the base field. -/
def fractionFormEquiv (p : ℕ) :
    (Localization.Away (∏ i, t i) ⊗[A] deRhamModule K A p) ≃ₗ[K]
      deRhamModule K (LocFull A t) p :=
  (deRhamModuleBaseChange K A (LocFull A t) p).restrictScalars K

private theorem fractionForm_face (p : ℕ) (i : Fin r)
    (y : Localization.Away (faceProduct t i) ⊗[A] deRhamModule K A p) :
    fractionFormEquiv t p (dropFace t i y) =
      deRhamMap (locSubMapK (K := K) t (Finset.subset_univ (Finset.univ.erase i))) p
        (deRhamModuleBaseChange K A (LocSub A t (Finset.univ.erase i)) p y) := by
  induction y using TensorProduct.inductionOn with
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb]
    exact ((deRhamMap (locSubMapK (K := K) t
      (Finset.subset_univ (Finset.univ.erase i))) p).map_add _ _).symm.trans
        (congrArg (deRhamMap (locSubMapK (K := K) t
          (Finset.subset_univ (Finset.univ.erase i))) p)
            ((deRhamModuleBaseChange K A (LocSub A t (Finset.univ.erase i)) p).map_add a b).symm)
  | tmul a ω =>
    change deRhamModuleBaseChange K A (LocFull A t) p
      (faceLocalization t i a ⊗ₜ[A] ω) = _
    erw [deRhamModuleBaseChange_tmul, deRhamModuleBaseChange_tmul]
    erw [deRhamMap_smul, ← LinearMap.comp_apply, ← deRhamMap_comp]
    congr 1
    apply congrArg (fun φ ↦ deRhamMap φ p ω)
    ext a
    exact ((locSubMap t (Finset.subset_univ (Finset.univ.erase i))).commutes a).symm

private theorem fractionForm_boundaries (p : ℕ) :
    ((fractionBoundaries (deRhamModule K A p) t).restrictScalars K).map
      (fractionFormEquiv t p).toLinearMap = localDeRhamSub K A t p := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    unfold fractionBoundaries
    rw [Submodule.restrictScalars_iSup]
    apply iSup_le
    rintro i _ ⟨y, rfl⟩
    change fractionFormEquiv t p (dropFace t i y) ∈ localDeRhamSub K A t p
    rw [fractionForm_face]
    exact le_iSup (fun j : Fin r ↦ LinearMap.range
      (deRhamMap (locSubMapK (K := K) t
        (Finset.subset_univ (Finset.univ.erase j))) p)) i ⟨_, rfl⟩
  · apply iSup_le
    rintro i _ ⟨ω, rfl⟩
    obtain ⟨y, rfl⟩ := (deRhamModuleBaseChange K A
      (LocSub A t (Finset.univ.erase i)) p).surjective ω
    exact ⟨dropFace t i y, le_iSup (fun j : Fin r ↦
      LinearMap.range (dropFace (T := deRhamModule K A p) t j)) i ⟨y, rfl⟩,
      fractionForm_face t p i y⟩

/-- The tensor-product fraction quotient is the quotient of localized forms by faces. -/
def coherentFractionEquiv (p : ℕ) :
    GenFrac (deRhamModule K A p) t ≃ₗ[K] localDeRhamObj K A t p :=
  (Submodule.Quotient.restrictScalarsEquiv K
    (fractionBoundaries (deRhamModule K A p) t)).symm.trans
      (Submodule.Quotient.equiv _ _ (fractionFormEquiv t p) (fractionForm_boundaries t p))

/-- The differential on coherent fractions, transported from localized de Rham forms. -/
def d_row (p : ℕ) :
    GenFrac (deRhamModule K A p) t →ₗ[K] GenFrac (deRhamModule K A (p + 1)) t :=
  (coherentFractionEquiv t (p + 1)).symm.toLinearMap.comp
    ((localDeRhamD t p).comp (coherentFractionEquiv t p).toLinearMap)

/-- The quotient differential is exactly the derivative of localized forms. -/
theorem coherentFractionEquiv_d_row (p : ℕ) (x : GenFrac (deRhamModule K A p) t) :
    coherentFractionEquiv t (p + 1) (d_row t p x) =
      localDeRhamD t p (coherentFractionEquiv t p x) :=
  (coherentFractionEquiv t (p + 1)).apply_symm_apply _

/-- The descended differential squares to zero. -/
theorem d_row_comp (p : ℕ) : (d_row (K := K) t (p + 1)).comp (d_row t p) = 0 := by
  apply LinearMap.ext
  intro x
  apply (coherentFractionEquiv t (p + 2)).injective
  rw [LinearMap.comp_apply, coherentFractionEquiv_d_row, coherentFractionEquiv_d_row,
    LinearMap.zero_apply, map_zero]
  exact LinearMap.congr_fun (localDeRhamD_comp t p) _

/-- Projection from the full localized forms to coherent fractions. -/
def coherentQuotient (p : ℕ) :
    deRhamModule K (LocFull A t) p →ₗ[K] GenFrac (deRhamModule K A p) t :=
  (coherentFractionEquiv t p).symm.toLinearMap.comp (localDeRhamSub K A t p).mkQ

/-- The coherent quotient commutes with the de Rham differential. -/
theorem coherentQuotient_diff (p : ℕ) (ω : deRhamModule K (LocFull A t) p) :
    coherentQuotient t (p + 1) (deRhamDiff K (LocFull A t) p ω) =
      d_row t p (coherentQuotient t p ω) := by
  apply (coherentFractionEquiv t (p + 1)).injective
  simp only [coherentQuotient, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, coherentFractionEquiv_d_row]
  rfl

/-- Evaluation of `coherentFractionEquiv` on a first-denominator fraction. -/
theorem coherentFractionEquiv_genFrac (p : ℕ) (ω : deRhamModule K A p) :
    coherentFractionEquiv t p (genFrac ω t) =
      (localDeRhamSub K A t p).mkQ
        (IsLocalization.Away.invSelf (∏ i, t i) (S := LocFull A t) •
          deRhamMap (IsScalarTower.toAlgHom K A (LocFull A t)) p ω) := by
  change Submodule.Quotient.mk
    (deRhamModuleBaseChange K A (LocFull A t) p
      (IsLocalization.Away.invSelf (∏ i, t i) ⊗ₜ[A] ω)) = _
  rw [deRhamModuleBaseChange_tmul]
  rfl

/-- Evaluation of `coherentQuotient` on a localized ambient form divided by the product. -/
theorem coherentQuotient_smul_map (p : ℕ) (ω : deRhamModule K A p) :
    coherentQuotient t p
      (IsLocalization.Away.invSelf (∏ i, t i) (S := LocFull A t) •
        deRhamMap (IsScalarTower.toAlgHom K A (LocFull A t)) p ω) = genFrac ω t := by
  apply (coherentFractionEquiv t p).injective
  rw [coherentFractionEquiv_genFrac]
  simp only [coherentQuotient, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]

/-- Evaluation of `coherentQuotient` on the wedge of a logarithmic form with an ambient form. -/
theorem coherentQuotient_theta_wedge
    (u : Fin r → (LocFull A t)ˣ)
    (hu : ∀ i, (u i : LocFull A t) = algebraMap A (LocFull A t) (t i))
    (q : ℕ) (ω : deRhamModule K A q) :
    coherentQuotient t (r + q)
      (deRhamWedge K (LocFull A t) r q (regularImmersionTheta (K := K) u)
        (deRhamMap (IsScalarTower.toAlgHom K A (LocFull A t)) q ω)) =
      genFrac (deRhamWedge K A r q (normalWedge t) ω) t := by
  have hinv : (∏ i, (↑((u i)⁻¹) : LocFull A t)) =
      IsLocalization.Away.invSelf (∏ i, t i) := by
    apply (IsLocalization.Away.algebraMap_isUnit (∏ i, t i)
      (S := LocFull A t)).mul_left_cancel
    rw [IsLocalization.Away.mul_invSelf, map_prod, ← Finset.prod_mul_distrib]
    simp only [← hu, Units.mul_inv, Finset.prod_const_one]
  have hw : exteriorPower.ιMulti (LocFull A t) r
      (fun i ↦ KaehlerDifferential.D K (LocFull A t) (u i : LocFull A t)) =
      deRhamMap (IsScalarTower.toAlgHom K A (LocFull A t)) r (normalWedge t) := by
    simp only [normalWedge, deRhamMap_ιMulti, kaehlerMap_D, hu]
    rfl
  rw [regularImmersionTheta_eq, hinv, hw, map_smul, LinearMap.smul_apply,
    ← deRhamMap_wedge]
  exact coherentQuotient_smul_map t (r + q) _

/-- A first-quadrant bicomplex concentrated in augmented Čech degree `r`. -/
def coherentRowBicomplex : KBicomplex K where
  obj p q := PLift (q = r) → GenFrac (deRhamModule K A p) t
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  dH p _ :=
    { toFun := fun x h ↦ d_row t p (x h)
      map_add' := fun x y ↦ funext fun h ↦ (d_row t p).map_add (x h) (y h)
      map_smul' := fun a x ↦ funext fun h ↦ (d_row t p).map_smul a (x h) }
  dV _ _ := 0
  dH_dH p _ := LinearMap.ext fun x ↦ funext fun h ↦
    LinearMap.congr_fun (d_row_comp t p) (x h)
  dV_dV _ _ := LinearMap.ext fun _ ↦ rfl
  comm p _ := LinearMap.ext fun _ ↦ funext fun _ ↦ (d_row t p).map_zero.symm

/-- The coherent row with its augmented Čech shift: degree `p + r` contains `Ω^p` fractions. -/
def coherentRowComplex (K : Type) [Field K] {A : Type} [CommRing A] [Algebra K A]
    {r : ℕ} (t : Fin r → A) : KComplex K :=
  (coherentRowBicomplex (K := K) t).tot

/-- Canonical projection of the top augmented Čech slot to its cokernel. -/
def topRowProjection (p : ℕ) :
    algCechDeRhamObj K t p r →ₗ[K] GenFrac (deRhamModule K A p) t :=
  (coherentQuotient t p).comp (algCechDeRhamTopEval t p)

/-- Top-slot projection commutes with the horizontal differential. -/
theorem topRowProjection_dH (p : ℕ) (x : algCechDeRhamObj K t p r) :
    topRowProjection t (p + 1) (algCechDeRhamDH t p r x) =
      d_row t p (topRowProjection t p x) :=
  (congrArg (coherentQuotient t (p + 1)) (algCechDeRhamTopEval_dH t p x)).trans
    (coherentQuotient_diff t p _)

end CoherentDifferential

private def mapTotal {K : Type} [CommRing K] (B C : KBicomplex K)
    (F : ∀ p q, B.obj p q →ₗ[K] C.obj p q) (n : ℕ) : B.totObj n →ₗ[K] C.totObj n where
  toFun x p q h := F p q (x p q h)
  map_add' x y := funext fun p ↦ funext fun q ↦ funext fun h ↦
    (F p q).map_add (x p q h) (y p q h)
  map_smul' a x := funext fun p ↦ funext fun q ↦ funext fun h ↦
    (F p q).map_smul a (x p q h)

private theorem mapTotal_comm {K : Type} [CommRing K] (B C : KBicomplex K)
    (F : ∀ p q, B.obj p q →ₗ[K] C.obj p q)
    (hH : ∀ p q x, C.dH p q (F p q x) = F (p + 1) q (B.dH p q x))
    (hV : ∀ p q x, C.dV p q (F p q x) = F p (q + 1) (B.dV p q x))
    (n : ℕ) (x : B.totObj n) :
    C.totD n (mapTotal B C F n x) = mapTotal B C F (n + 1) (B.totD n x) := by
  funext p q h
  have hpq := h.down
  cases p with
  | zero =>
    cases q with
    | zero => omega
    | succ q =>
      rw [KBicomplex.totD_zero_succ]
      exact (hV 0 q _).trans
        (congrArg (F 0 (q + 1)) (KBicomplex.totD_zero_succ B n q h x).symm)
  | succ p =>
    cases q with
    | zero =>
      rw [KBicomplex.totD_succ_zero]
      exact (hH p 0 _).trans
        (congrArg (F (p + 1) 0) (KBicomplex.totD_succ_zero B n p h x).symm)
    | succ q =>
      rw [KBicomplex.totD_succ_succ]
      change C.dH p (q + 1) (F p (q + 1) (x p (q + 1) _)) +
        (-1 : ℤ) ^ (p + 1) • C.dV (p + 1) q (F (p + 1) q (x (p + 1) q _)) =
          F (p + 1) (q + 1) (B.totD n x (p + 1) (q + 1) h)
      rw [KBicomplex.totD_succ_succ, map_add, map_zsmul, hH, hV]

section RowProjection

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
variable {c : ℕ} (t : Fin (c + 1) → A)

/-- Čech boundaries vanish in the coherent top-slot quotient. -/
theorem topRowProjection_dV (p : ℕ) (x : algCechDeRhamObj K t p c) :
    topRowProjection t p (algCechDeRhamDV t p c x) = 0 := by
  apply (coherentFractionEquiv t p).injective
  simp only [topRowProjection, coherentQuotient, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, map_zero]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    ((algCechDeRhamTopEval_mem_localDeRhamSub_iff t p _).mpr ⟨x, rfl⟩)

def projectionSlot (p q : ℕ) :
    (algCechDeRhamBicomplex K A t).obj p q →ₗ[K]
      (coherentRowBicomplex (K := K) t).obj p q where
  toFun x e := by
    obtain ⟨rfl⟩ := e
    exact topRowProjection t p x
  map_add' x y := by
    funext e
    obtain ⟨rfl⟩ := e
    exact (topRowProjection t p).map_add x y
  map_smul' a x := by
    funext e
    obtain ⟨rfl⟩ := e
    exact (topRowProjection t p).map_smul a x

private theorem projectionSlot_dH (p q : ℕ) (x : (algCechDeRhamBicomplex K A t).obj p q) :
    (coherentRowBicomplex t).dH p q (projectionSlot t p q x) =
      projectionSlot t (p + 1) q ((algCechDeRhamBicomplex K A t).dH p q x) := by
  funext e
  obtain ⟨rfl⟩ := e
  exact (topRowProjection_dH t p x).symm

private theorem projectionSlot_dV (p q : ℕ) (x : (algCechDeRhamBicomplex K A t).obj p q) :
    (coherentRowBicomplex t).dV p q (projectionSlot t p q x) =
      projectionSlot t p (q + 1) ((algCechDeRhamBicomplex K A t).dV p q x) := by
  funext e
  have hq : q = c := Nat.add_right_cancel e.down
  subst q
  exact (topRowProjection_dV t p x).symm

/-- The degreewise projection keeps the top Čech slot and kills every other slot. -/
def coherentRowProjectionNat (n : ℕ) :
    (algCechDeRhamBicomplex K A t).totObj n →ₗ[K]
      (coherentRowBicomplex (K := K) t).totObj n :=
  mapTotal _ _ (projectionSlot t) n

/-- The top-slot projection commutes with the total differential, including its signs. -/
theorem coherentRowProjectionNat_comm (n : ℕ)
    (x : (algCechDeRhamBicomplex K A t).totObj n) :
    (coherentRowBicomplex t).totD n (coherentRowProjectionNat t n x) =
      coherentRowProjectionNat t (n + 1) ((algCechDeRhamBicomplex K A t).totD n x) :=
  mapTotal_comm _ _ (projectionSlot t) (projectionSlot_dH t) (projectionSlot_dV t) n x

/-- Canonical chain map from augmented Čech–de Rham totalization to the coherent row. -/
def coherentRowProjection :
    KChainMap (algCechDeRhamBicomplex K A t).tot (coherentRowComplex K t) where
  f n := match n with
    | Int.ofNat m => coherentRowProjectionNat t m
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat m => LinearMap.ext (coherentRowProjectionNat_comm t m)
    | Int.negSucc 0 => LinearMap.ext fun _ ↦ (map_zero (coherentRowProjectionNat t 0)).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ ↦ rfl

end RowProjection

end QcrGysinBTCoherentRow

/-! ## Part 2: Descent of coherent normal fractions to quotient forms -/

namespace QcrGysinBTCoherentRowClose

open QcrGysinBTCoherentRow

section AlternatingDescent

variable {R M N P : Type} [CommRing R]
variable [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
variable [Module R M] [Module R N] [Module R P]

private theorem alternating_eq_of_comp_eq {n : ℕ} (q : M →ₗ[R] N)
    (F : M [⋀^Fin n]→ₗ[R] P)
    (hF : ∀ v i x, q x = 0 → F (Function.update v i x) = 0)
    (v w : Fin n → M) (hvw : ∀ i, q (v i) = q (w i)) : F v = F w := by
  classical
  apply sub_eq_zero.mp
  have h := F.toMultilinearMap.map_sub_map_piecewise v w Finset.univ
  simp only [Finset.piecewise_univ] at h
  change F.toMultilinearMap v - F.toMultilinearMap w = 0
  rw [h]
  apply Finset.sum_eq_zero
  intro i _
  let u := fun j ↦ if j ∈ Finset.univ → j < i then v j
    else if i = j then v j - w j else w j
  have hu : u i = v i - w i := by simp [u]
  change F u = 0
  rw [← Function.update_eq_self i u, hu]
  exact hF u i (v i - w i) (by rw [map_sub, hvw, sub_self])

private def alternatingLiftValue {n : ℕ} (q : M →ₗ[R] N)
    (hq : Function.Surjective q) (F : M [⋀^Fin n]→ₗ[R] P) (v : Fin n → N) : P :=
  F (Function.surjInv hq ∘ v)

private theorem alternatingLiftValue_comp {n : ℕ} (q : M →ₗ[R] N)
    (hq : Function.Surjective q) (F : M [⋀^Fin n]→ₗ[R] P)
    (hF : ∀ v i x, q x = 0 → F (Function.update v i x) = 0) (v : Fin n → M) :
    alternatingLiftValue q hq F (q ∘ v) = F v :=
  alternating_eq_of_comp_eq q F hF _ _
    (fun i ↦ Function.rightInverse_surjInv hq (q (v i)))

private def alternatingDesc {n : ℕ} (q : M →ₗ[R] N)
    (hq : Function.Surjective q) (F : M [⋀^Fin n]→ₗ[R] P)
    (hF : ∀ v i x, q x = 0 → F (Function.update v i x) = 0) :
    N [⋀^Fin n]→ₗ[R] P where
  toFun := alternatingLiftValue q hq F
  map_update_add' v i x y := by
    obtain ⟨u, rfl⟩ := hq.comp_left v
    obtain ⟨x, rfl⟩ := hq x
    obtain ⟨y, rfl⟩ := hq y
    simp only [← map_add, ← Function.comp_update,
      alternatingLiftValue_comp q hq F hF, F.map_update_add]
  map_update_smul' v i a x := by
    obtain ⟨u, rfl⟩ := hq.comp_left v
    obtain ⟨x, rfl⟩ := hq x
    simp only [← map_smul, ← Function.comp_update,
      alternatingLiftValue_comp q hq F hF, F.map_update_smul, RingHom.id_apply]
  map_eq_zero_of_eq' v i j hv hij :=
    F.map_eq_zero_of_eq _ (congrArg (Function.surjInv hq) hv) hij

end AlternatingDescent

section QuotientForms

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
variable {r : ℕ}

/-- Ideal multiples and exterior monomials containing a normal differential. -/
def rowRelations (f : Fin r → A) (q : ℕ) : Submodule A (deRhamModule K A q) :=
  Submodule.span A
    ({w | ∃ a ∈ Ideal.span (Set.range f), ∃ eta : deRhamModule K A q, w = a • eta} ∪
      {w | ∃ v : Fin q → KaehlerDifferential K A, ∃ i : Fin q, ∃ k : Fin r,
        v i = KaehlerDifferential.D K A (f k) ∧ w = exteriorPower.ιMulti A q v})

private def conormalRelations (f : Fin r → A) : Submodule A (KaehlerDifferential K A) :=
  Submodule.span A
    ({w | ∃ a ∈ Ideal.span (Set.range f), ∃ eta : KaehlerDifferential K A, w = a • eta} ∪
      Set.range (fun i ↦ KaehlerDifferential.D K A (f i)))

private theorem conormalRelations_smul (f : Fin r → A) (a : A)
    (ha : a ∈ Ideal.span (Set.range f)) (eta : KaehlerDifferential K A) :
    a • eta ∈ conormalRelations (K := K) f :=
  Submodule.subset_span (Or.inl ⟨a, ha, eta, rfl⟩)

private theorem conormalRelations_D (f : Fin r → A) (a : A)
    (ha : a ∈ Ideal.span (Set.range f)) :
    KaehlerDifferential.D K A a ∈ conormalRelations f := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)
  | zero => simpa only [map_zero] using (conormalRelations (K := K) f).zero_mem
  | add a b _ _ ha hb =>
    simpa only [map_add] using (conormalRelations f).add_mem ha hb
  | smul a b hb hdb =>
    change KaehlerDifferential.D K A (a * b) ∈ _
    rw [Derivation.leibniz]
    exact (conormalRelations f).add_mem
      ((conormalRelations f).smul_mem a hdb) (conormalRelations_smul f b hb _)

private abbrev ConormalQuotient (f : Fin r → A) :=
  KaehlerDifferential K A ⧸ conormalRelations (K := K) f

private theorem conormalQuotient_torsion (f : Fin r → A) :
    Module.IsTorsionBySet A (ConormalQuotient (K := K) f) (Ideal.span (Set.range f)) := by
  intro w a
  induction w using Submodule.Quotient.induction_on with
  | H w =>
    change (conormalRelations f).mkQ (a.val • w) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr (conormalRelations_smul f a.val a.property w)

private instance conormalQuotientModule (f : Fin r → A) :
    Module (A ⧸ Ideal.span (Set.range f)) (ConormalQuotient (K := K) f) :=
  (conormalQuotient_torsion f).module

private instance conormalQuotientTower (f : Fin r → A) :
    IsScalarTower K (A ⧸ Ideal.span (Set.range f)) (ConormalQuotient (K := K) f) :=
  (conormalQuotient_torsion f).isScalarTower

private def quotientDifferentialLinear (f : Fin r → A) :
    (A ⧸ Ideal.span (Set.range f)) →ₗ[K] ConormalQuotient (K := K) f :=
  ((Ideal.Quotient.mkₐ K (Ideal.span (Set.range f))).toLinearMap.liftOfSurjective
    Ideal.Quotient.mk_surjective)
    ⟨((conormalRelations f).mkQ.restrictScalars K).comp
      (KaehlerDifferential.D K A).toLinearMap, by
        intro a ha
        apply (Submodule.Quotient.mk_eq_zero _).mpr
        exact conormalRelations_D f a (Ideal.Quotient.eq_zero_iff_mem.mp ha)⟩

private theorem quotientDifferentialLinear_mk (f : Fin r → A) (a : A) :
    quotientDifferentialLinear (K := K) f (Ideal.Quotient.mk _ a) =
      (conormalRelations f).mkQ (KaehlerDifferential.D K A a) :=
  LinearMap.equivOfSurjective_apply _ _

private def quotientDifferential (f : Fin r → A) :
    Derivation K (A ⧸ Ideal.span (Set.range f)) (ConormalQuotient (K := K) f) where
  toLinearMap := quotientDifferentialLinear f
  map_one_eq_zero' := by
    change quotientDifferentialLinear f (Ideal.Quotient.mk _ 1) = 0
    rw [quotientDifferentialLinear_mk, Derivation.map_one_eq_zero, map_zero]
  leibniz' a b := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    change quotientDifferentialLinear f (Ideal.Quotient.mk _ (a * b)) = _
    rw [quotientDifferentialLinear_mk, Derivation.leibniz, map_add, map_smul, map_smul,
      quotientDifferentialLinear_mk, quotientDifferentialLinear_mk]
    rfl

private theorem quotientDifferential_lift_map (f : Fin r → A)
    (w : KaehlerDifferential K A) :
    (quotientDifferential f).liftKaehlerDifferential
      (kaehlerMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range f))) w) =
      (conormalRelations (K := K) f).mkQ w := by
  have hmem : w ∈ Submodule.span A (Set.range (KaehlerDifferential.D K A)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  induction hmem using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨a, rfl⟩ := hw
    rw [kaehlerMap_D, Derivation.liftKaehlerDifferential_comp_D]
    exact quotientDifferentialLinear_mk f a
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul a w _ hw =>
    rw [kaehlerMap_smul, map_smul, hw, map_smul]
    rfl

private theorem kaehlerMap_quotient_ker_le (f : Fin r → A) (w : KaehlerDifferential K A)
    (hw : kaehlerMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range f))) w = 0) :
    w ∈ conormalRelations (K := K) f := by
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change (conormalRelations f).mkQ w = 0
  rw [← quotientDifferential_lift_map, hw, map_zero]

private def quotientAlternating (f : Fin r → A) (q : ℕ) :
    (KaehlerDifferential K A) [⋀^Fin q]→ₗ[A] (deRhamModule K A q ⧸ rowRelations f q) :=
  (rowRelations f q).mkQ.compAlternatingMap (exteriorPower.ιMulti A q)

private theorem quotientAlternating_normal (f : Fin r → A) (q : ℕ)
    (v : Fin q → KaehlerDifferential K A) (i : Fin q) (k : Fin r) :
    quotientAlternating f q (Function.update v i (KaehlerDifferential.D K A (f k))) = 0 := by
  classical
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact Submodule.subset_span (Or.inr ⟨_, i, k, by simp, rfl⟩)

private theorem quotientAlternating_conormal (f : Fin r → A) (q : ℕ)
    (v : Fin q → KaehlerDifferential K A) (i : Fin q) (w : KaehlerDifferential K A)
    (hw : w ∈ conormalRelations f) : quotientAlternating f q (Function.update v i w) = 0 := by
  classical
  induction hw using Submodule.span_induction with
  | mem w hw =>
    rcases hw with ⟨a, ha, eta, rfl⟩ | ⟨k, rfl⟩
    · rw [AlternatingMap.map_update_smul]
      change (rowRelations f q).mkQ (a • exteriorPower.ιMulti A q (Function.update v i eta)) = 0
      exact (Submodule.Quotient.mk_eq_zero _).mpr
        (Submodule.subset_span (Or.inl ⟨a, ha, _, rfl⟩))
    · exact quotientAlternating_normal f q v i k
  | zero => exact (quotientAlternating f q).map_coord_zero i (Function.update_self i 0 v)
  | add x y _ _ hx hy =>
    rw [AlternatingMap.map_update_add, hx, hy, add_zero]
  | smul a w _ hw =>
    rw [AlternatingMap.map_update_smul, hw, smul_zero]

private theorem quotientForms_torsion (f : Fin r → A) (q : ℕ) :
    Module.IsTorsionBySet A (deRhamModule K A q ⧸ rowRelations f q)
      (Ideal.span (Set.range f)) := by
  intro w a
  induction w using Submodule.Quotient.induction_on with
  | H w =>
    change (rowRelations f q).mkQ (a.val • w) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.subset_span (Or.inl ⟨a.val, a.property, w, rfl⟩))

private instance quotientFormsModule (f : Fin r → A) (q : ℕ) :
    Module (A ⧸ Ideal.span (Set.range f)) (deRhamModule K A q ⧸ rowRelations f q) :=
  (quotientForms_torsion f q).module

private instance quotientFormsTower (f : Fin r → A) (q : ℕ) :
    IsScalarTower K (A ⧸ Ideal.span (Set.range f)) (deRhamModule K A q ⧸ rowRelations f q) :=
  (quotientForms_torsion f q).isScalarTower

private def quotientAlternatingDescA (f : Fin r → A) (q : ℕ) :
    (KaehlerDifferential K (A ⧸ Ideal.span (Set.range f))) [⋀^Fin q]→ₗ[A]
      (deRhamModule K A q ⧸ rowRelations f q) :=
  alternatingDesc (KaehlerDifferential.map K K A (A ⧸ Ideal.span (Set.range f)))
    (KaehlerDifferential.map_surjective_of_surjective K K A _ Ideal.Quotient.mk_surjective)
    (quotientAlternating f q) (fun v i w hw ↦
      quotientAlternating_conormal f q v i w (kaehlerMap_quotient_ker_le f w hw))

private def quotientAlternatingDesc (f : Fin r → A) (q : ℕ) :
    (KaehlerDifferential K (A ⧸ Ideal.span (Set.range f)))
      [⋀^Fin q]→ₗ[A ⧸ Ideal.span (Set.range f)]
      (deRhamModule K A q ⧸ rowRelations f q) where
  toFun := quotientAlternatingDescA f q
  map_update_add' v i x y := (quotientAlternatingDescA f q).map_update_add v i x y
  map_update_smul' v i a w := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    change quotientAlternatingDescA f q (Function.update v i (a • w)) =
      a • quotientAlternatingDescA f q (Function.update v i w)
    exact (quotientAlternatingDescA f q).map_update_smul v i a w
  map_eq_zero_of_eq' := (quotientAlternatingDescA f q).map_eq_zero_of_eq

private def quotientFormsInverse (f : Fin r → A) (q : ℕ) :
    deRhamModule K (A ⧸ Ideal.span (Set.range f)) q →ₗ[A ⧸ Ideal.span (Set.range f)]
      (deRhamModule K A q ⧸ rowRelations f q) :=
  exteriorPower.alternatingMapLinearEquiv (quotientAlternatingDesc f q)

private theorem quotientFormsInverse_map (f : Fin r → A) (q : ℕ) (theta : deRhamModule K A q) :
    quotientFormsInverse f q
      (deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range f))) q theta) =
      (rowRelations f q).mkQ theta := by
  have hmem : theta ∈ Submodule.span A
      (Set.range (exteriorPower.ιMulti A q (M := KaehlerDifferential K A))) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hmem using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨v, rfl⟩ := hw
    rw [deRhamMap_ιMulti]
    change exteriorPower.alternatingMapLinearEquiv (quotientAlternatingDesc f q) _ = _
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    exact alternatingLiftValue_comp
      (KaehlerDifferential.map K K A (A ⧸ Ideal.span (Set.range f))) _
      (quotientAlternating f q) (fun v i w hw ↦
        quotientAlternating_conormal f q v i w (kaehlerMap_quotient_ker_le f w hw)) v
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul a w _ hw =>
    rw [deRhamMap_smul, map_smul, hw, map_smul]
    rfl

/-- The kernel of quotient forms in every degree is generated by ideal and conormal relations. -/
theorem deRhamMap_quotient_ker (f : Fin r → A) (q : ℕ) :
    LinearMap.ker (deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range f))) q) =
      (rowRelations (K := K) f q).restrictScalars K := by
  apply le_antisymm
  · intro theta htheta
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (rowRelations f q).mkQ theta = 0
    rw [← quotientFormsInverse_map, LinearMap.mem_ker.mp htheta, map_zero]
  · intro theta htheta
    induction htheta using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨a, ha, eta, rfl⟩ | ⟨v, i, k, hv, rfl⟩
      · change deRhamMap _ q (a • eta) = 0
        rw [deRhamMap_smul]
        change Ideal.Quotient.mk _ a • _ = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_smul]
      · change deRhamMap _ q (exteriorPower.ιMulti A q v) = 0
        rw [deRhamMap_ιMulti]
        apply (exteriorPower.ιMulti _ q).map_coord_zero i
        change kaehlerMap _ (v i) = 0
        rw [hv, kaehlerMap_D]
        have hi : Ideal.Quotient.mk (Ideal.span (Set.range f)) (f k) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self k))
        change KaehlerDifferential.D K _ (Ideal.Quotient.mk _ (f k)) = 0
        rw [hi, map_zero]
    | zero => exact map_zero _
    | add x y _ _ hx hy => exact (map_add _ x y).trans (by rw [hx, hy, add_zero])
    | smul a w _ hw =>
      change deRhamMap _ q (a • w) = 0
      rw [deRhamMap_smul, LinearMap.mem_ker.mp hw, smul_zero]

end QuotientForms

section NormalDescent

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
variable {r : ℕ}

private theorem normalLiftMap_monomial_normal (t : Fin r → A) (q : ℕ)
    (v : Fin q → KaehlerDifferential K A) (i : Fin q) (k : Fin r)
    (hv : v i = KaehlerDifferential.D K A (t k)) :
    normalLiftMap t q (exteriorPower.ιMulti A q v) = 0 := by
  classical
  cases q with
  | zero => exact Fin.elim0 i
  | succ q =>
    let F := (deRhamWedge K A r (q + 1) (normalWedge t)).compAlternatingMap
      (exteriorPower.ιMulti A (q + 1))
    have hhead : ∀ w : Fin (q + 1) → KaehlerDifferential K A,
        w 0 = KaehlerDifferential.D K A (t k) → F w = 0 := by
      intro w hw
      apply Subtype.ext
      simp only [F, LinearMap.compAlternatingMap_apply, deRhamWedge_coe,
        exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply, hw,
        ← mul_assoc, normalWedge_mul_differential, zero_mul, ZeroMemClass.coe_zero]
    have h := hhead (v ∘ Equiv.swap 0 i) (by simp [hv])
    rw [AlternatingMap.map_perm] at h
    have hz := (smul_eq_zero_iff_eq (Equiv.Perm.sign (Equiv.swap 0 i))).mp h
    change genFrac (F v) t = 0
    rw [hz]
    exact map_zero (genFracLinear t)

private def normalLiftLinearA (t : Fin r → A) (q : ℕ) :
    deRhamModule K A q →ₗ[A] GenFrac (deRhamModule K A (r + q)) t :=
  (genFracLinear t).comp (deRhamWedge K A r q (normalWedge t))

private theorem rowRelations_le_ker (t : Fin r → A) (q : ℕ) :
    rowRelations (K := K) t q ≤ LinearMap.ker (normalLiftLinearA t q) := by
  apply Submodule.span_le.mpr
  rintro w (⟨a, ha, eta, rfl⟩ | ⟨v, i, k, hv, rfl⟩)
  · exact normalLiftMap_smul_mem_ideal t q a ha eta
  · exact normalLiftMap_monomial_normal t q v i k hv

/-- Normal fractions descend to the actual quotient's forms in every degree. -/
def normalRowMap (t : Fin r → A) (q : ℕ) :
    deRhamModule K (A ⧸ Ideal.span (Set.range t)) q →ₗ[K]
      GenFrac (deRhamModule K A (r + q)) t :=
  (((rowRelations t q).liftQ (normalLiftLinearA t q)
    (rowRelations_le_ker t q)).restrictScalars K).comp
      ((quotientFormsInverse t q).restrictScalars K)

/-- Evaluation on an ambient lift is the first-denominator normal fraction. -/
theorem normalRowMap_map (t : Fin r → A) (q : ℕ) (ω : deRhamModule K A q) :
    normalRowMap t q
      (deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range t))) q ω) =
      normalLiftMap t q ω := by
  change (rowRelations t q).liftQ (normalLiftLinearA t q) (rowRelations_le_ker t q)
    (quotientFormsInverse t q _) = _
  rw [quotientFormsInverse_map]
  rfl

/-- The projection formula for quotient normal fractions in every form degree. -/
theorem normalRowMap_projection (t : Fin r → A) (q : ℕ) (ω : deRhamModule K A q) :
    normalRowMap t q
      (deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range t))) q ω) =
      rightWedgeGenFrac t r q
        (normalRowMap t 0 (deRhamOne (K := K))) ω := by
  have hOne : deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range t))) 0
      (deRhamOne (K := K) (A := A)) = deRhamOne := by
    simp only [deRhamOne, deRhamMap_ιMulti]
    congr 1
    funext i
    exact Fin.elim0 i
  rw [normalRowMap_map, ← hOne, normalRowMap_map]
  exact normalLiftMap_projection t q ω

end NormalDescent

section Differential

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
variable {r : ℕ}

/-- Each normal equation is a unit on the full principal intersection. -/
private def localizedNormalUnit (f : Fin r → A) (i : Fin r) : (LocFull A f)ˣ :=
  (IsLocalization.Away.isUnit_of_dvd (∏ j, f j)
    (Finset.dvd_prod_of_mem f (Finset.mem_univ i))).unit

private theorem localizedNormalUnit_val (f : Fin r → A) (i : Fin r) :
    (localizedNormalUnit f i : LocFull A f) =
      algebraMap A (LocFull A f) (f i) :=
  IsUnit.unit_spec _

private theorem coherentQuotient_log_wedge (t : Fin r → A) (q : ℕ)
    (ω : deRhamModule K A q) :
    coherentQuotient t (r + q)
      (deRhamWedge K (LocFull A t) r q
        (regularImmersionTheta (K := K) (localizedNormalUnit t))
        (deRhamMap (IsScalarTower.toAlgHom K A (LocFull A t)) q ω)) =
      normalLiftMap t q ω :=
  coherentQuotient_theta_wedge t (localizedNormalUnit t) (localizedNormalUnit_val t) q ω

/-- Differentiating a normal fraction gives the codimension sign. -/
theorem d_row_normalLiftMap (t : Fin r → A) (q : ℕ) (ω : deRhamModule K A q) :
    d_row t (r + q) (normalLiftMap t q ω) =
      (-1 : ℤ) ^ r • normalLiftMap t (q + 1) (deRhamDiff K A q ω) := by
  rw [← coherentQuotient_log_wedge, ← coherentQuotient_diff]
  have h : deRhamDiff K (LocFull A t) (r + q)
      (deRhamWedge K (LocFull A t) r q
        (regularImmersionTheta (K := K) (localizedNormalUnit t))
        (deRhamMap (IsScalarTower.toAlgHom K A (LocFull A t)) q ω)) =
      (-1 : ℤ) ^ r • deRhamWedge K (LocFull A t) r (q + 1)
        (regularImmersionTheta (K := K) (localizedNormalUnit t))
        (deRhamMap (IsScalarTower.toAlgHom K A (LocFull A t)) (q + 1)
          (deRhamDiff K A q ω)) := by
    apply Subtype.ext
    simp only [deRhamDiff_wedge, regularImmersionTheta_closed, deRhamWedge_coe,
      ZeroMemClass.coe_zero, zero_mul, zero_add, deRhamMap_diff,
      Submodule.coe_smul_of_tower]
  rw [h, map_zsmul]
  exact congrArg (fun z ↦ (-1 : ℤ) ^ r • z)
    (coherentQuotient_log_wedge (K := K) t (q + 1) (deRhamDiff K A q ω))

/-- Differential compatibility after descending to quotient forms. -/
theorem d_row_normalRowMap (t : Fin r → A) (q : ℕ)
    (η : deRhamModule K (A ⧸ Ideal.span (Set.range t)) q) :
    d_row t (r + q) (normalRowMap t q η) =
      (-1 : ℤ) ^ r • normalRowMap t (q + 1)
        (deRhamDiff K (A ⧸ Ideal.span (Set.range t)) q η) := by
  obtain ⟨ω, rfl⟩ := QcrGysinBTCoherentGysinClose.deRhamMap_quotient_surjective
    (K := K) (Ideal.span (Set.range t)) q η
  rw [normalRowMap_map, d_row_normalLiftMap, ← deRhamMap_diff, normalRowMap_map]

end Differential

section MatrixChange

variable {A : Type} [CommRing A] {r : ℕ}

private theorem span_mulVec_le (M : Matrix (Fin r) (Fin r) A) (t : Fin r → A) :
    Ideal.span (Set.range (M.mulVec t)) ≤ Ideal.span (Set.range t) := by
  classical
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change ∑ j, M i j * t j ∈ Ideal.span (Set.range t)
  exact Submodule.sum_mem _ (fun j _ ↦ Ideal.mul_mem_left _ _
    (Ideal.subset_span (Set.mem_range_self j)))

/-- Invertible matrix changes preserve the equation ideal. -/
theorem span_mulVec_eq (M : Matrix (Fin r) (Fin r) A) (hM : IsUnit M.det)
    (t : Fin r → A) : Ideal.span (Set.range (M.mulVec t)) = Ideal.span (Set.range t) := by
  apply le_antisymm (span_mulVec_le M t)
  have h := span_mulVec_le M⁻¹ (M.mulVec t)
  simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM, Matrix.one_mulVec] using h

end MatrixChange

section LeibnizObstruction

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A]

/-- The derivative term present in a one-by-one matrix change with varying coefficients. -/
theorem normalWedge_one_mul (u a : A) :
    normalWedge (K := K) (fun _ : Fin 1 ↦ u * a) =
      u • normalWedge (K := K) (fun _ : Fin 1 ↦ a) +
        a • normalWedge (K := K) (fun _ : Fin 1 ↦ u) := by
  apply Subtype.ext
  simp only [normalWedge, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply,
    mul_one, Derivation.leibniz, Submodule.coe_add, Submodule.coe_smul_of_tower,
    map_add, map_smul]

end LeibnizObstruction

end QcrGysinBTCoherentRowClose

/-! ## Part 3: Naturality, projection quasi-isomorphism, and signed normal chain map -/

namespace QcrGysinBTCoherentRowSeal

open QcrGysinBTCoherentRow QcrGysinBTCoherentRowClose

section Naturality

variable {K A B : Type} [Field K] [CommRing A] [CommRing B]
variable [Algebra K A] [Algebra K B] {r : ℕ}

/-- Localization pushforward induced by a `K`-algebra homomorphism on a subset of equations. -/
def rowLocalizationMap (φ : A →ₐ[K] B) (t : Fin r → A)
    (J : Finset (Fin r)) : LocSub A t J →ₐ[K] LocSub B (φ ∘ t) J := by
  apply IsLocalization.Away.liftAlgHom (prodSub t J)
    (f := (IsScalarTower.toAlgHom K B (LocSub B (φ ∘ t) J)).comp φ)
  change IsUnit (algebraMap B (LocSub B (φ ∘ t) J) (φ (prodSub t J)))
  have h : φ (prodSub t J) = prodSub (φ ∘ t) J := by
    simp only [prodSub_eq, map_prod, Function.comp_apply]
  rw [h]
  exact IsLocalization.Away.algebraMap_isUnit _

/-- Action of `rowLocalizationMap` on the canonical localization map. -/
theorem rowLocalizationMap_algebraMap (φ : A →ₐ[K] B) (t : Fin r → A)
    (J : Finset (Fin r)) (a : A) :
    rowLocalizationMap φ t J (algebraMap A (LocSub A t J) a) =
      algebraMap B (LocSub B (φ ∘ t) J) (φ a) := by
  simp only [rowLocalizationMap, IsLocalization.Away.liftAlgHom_apply,
    IsLocalization.Away.lift_eq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    AlgHom.comp_apply]
  rfl

/-- `rowLocalizationMap` commutes with face inclusions between subset localizations. -/
theorem rowLocalizationMap_face (φ : A →ₐ[K] B) (t : Fin r → A)
    {I J : Finset (Fin r)} (h : I ⊆ J) :
    (rowLocalizationMap φ t J).comp (locSubMapK (K := K) t h) =
      (locSubMapK (K := K) (φ ∘ t) h).comp (rowLocalizationMap φ t I) := by
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (prodSub t I))
  ext a
  change rowLocalizationMap φ t J (locSubMap t h (algebraMap A _ a)) =
    locSubMap (φ ∘ t) h (rowLocalizationMap φ t I (algebraMap A _ a))
  rw [(locSubMap t h).commutes, rowLocalizationMap_algebraMap,
    rowLocalizationMap_algebraMap, (locSubMap (φ ∘ t) h).commutes]

private theorem rowLocalizationMap_boundaries (φ : A →ₐ[K] B) (t : Fin r → A) (p : ℕ) :
    localDeRhamSub K A t p ≤ (localDeRhamSub K B (φ ∘ t) p).comap
      (deRhamMap (rowLocalizationMap φ t Finset.univ) p) := by
  apply iSup_le
  rintro i _ ⟨ω, rfl⟩
  change deRhamMap (rowLocalizationMap φ t Finset.univ) p
    (deRhamMap (locSubMapK t (Finset.subset_univ (Finset.univ.erase i))) p ω) ∈
      localDeRhamSub K B (φ ∘ t) p
  rw [← LinearMap.comp_apply, ← deRhamMap_comp, rowLocalizationMap_face,
    deRhamMap_comp, LinearMap.comp_apply]
  exact le_iSup (fun j : Fin r ↦ LinearMap.range
    (deRhamMap (locSubMapK (K := K) (φ ∘ t)
      (Finset.subset_univ (Finset.univ.erase j))) p)) i ⟨_, rfl⟩

private def localRowMap (φ : A →ₐ[K] B) (t : Fin r → A) (p : ℕ) :
    localDeRhamObj K A t p →ₗ[K] localDeRhamObj K B (φ ∘ t) p :=
  Submodule.mapQ _ _ (deRhamMap (rowLocalizationMap φ t Finset.univ) p)
    (rowLocalizationMap_boundaries φ t p)

/-- Pushforward of coherent fractions along an algebra homomorphism. -/
def genFracMap (φ : A →ₐ[K] B) (t : Fin r → A) (p : ℕ) :
    GenFrac (deRhamModule K A p) t →ₗ[K] GenFrac (deRhamModule K B p) (φ ∘ t) :=
  (coherentFractionEquiv (φ ∘ t) p).symm.toLinearMap.comp
    ((localRowMap φ t p).comp (coherentFractionEquiv t p).toLinearMap)

private theorem coherentFractionEquiv_genFracMap (φ : A →ₐ[K] B) (t : Fin r → A)
    (p : ℕ) (x : GenFrac (deRhamModule K A p) t) :
    coherentFractionEquiv (φ ∘ t) p (genFracMap φ t p x) =
      localRowMap φ t p (coherentFractionEquiv t p x) :=
  (coherentFractionEquiv (φ ∘ t) p).apply_symm_apply _

/-- Algebra pushforward commutes with the coherent differential. -/
theorem d_row_genFracMap (φ : A →ₐ[K] B) (t : Fin r → A) (p : ℕ)
    (x : GenFrac (deRhamModule K A p) t) :
    d_row (φ ∘ t) p (genFracMap φ t p x) =
      genFracMap φ t (p + 1) (d_row t p x) := by
  apply (coherentFractionEquiv (φ ∘ t) (p + 1)).injective
  rw [coherentFractionEquiv_d_row, coherentFractionEquiv_genFracMap,
    coherentFractionEquiv_genFracMap, coherentFractionEquiv_d_row]
  generalize coherentFractionEquiv t p x = y
  induction y using Submodule.Quotient.induction_on with
  | H ω =>
    exact congrArg (fun η ↦ (localDeRhamSub K B (φ ∘ t) (p + 1)).mkQ η)
      (deRhamMap_diff (rowLocalizationMap φ t Finset.univ) p ω).symm

private theorem rowLocalizationMap_invSelf (φ : A →ₐ[K] B) (t : Fin r → A) :
    rowLocalizationMap φ t Finset.univ
      (IsLocalization.Away.invSelf (∏ i, t i) (S := LocFull A t)) =
        IsLocalization.Away.invSelf (∏ i, (φ ∘ t) i) (S := LocFull B (φ ∘ t)) := by
  apply (IsLocalization.Away.algebraMap_isUnit (∏ i, (φ ∘ t) i)
    (S := LocFull B (φ ∘ t))).mul_left_cancel
  rw [IsLocalization.Away.mul_invSelf]
  have h : algebraMap B (LocFull B (φ ∘ t)) (∏ i, (φ ∘ t) i) =
      rowLocalizationMap φ t Finset.univ (algebraMap A (LocFull A t) (∏ i, t i)) := by
    simp only [rowLocalizationMap_algebraMap, map_prod, Function.comp_apply]
  rw [h, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]

private theorem rowLocalizationMap_base (φ : A →ₐ[K] B) (t : Fin r → A) :
    (rowLocalizationMap φ t Finset.univ).comp
      (IsScalarTower.toAlgHom K A (LocFull A t)) =
        (IsScalarTower.toAlgHom K B (LocFull B (φ ∘ t))).comp φ := by
  ext a
  exact rowLocalizationMap_algebraMap φ t Finset.univ a

/-- Evaluation of pushforward on a first-denominator fraction. -/
theorem genFracMap_genFrac (φ : A →ₐ[K] B) (t : Fin r → A) (p : ℕ)
    (ω : deRhamModule K A p) :
    genFracMap φ t p (genFrac ω t) = genFrac (deRhamMap φ p ω) (φ ∘ t) := by
  apply (coherentFractionEquiv (φ ∘ t) p).injective
  rw [coherentFractionEquiv_genFracMap, coherentFractionEquiv_genFrac,
    coherentFractionEquiv_genFrac]
  change (localDeRhamSub K B (φ ∘ t) p).mkQ
    (deRhamMap (rowLocalizationMap φ t Finset.univ) p
      (IsLocalization.Away.invSelf (∏ i, t i) •
        deRhamMap (IsScalarTower.toAlgHom K A (LocFull A t)) p ω)) = _
  rw [deRhamMap_smul, rowLocalizationMap_invSelf,
    ← LinearMap.comp_apply, ← deRhamMap_comp, rowLocalizationMap_base,
    deRhamMap_comp, LinearMap.comp_apply]

/-- The induced map on rings cut out by the ordered equations. -/
def quotientMap (φ : A →ₐ[K] B) (t : Fin r → A) :
    (A ⧸ Ideal.span (Set.range t)) →ₐ[K] (B ⧸ Ideal.span (Set.range (φ ∘ t))) :=
  Ideal.quotientMapₐ _ φ (Ideal.span_le.mpr (by
    rintro _ ⟨i, rfl⟩
    exact Ideal.subset_span ⟨i, rfl⟩))

private theorem quotientMap_comp (φ : A →ₐ[K] B) (t : Fin r → A) :
    (quotientMap φ t).comp (Ideal.Quotient.mkₐ K (Ideal.span (Set.range t))) =
      (Ideal.Quotient.mkₐ K (Ideal.span (Set.range (φ ∘ t)))).comp φ := by
  ext a
  rfl

/-- Normal fractions commute with every algebra homomorphism, including localizations. -/
theorem normalRowMap_natural (φ : A →ₐ[K] B) (t : Fin r → A) (q : ℕ)
    (η : deRhamModule K (A ⧸ Ideal.span (Set.range t)) q) :
    normalRowMap (φ ∘ t) q (deRhamMap (quotientMap φ t) q η) =
      genFracMap φ t (r + q) (normalRowMap t q η) := by
  obtain ⟨ω, rfl⟩ := QcrGysinBTCoherentGysinClose.deRhamMap_quotient_surjective
    (K := K) (Ideal.span (Set.range t)) q η
  have h := LinearMap.congr_fun (deRhamMap_comp (quotientMap φ t)
    (Ideal.Quotient.mkₐ K (Ideal.span (Set.range t))) q) ω
  rw [quotientMap_comp, deRhamMap_comp] at h
  simp only [LinearMap.comp_apply] at h
  rw [← h, normalRowMap_map, normalRowMap_map,
    normalLiftMap_apply, normalLiftMap_apply, genFracMap_genFrac,
    deRhamMap_wedge, normalWedge_map]

private def rowPushforward (φ : A →ₐ[K] B) (t : Fin r → A) :
    QcrGysinBTHodge.KBicomplexHom (coherentRowBicomplex (K := K) t)
      (coherentRowBicomplex (K := K) (φ ∘ t)) where
  map p _ :=
    { toFun := fun x h ↦ genFracMap φ t p (x h)
      map_add' := fun x y ↦ funext fun h ↦ map_add _ (x h) (y h)
      map_smul' := fun a x ↦ funext fun h ↦ map_smul _ a (x h) }
  commH p _ x := funext fun h ↦ (d_row_genFracMap φ t p (x h)).symm
  commV p _ _ := funext fun _ ↦ (genFracMap φ t p).map_zero

/-- The chain map on coherent rows induced by an algebra homomorphism. -/
def coherentRowChainMap (φ : A →ₐ[K] B) (t : Fin r → A) :
    KChainMap (coherentRowComplex K t) (coherentRowComplex K (φ ∘ t)) :=
  (rowPushforward φ t).totMap

end Naturality

section Projection

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
variable {c : ℕ} (t : Fin (c + 1) → A)

private def projectionHom : QcrGysinBTHodge.KBicomplexHom
    (algCechDeRhamBicomplex K A t) (coherentRowBicomplex (K := K) t) where
  map := projectionSlot t
  commH p _ x := by
    funext e
    obtain ⟨rfl⟩ := e
    exact topRowProjection_dH t p x
  commV p q x := by
    funext e
    have hq : q = c := Nat.add_right_cancel e.down
    subst q
    exact topRowProjection_dV t p x

private theorem topRowProjection_surjective (p : ℕ) :
    Function.Surjective (topRowProjection (K := K) t p) := by
  intro x
  obtain ⟨ω, hω⟩ := (localDeRhamSub K A t p).mkQ_surjective (coherentFractionEquiv t p x)
  let z : algCechDeRhamObj K t p (c + 1) := fun α ↦
    deRhamMap (locSubMapK (K := K) t (show Finset.univ ⊆ ordFinset α by
      rw [ordEmb_fin_self_eq_refl α, ordFinset_refl])) p ω
  have hz : algCechDeRhamTopEval t p z = ω := by
    change (deRhamMap (locSubMapK (K := K) t (Finset.subset_univ _)) p ∘ₗ
      deRhamMap (locSubMapK (K := K) t _) p) ω = ω
    rw [← deRhamMap_comp]
    have h : (locSubMapK (K := K) t (Finset.subset_univ _)).comp
        (locSubMapK (K := K) t (show Finset.univ ⊆ ordFinset (ordRefl (c + 1)) by rw [ordFinset_refl])) =
          AlgHom.id K (LocFull A t) := by
      apply AlgHom.ext
      intro a
      change locSubMap t (Finset.subset_univ (ordFinset (ordRefl (c + 1))))
        (locSubMap t (show Finset.univ ⊆ ordFinset (ordRefl (c + 1)) by
          rw [ordFinset_refl]) a) = a
      rw [← AlgHom.comp_apply, locSubMap_comp, locSubMap_id]
      rfl
    rw [h, deRhamMap_id, LinearMap.id_apply]
  refine ⟨z, (coherentFractionEquiv t p).injective ?_⟩
  change coherentFractionEquiv t p ((coherentFractionEquiv t p).symm
    ((localDeRhamSub K A t p).mkQ (algCechDeRhamTopEval t p z))) = _
  rw [LinearEquiv.apply_symm_apply, hz, hω]

private theorem projection_column_exact [CharZero K] {d : ℕ}
    (b : Module.Basis (Fin d) A (KaehlerDifferential K A)) (hreg : IsPermRegular A t)
    (p q : ℕ) (x : algCechDeRhamObj K t p (q + 1))
    (hx : algCechDeRhamDV t p (q + 1) x = 0)
    (hf : projectionSlot t p (q + 1) x = 0) :
    ∃ y, algCechDeRhamDV t p q y = x := by
  by_cases hlt : q + 1 < c + 1
  · exact algCechDeRhamDV_exact_succ hreg b p q hlt x hx
  by_cases heq : q = c
  · subst q
    have hzero : topRowProjection t p x = 0 := congrFun hf ⟨rfl⟩
    have hz := congrArg (coherentFractionEquiv t p) hzero
    change coherentFractionEquiv t p ((coherentFractionEquiv t p).symm
      ((localDeRhamSub K A t p).mkQ (algCechDeRhamTopEval t p x))) =
        coherentFractionEquiv t p 0 at hz
    rw [LinearEquiv.apply_symm_apply, map_zero] at hz
    exact (algCechDeRhamTopEval_mem_localDeRhamSub_iff t p x).mp
      ((Submodule.Quotient.mk_eq_zero _).mp hz)
  · have hz : x = 0 := by
      funext α
      exact (isEmpty_ordEmb_of_lt (by omega : c + 1 < q + 1)).elim α
    exact ⟨0, by rw [map_zero, hz]⟩

private theorem rowColumn_dEq_zero (p : ℕ) {i j : ℤ} (h : i + 1 = j) :
    (QcrGysinBTHodge.KBicomplexHom.colComplex (coherentRowBicomplex (K := K) t) p).dEq h = 0 := by
  subst j
  cases i <;> rfl

private theorem projection_column_isQuasiIso [CharZero K] {d : ℕ}
    (b : Module.Basis (Fin d) A (KaehlerDifferential K A)) (hreg : IsPermRegular A t)
    (p : ℕ) : ((projectionHom (K := K) t).colMap p).IsQuasiIso := by
  let f := (projectionHom (K := K) t).colMap p
  intro n
  cases n with
  | negSucc m =>
    have hneg (D : KBicomplex K) : Subsingleton
        ((QcrGysinBTHodge.KBicomplexHom.colComplex D p).H (Int.negSucc m)) := by
      apply (KComplex.H_subsingleton_iff _ _).mpr
      intro x _
      have hx : x = 0 := Subsingleton.elim (α := PUnit) _ _
      rw [hx]
      exact Submodule.zero_mem _
    have := hneg (algCechDeRhamBicomplex K A t)
    have := hneg (coherentRowBicomplex (K := K) t)
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun z ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  | ofNat q =>
    have hker : ∀ z, f.mapH (Int.ofNat q) z = 0 → z = 0 := by
      intro z hz
      induction z using Submodule.Quotient.induction_on with
      | H x =>
        have hz' : f.f (Int.ofNat q) x.val ∈
            (QcrGysinBTHodge.KBicomplexHom.colComplex
              (coherentRowBicomplex (K := K) t) p).boundaries (Int.ofNat q) :=
          (KComplex.mkH_eq_zero_iff _ _ _
            (by rw [f.comm_apply, LinearMap.mem_ker.mp x.property, map_zero])).mp hz
        obtain ⟨y, hy⟩ := hz'
        rw [rowColumn_dEq_zero, LinearMap.zero_apply] at hy
        have hf : projectionSlot t p q x.val = 0 := hy.symm
        change (QcrGysinBTHodge.KBicomplexHom.colComplex
          (algCechDeRhamBicomplex K A t) p).mkH _ x.val x.property = 0
        apply (Submodule.Quotient.mk_eq_zero _).mpr
        change x.val ∈ (QcrGysinBTHodge.KBicomplexHom.colComplex
          (algCechDeRhamBicomplex K A t) p).boundaries (Int.ofNat q)
        cases q with
        | zero =>
          have hx := algCechDeRhamDV_exact_zero hreg b (Nat.succ_pos c) p x.val x.property
          rw [hx]
          exact Submodule.zero_mem _
        | succ q =>
          obtain ⟨u, hu⟩ := projection_column_exact t b hreg p q x.val x.property hf
          exact (KComplex.mem_boundaries_succ_iff _ (Int.ofNat q) _).mpr ⟨u, hu⟩
    refine ⟨fun x y h ↦ sub_eq_zero.mp (hker (x - y) (by rw [map_sub, h, sub_self])), ?_⟩
    intro z
    induction z using Submodule.Quotient.induction_on with
    | H y =>
      by_cases hq : q = c + 1
      · subst q
        obtain ⟨x, hx⟩ := topRowProjection_surjective t p (y.val ⟨rfl⟩)
        have hclosed : algCechDeRhamDV t p (c + 1) x = 0 := by
          funext α
          exact (isEmpty_ordEmb_of_lt (by omega : c + 1 < c + 1 + 1)).elim α
        refine ⟨(QcrGysinBTHodge.KBicomplexHom.colComplex
          (algCechDeRhamBicomplex K A t) p).mkH _ x hclosed, ?_⟩
        apply congrArg Submodule.Quotient.mk
        apply Subtype.ext
        funext e
        exact hx
      · have hy : y.val = 0 := by
          funext e
          exact (hq e.down).elim
        refine ⟨0, ?_⟩
        rw [map_zero]
        exact (congrArg Submodule.Quotient.mk (Subtype.ext hy)).symm

/-- Vertical exactness identifies augmented Čech totalization with its coherent row. -/
theorem coherentRowProjection_isQuasiIso [CharZero K] {d : ℕ}
    (b : Module.Basis (Fin d) A (Ω[A⁄K])) (t : Fin (c + 1) → A)
    (hreg : IsPermRegular A t) :
    (coherentRowProjection (K := K) t).IsQuasiIso :=
  QcrGysinBTHodge.KBicomplexHom.totMap_isQuasiIso_of_col
    (projectionHom (K := K) t) (projection_column_isQuasiIso t b hreg)

end Projection

section NormalChainMap

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {r : ℕ}

/-- The sign that removes the codimension sign from the normal differential. -/
def signedNormalRowMap (t : Fin r → A) (q : ℕ) :
    deRhamModule K (A ⧸ Ideal.span (Set.range t)) q →ₗ[K]
      GenFrac (deRhamModule K A (r + q)) t :=
  (-1 : ℤ) ^ (r * q) • normalRowMap t q

/-- Signed normal numerators commute with differentiation on the nose. -/
theorem d_row_signedNormalRowMap (t : Fin r → A) (q : ℕ)
    (η : deRhamModule K (A ⧸ Ideal.span (Set.range t)) q) :
    d_row t (r + q) (signedNormalRowMap t q η) =
      signedNormalRowMap t (q + 1) (deRhamDiff K (A ⧸ Ideal.span (Set.range t)) q η) := by
  change d_row t (r + q) ((-1 : ℤ) ^ (r * q) • normalRowMap t q η) =
    (-1 : ℤ) ^ (r * (q + 1)) • normalRowMap t (q + 1) _
  rw [map_zsmul, d_row_normalRowMap, ← mul_zsmul, ← pow_add, Nat.mul_add, Nat.mul_one]

/-- De Rham forms placed in augmented Čech degree `r`. -/
def quotientDeRhamRow (t : Fin r → A) : KBicomplex K where
  obj p q := PLift (q = r) → deRhamModule K (A ⧸ Ideal.span (Set.range t)) p
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  dH p _ :=
    { toFun := fun x h ↦ deRhamDiff K _ p (x h)
      map_add' := fun x y ↦ funext fun h ↦ map_add _ (x h) (y h)
      map_smul' := fun a x ↦ funext fun h ↦ map_smul _ a (x h) }
  dV _ _ := 0
  dH_dH p _ := LinearMap.ext fun x ↦ funext fun h ↦
    LinearMap.congr_fun (deRhamDiff_comp_eq_zero K _ p) (x h)
  dV_dV _ _ := LinearMap.ext fun _ ↦ rfl
  comm p _ := LinearMap.ext fun _ ↦ funext fun _ ↦ (map_zero (deRhamDiff K _ p)).symm

private def normalRowBicomplexMap (t : Fin r → A) :
    QcrGysinBTHodge.KBicomplexHom (quotientDeRhamRow (K := K) t)
      (QcrGysinBTHodge.shiftRow (coherentRowBicomplex (K := K) t) r) where
  map p _ :=
    { toFun := fun x h ↦ signedNormalRowMap t p (x h)
      map_add' := fun x y ↦ funext fun h ↦ map_add _ (x h) (y h)
      map_smul' := fun a x ↦ funext fun h ↦ map_smul _ a (x h) }
  commH p _ x := funext fun h ↦ (d_row_signedNormalRowMap t p (x h)).symm
  commV p _ _ := by
    funext h
    change signedNormalRowMap t p 0 = (-1 : ℤ) ^ r • (0 : GenFrac _ t)
    rw [map_zero]
    exact (zsmul_zero _).symm

private theorem dEq_dEq_zero (C : KComplex K) {a b c : ℤ}
    (h : a + 1 = b) (h' : b + 1 = c) (x : C.obj a) :
    C.dEq h' (C.dEq h x) = 0 := by
  subst b
  subst c
  exact C.d_d a x

private def rightShift (C : KComplex K) (r : ℕ) : KComplex K where
  obj n := C.obj (n - r)
  addCommGroup n := C.addCommGroup (n - r)
  module n := C.module (n - r)
  d n := C.dEq (by omega : (n - r) + 1 = (n + 1) - r)
  d_comp_d n := LinearMap.ext fun x ↦ dEq_dEq_zero C _ _ x

private theorem cancelShift_diff (C : KComplex K) (r : ℕ) {a b c : ℤ}
    (h : a + 1 = b) (e : a + r = c) (x : C.obj (a + r)) :
    C.d c (C.objEq e x) = C.objEq (by omega : b + r = c + 1)
      ((QcrGysinBTHodge.shiftComplex C r).dEq h x) := by
  subst b
  subst c
  change C.d (a + r) x = C.objEq _ (C.objEq _ (C.d (a + r) x))
  rw [KComplex.objEq_objEq_apply]
  rfl

private def unshiftMap {S T : KComplex K} (r : ℕ)
    (f : KChainMap S (QcrGysinBTHodge.shiftComplex T r)) :
    KChainMap (rightShift S r) T where
  f n := (T.objEq (by omega : (n - r) + r = n)).toLinearMap.comp (f.f (n - r))
  comm n := by
    apply LinearMap.ext
    intro x
    change S.obj (n - r) at x
    change T.d n (T.objEq _ (f.f (n - r) x)) =
      T.objEq _ (f.f ((n + 1) - r) (S.dEq (by omega) x))
    rw [← f.comm_dEq (by omega : (n - r) + 1 = (n + 1) - r)]
    exact cancelShift_diff T r _ _ _

/-- The quotient de Rham complex shifted to total degree `q + 2r`.
The first shift places the row in Čech degree `r`; `rightShift` adds the normal degree `r`. -/
def normalRowSourceComplex (t : Fin r → A) : KComplex K :=
  rightShift (quotientDeRhamRow (K := K) t).tot r

private def normalRowPreMap (t : Fin r → A) :
    KChainMap (quotientDeRhamRow (K := K) t).tot
      (QcrGysinBTHodge.shiftComplex (coherentRowComplex K t) r) :=
  (QcrGysinBTHodge.shiftRowIncl (coherentRowBicomplex (K := K) t) r).comp
    (normalRowBicomplexMap t).totMap

/-- The signed normal map as a chain map into the actual coherent row. -/
def normalRowChainMap (t : Fin r → A) :
    KChainMap (normalRowSourceComplex (K := K) t) (coherentRowComplex K t) :=
  unshiftMap r (normalRowPreMap t)

private def rightShiftMap {S T : KComplex K} (f : KChainMap S T) (r : ℕ) :
    KChainMap (rightShift S r) (rightShift T r) where
  f n := f.f (n - r)
  comm n := LinearMap.ext fun x ↦ f.comm_dEq (by omega) x

variable {B : Type} [CommRing B] [Algebra K B]

def quotientDeRhamRowMap (φ : A →ₐ[K] B) (t : Fin r → A) :
    QcrGysinBTHodge.KBicomplexHom (quotientDeRhamRow (K := K) t)
      (quotientDeRhamRow (K := K) (φ ∘ t)) where
  map p _ :=
    { toFun := fun x h ↦ deRhamMap (quotientMap φ t) p (x h)
      map_add' := fun x y ↦ funext fun h ↦ map_add _ (x h) (y h)
      map_smul' := fun a x ↦ funext fun h ↦ map_smul _ a (x h) }
  commH p _ x := funext fun h ↦ deRhamMap_diff (quotientMap φ t) p (x h)
  commV p _ _ := funext fun _ ↦ (deRhamMap (quotientMap φ t) p).map_zero

/-- Pushforward on the shifted quotient de Rham source. -/
def normalRowSourceMap (φ : A →ₐ[K] B) (t : Fin r → A) :
    KChainMap (normalRowSourceComplex (K := K) t)
      (normalRowSourceComplex (K := K) (φ ∘ t)) :=
  rightShiftMap (quotientDeRhamRowMap φ t).totMap r

private theorem normalRowPreMap_natural (φ : A →ₐ[K] B) (t : Fin r → A)
    (n : ℤ) (x : (quotientDeRhamRow (K := K) t).tot.obj n) :
    (coherentRowChainMap φ t).f (n + r) ((normalRowPreMap t).f n x) =
      (normalRowPreMap (φ ∘ t)).f n ((quotientDeRhamRowMap φ t).totMap.f n x) := by
  cases n with
  | negSucc m =>
    change (coherentRowChainMap φ t).f _ 0 = 0
    exact map_zero _
  | ofNat m =>
    change (rowPushforward φ t).totMap.f (Int.ofNat (m + r))
      (QcrGysinBTHodge.shiftRowInclFun (coherentRowBicomplex t) r m
        ((normalRowBicomplexMap t).totMap.f (Int.ofNat m) x)) =
      QcrGysinBTHodge.shiftRowInclFun (coherentRowBicomplex (φ ∘ t)) r m
        ((normalRowBicomplexMap (φ ∘ t)).totMap.f (Int.ofNat m)
          ((quotientDeRhamRowMap φ t).totMap.f (Int.ofNat m) x))
    funext p q h e
    by_cases hp : r ≤ p
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
      change genFracMap φ t (r + k)
        (QcrGysinBTHodge.shiftRowInclFun (coherentRowBicomplex t) r m _
          (r + k) q h e) =
        QcrGysinBTHodge.shiftRowInclFun (coherentRowBicomplex (φ ∘ t)) r m _
          (r + k) q h e
      erw [QcrGysinBTHodge.shiftRowInclFun_add, QcrGysinBTHodge.shiftRowInclFun_add]
      change genFracMap φ t (r + k) ((-1 : ℤ) ^ (r * k) • normalRowMap t k (x k q _ e)) =
        (-1 : ℤ) ^ (r * k) • normalRowMap (φ ∘ t) k
          (deRhamMap (quotientMap φ t) k (x k q _ e))
      rw [map_zsmul, normalRowMap_natural]
    · change genFracMap φ t p
        (QcrGysinBTHodge.shiftRowInclFun (coherentRowBicomplex t) r m _ p q h e) =
        QcrGysinBTHodge.shiftRowInclFun (coherentRowBicomplex (φ ∘ t)) r m _ p q h e
      erw [QcrGysinBTHodge.shiftRowInclFun_of_lt _ _ _ _ _ _ _ hp,
        QcrGysinBTHodge.shiftRowInclFun_of_lt _ _ _ _ _ _ _ hp]
      exact map_zero _

/-- The shifted normal chain maps form a strictly commuting naturality square. -/
theorem normalRowChainMap_natural (φ : A →ₐ[K] B) (t : Fin r → A) :
    (coherentRowChainMap φ t).comp (normalRowChainMap t) =
      (normalRowChainMap (φ ∘ t)).comp (normalRowSourceMap φ t) := by
  apply KChainMap.ext
  intro n
  apply LinearMap.ext
  intro x
  change (quotientDeRhamRow (K := K) t).tot.obj (n - r) at x
  change (coherentRowChainMap φ t).f n
    ((coherentRowComplex K t).objEq (by omega : (n - r) + r = n)
      ((normalRowPreMap t).f (n - r) x)) =
    (coherentRowComplex K (φ ∘ t)).objEq (by omega : (n - r) + r = n)
      ((normalRowPreMap (φ ∘ t)).f (n - r)
        ((quotientDeRhamRowMap φ t).totMap.f (n - r) x))
  erw [KComplex.chainMap_objEq]
  exact congrArg ((coherentRowComplex K (φ ∘ t)).objEq (by omega : (n - r) + r = n))
    (normalRowPreMap_natural φ t (n - r) x)

end NormalChainMap

end QcrGysinBTCoherentRowSeal

/-! ## Part 4: Matrix changes and affine supported-cohomology comparison -/

namespace QcrGysinBTCoherentRowGlobal

open QcrGysinBTCoherentRow QcrGysinBTCoherentRowClose QcrGysinBTCoherentRowSeal

section MatrixNumerator

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] {r : ℕ}

/-- The Leibniz error in a matrix change lies in the equation ideal. -/
theorem normalWedge_mulVec_sub_det (M : Matrix (Fin r) (Fin r) A) (t : Fin r → A) :
    normalWedge (K := K) (M.mulVec t) - M.det • normalWedge t ∈
      (Ideal.span (Set.range t)) • (⊤ : Submodule A (deRhamModule K A r)) := by
  classical
  let v := fun i ↦ KaehlerDifferential.D K A (M.mulVec t i)
  let w := fun i ↦ ∑ j, M i j • KaehlerDifferential.D K A (t j)
  have hw : exteriorPower.ιMulti A r w = M.det • normalWedge (K := K) t := by
    simpa only [Module.Basis.constr_apply_fintype, Pi.basisFun_equivFun, LinearEquiv.refl_apply, w, normalWedge]
      using QcrGysinBTCoherentGysin.wedge_linearCombination
        (fun j ↦ KaehlerDifferential.D K A (t j)) M
  rw [← hw]
  change exteriorPower.ιMulti A r v - exteriorPower.ιMulti A r w ∈ _
  have h := (exteriorPower.ιMulti A r).toMultilinearMap.map_sub_map_piecewise v w Finset.univ
  simp only [Finset.piecewise_univ] at h
  change (exteriorPower.ιMulti A r).toMultilinearMap v -
    (exteriorPower.ιMulti A r).toMultilinearMap w ∈ _
  rw [h]
  apply Submodule.sum_mem
  intro i _
  let u := fun j ↦ if j ∈ Finset.univ → j < i then v j
    else if i = j then v j - w j else w j
  have hu : u i = v i - w i := by simp [u]
  change exteriorPower.ιMulti A r u ∈ _
  rw [← Function.update_eq_self i u, hu]
  have hd : v i - w i = ∑ j, t j • KaehlerDifferential.D K A (M i j) := by
    simp [v, w, Matrix.mulVec, dotProduct, map_sum, Derivation.leibniz,
      Finset.sum_add_distrib]
  rw [hd, AlternatingMap.map_update_sum]
  apply Submodule.sum_mem
  intro j _
  rw [AlternatingMap.map_update_smul]
  exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_range_self j)) Submodule.mem_top

/-- An invertible change of equations contributes precisely its determinant
on first-denominator normal fractions, in every form degree. -/
theorem normalLiftMap_of_matrix (M : Matrix (Fin r) (Fin r) A) (hM : IsUnit M.det)
    (t : Fin r → A) (q : ℕ) (ω : deRhamModule K A q) :
    normalLiftMap (M.mulVec t) q ω =
      genFrac (M.det • deRhamWedge K A r q (normalWedge t) ω) (M.mulVec t) := by
  let L : deRhamModule K A r →ₗ[A] deRhamModule K A (r + q) :=
    (deRhamWedge K A r q).flip ω
  let F := (genFracLinear (M.mulVec t)).comp L
  have hz : ∀ x ∈ Ideal.span (Set.range t) • (⊤ : Submodule A (deRhamModule K A r)),
      F x = 0 := by
    intro x hx
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro a ha η _
      change genFrac (L (a • η)) (M.mulVec t) = 0
      rw [map_smul]
      exact genFrac_smul_mem_ideal (M.mulVec t) a (by rw [span_mulVec_eq M hM t]; exact ha) _
    · intro x y hx hy
      rw [map_add, hx, hy, add_zero]
  have h := hz _ (normalWedge_mulVec_sub_det (K := K) M t)
  rw [map_sub, map_smul] at h
  change (genFracLinear (M.mulVec t)) (L (normalWedge (M.mulVec t))) =
    (genFracLinear (M.mulVec t)) (M.det • L (normalWedge t))
  rw [map_smul]
  exact sub_eq_zero.mp h

/-- Matrix formula after descent to the quotient's differential forms. -/
theorem normalRowMap_of_matrix (M : Matrix (Fin r) (Fin r) A) (hM : IsUnit M.det)
    (t : Fin r → A) (q : ℕ) (ω : deRhamModule K A q) :
    normalRowMap (M.mulVec t) q
      (deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range (M.mulVec t)))) q ω) =
      genFrac (M.det • deRhamWedge K A r q (normalWedge t) ω) (M.mulVec t) := by
  rw [normalRowMap_map, normalLiftMap_of_matrix M hM]

end MatrixNumerator

section Source

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {r : ℕ}

/-- Include a quotient differential form in its single shifted-row slot. -/
def rowFormSlot (t : Fin r → A) (q : ℕ) :
    deRhamModule K (A ⧸ Ideal.span (Set.range t)) q →ₗ[K]
      (quotientDeRhamRow (K := K) t).tot.obj (Int.ofNat (r + q)) where
  toFun η p k h e :=
    have hp : p = q := by have := h.down; have := e.down; omega
    hp.symm ▸ η
  map_add' x y := by
    funext p k h e
    have hp : p = q := by have := h.down; have := e.down; omega
    subst p
    rfl
  map_smul' a x := by
    funext p k h e
    have hp : p = q := by have := h.down; have := e.down; omega
    subst p
    rfl

private theorem rowFormSlot_diff (t : Fin r → A) (q : ℕ)
    (η : deRhamModule K (A ⧸ Ideal.span (Set.range t)) q) :
    (quotientDeRhamRow t).tot.d (Int.ofNat (r + q)) (rowFormSlot t q η) =
      rowFormSlot t (q + 1) (deRhamDiff K _ q η) := by
  change (quotientDeRhamRow t).totD (r + q) (rowFormSlot t q η) =
    rowFormSlot t (q + 1) (deRhamDiff K _ q η)
  funext p k h e
  have hk : k = r := e.down
  subst k
  have hp : p = q + 1 := by have := h.down; omega
  subst p
  cases r with
  | zero =>
    erw [KBicomplex.totD_succ_zero]
    rfl
  | succ r =>
    erw [KBicomplex.totD_succ_succ]
    change deRhamDiff K _ q η + (-1 : ℤ) ^ (q + 1) • 0 = _
    rw [smul_zero, add_zero]
    rfl

private def normalSourceSlot (t : Fin r → A) (q : ℕ) :
    deRhamModule K (A ⧸ Ideal.span (Set.range t)) q →ₗ[K]
      (normalRowSourceComplex (K := K) t).obj (Int.ofNat (2 * r + q)) :=
  ((quotientDeRhamRow t).tot.objEq
    (by
      change ((r + q : ℕ) : ℤ) = ((2 * r + q : ℕ) : ℤ) - (r : ℤ)
      push_cast
      omega)).toLinearMap.comp
      (rowFormSlot t q)

private theorem normalSourceSlot_diff (t : Fin r → A) (q : ℕ)
    (η : deRhamModule K (A ⧸ Ideal.span (Set.range t)) q) :
    (normalRowSourceComplex t).d (Int.ofNat (2 * r + q)) (normalSourceSlot t q η) =
      normalSourceSlot t (q + 1) (deRhamDiff K _ q η) := by
  change (quotientDeRhamRow t).tot.dEq _
    ((quotientDeRhamRow t).tot.objEq _ (rowFormSlot t q η)) =
    (quotientDeRhamRow t).tot.objEq _ (rowFormSlot t (q + 1) (deRhamDiff K _ q η))
  rw [KComplex.dEq_objEq_apply, rowFormSlot_diff]

private def normalSourceCycles (t : Fin r → A) (q : ℕ) :
    (deRhamComplex K (A ⧸ Ideal.span (Set.range t))).cycles (Int.ofNat q) →ₗ[K]
      (normalRowSourceComplex (K := K) t).cycles (Int.ofNat (2 * r + q)) :=
  ((normalSourceSlot t q).comp
    ((deRhamComplex K (A ⧸ Ideal.span (Set.range t))).cycles (Int.ofNat q)).subtype).codRestrict _
    (fun η ↦ by
      change (normalRowSourceComplex (K := K) t).d _ (normalSourceSlot t q η.val) = 0
      erw [normalSourceSlot_diff, LinearMap.mem_ker.mp η.property, map_zero])

private theorem normalSourceCycles_boundaries (t : Fin r → A) (q : ℕ) :
    (deRhamComplex K (A ⧸ Ideal.span (Set.range t))).boundariesInCycles (Int.ofNat q) ≤
      LinearMap.ker (((normalRowSourceComplex (K := K) t).boundariesInCycles
        (Int.ofNat (2 * r + q))).mkQ.comp (normalSourceCycles t q)) := by
  let C := deRhamComplex K (A ⧸ Ideal.span (Set.range t))
  let S := normalRowSourceComplex (K := K) t
  intro η hη
  change S.mkH _ (normalSourceSlot t q η.val) _ = 0
  apply (KComplex.mkH_eq_zero_iff _ _ _ _).mpr
  change η.val ∈ C.boundaries (Int.ofNat q) at hη
  cases q with
  | zero =>
    obtain ⟨ζ, hζ⟩ := hη
    have hzero : η.val = 0 := hζ.symm
    erw [hzero, map_zero]
    exact Submodule.zero_mem _
  | succ q =>
    obtain ⟨ζ, hζ⟩ := (KComplex.mem_boundaries_succ_iff C (Int.ofNat q) η.val).mp hη
    apply (KComplex.mem_boundaries_succ_iff S (Int.ofNat (2 * r + q)) _).mpr
    refine ⟨normalSourceSlot t q ζ, ?_⟩
    erw [normalSourceSlot_diff, hζ]

/-- Place quotient de Rham cohomology in the shifted source of the normal map. -/
def normalSourceH (t : Fin r → A) (q : ℕ) :
    (deRhamComplex K (A ⧸ Ideal.span (Set.range t))).H (Int.ofNat q) →ₗ[K]
      (normalRowSourceComplex (K := K) t).H (Int.ofNat (2 * r + q)) :=
  ((deRhamComplex K (A ⧸ Ideal.span (Set.range t))).boundariesInCycles (Int.ofNat q)).liftQ
    (((normalRowSourceComplex (K := K) t).boundariesInCycles _).mkQ.comp
      (normalSourceCycles t q))
    (normalSourceCycles_boundaries t q)

end Source

/-! ### Affine comparison of geometric and algebraic Čech complexes

Reproduces the private affine-comparison bridge from `PurityLocal.lean` in
streamlined form so downstream files retain exact definitional evaluation
formulas without bloated tactic-generated proof terms. -/

section AffineComparisonHelpers

variable {K : Type} [CommRing K]

private lemma deRhamMap_algEquiv_apply_symm {A B : Type v} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) (p : ℕ) (ω : deRhamModule K B p) :
    deRhamMap e.toAlgHom p (deRhamMap e.symm.toAlgHom p ω) = ω := by
  rw [← deRhamMap_comp_apply, AlgEquiv.comp_symm, deRhamMap_id, LinearMap.id_apply]

private lemma deRhamMap_algEquiv_symm_apply {A B : Type v} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) (p : ℕ) (ω : deRhamModule K A p) :
    deRhamMap e.symm.toAlgHom p (deRhamMap e.toAlgHom p ω) = ω := by
  rw [← deRhamMap_comp_apply, AlgEquiv.symm_comp, deRhamMap_id, LinearMap.id_apply]

private lemma isLocalization_of_algebraMap_eq_local {R S : Type*} [CommRing R] [CommRing S]
    (M : Submonoid R) (a₁ a₂ : Algebra R S)
    (h : ∀ r, @algebraMap R S _ _ a₁ r = @algebraMap R S _ _ a₂ r)
    (hL : @IsLocalization R _ M S _ a₁) : @IsLocalization R _ M S _ a₂ := by
  let _ := a₂
  refine ⟨fun y => by simpa [← h y.1] using @IsLocalization.map_units R _ M S _ a₁ hL y,
          fun z => by
            obtain ⟨⟨x, s⟩, hxs⟩ := @IsLocalization.surj R _ M S _ a₁ hL z
            exact ⟨⟨x, s⟩, by simpa [← h s.1, ← h x] using hxs⟩,
          fun {x y} hxy => by
            have hxy' : @algebraMap R S _ _ a₁ x = @algebraMap R S _ _ a₁ y := by
              simpa [h] using hxy
            exact @IsLocalization.exists_of_eq R _ M S _ a₁ hL x y hxy'⟩

private def openImmersionSecEquivLocal {X : Scheme} (sX : X ⟶ Spec (CommRingCat.of K))
    (U W : X.Opens) (hWU : W ≤ U) :
    Sec sX W ≃ₐ[K] Sec (U.ι ≫ sX) (U.ι ⁻¹ᵁ W) :=
  let hImg : U.ι ''ᵁ (U.ι ⁻¹ᵁ W) = W := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
        inf_eq_right.mpr hWU]
  have hcomp : ∀ a : Sec sX W,
      (U.ι.appLE W (U.ι ⁻¹ᵁ W) (le_refl _)).hom a = (X.presheaf.map (eqToHom hImg).op).hom a := by
    intro a; rw [Scheme.Opens.ι_appLE]; rfl
  have hinvL : X.presheaf.map (eqToHom hImg).op ≫ X.presheaf.map (eqToHom hImg.symm).op = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
        CategoryTheory.Functor.map_id]
  have hinvR : X.presheaf.map (eqToHom hImg.symm).op ≫ X.presheaf.map (eqToHom hImg).op = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
        CategoryTheory.Functor.map_id]
  AlgEquiv.ofAlgHom
    (secPullback (f := U.ι) rfl (le_refl (U.ι ⁻¹ᵁ W)))
    { toRingHom := (X.presheaf.map (eqToHom hImg.symm).op).hom
      commutes' := fun k => by
        have hc := (secPullback (f := U.ι) (sY := sX) rfl (le_refl (U.ι ⁻¹ᵁ W))).commutes k
        have h1 := congrArg (X.presheaf.map (eqToHom hImg.symm).op).hom hc
        have h2 : (X.presheaf.map (eqToHom hImg.symm).op).hom
            ((U.ι.appLE W (U.ι ⁻¹ᵁ W) (le_refl _)).hom (algebraMap K (Sec sX W) k)) =
            algebraMap K (Sec sX W) k := by
          rw [hcomp]
          change (X.presheaf.map (eqToHom hImg).op ≫
            X.presheaf.map (eqToHom hImg.symm).op).hom _ = _
          rw [hinvL]; rfl
        exact h1.symm.trans h2 }
    (by
      ext a
      let a' : Sec sX W := (X.presheaf.map (eqToHom hImg.symm).op).hom a
      change (U.ι.appLE W (U.ι ⁻¹ᵁ W) (le_refl _)).hom a' = a
      rw [hcomp a']
      change (X.presheaf.map (eqToHom hImg.symm).op ≫
        X.presheaf.map (eqToHom hImg).op).hom a = a
      rw [hinvR]; rfl)
    (by
      ext a
      change (X.presheaf.map (eqToHom hImg.symm).op).hom
          ((U.ι.appLE W (U.ι ⁻¹ᵁ W) (le_refl _)).hom a) = a
      rw [hcomp]
      change (X.presheaf.map (eqToHom hImg).op ≫
        X.presheaf.map (eqToHom hImg.symm).op).hom a = a
      rw [hinvL]; rfl)

private def basicOpenSubFam {X : Scheme} (sX : X ⟶ Spec (CommRingCat.of K))
    {c : ℕ} (t : Fin c → Sec sX ⊤) : Fin c → (basicOpenSup sX t).toScheme.Opens :=
  fun i => (basicOpenSup sX t).ι ⁻¹ᵁ X.basicOpen (secToΓ sX ⊤ (t i))

private lemma mem_finset_inf_opens {X : Scheme} {α : Type*} (F : Finset α)
    (f : α → X.Opens) (x : X) :
    x ∈ F.inf f ↔ ∀ i ∈ F, x ∈ f i := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.inf_insert]
    have hinf : x ∈ f a ⊓ s.inf f ↔ x ∈ f a ∧ x ∈ s.inf f := Iff.rfl
    rw [hinf, ih]
    simp [Finset.mem_insert]

private lemma basicOpen_prodSub {X : Scheme} (sX : X ⟶ Spec (CommRingCat.of K))
    {V : X.Opens} {c : ℕ} (t : Fin c → Sec sX V) (S : Finset (Fin c)) (hS : S.Nonempty) :
    X.basicOpen (secToΓ sX V (prodSub t S)) = S.inf (fun i => X.basicOpen (secToΓ sX V (t i))) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | insert a s has ih =>
    by_cases hs : s.Nonempty
    · have hprod : prodSub t (insert a s) = t a * prodSub t s := by
        rw [prodSub_eq, prodSub_eq, Finset.prod_insert has]
      rw [hprod, map_mul, Scheme.basicOpen_mul, Finset.inf_insert, ih hs]
    · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
      have hprod : prodSub t (insert a ∅) = t a := by
        rw [prodSub_eq, Finset.prod_insert has, Finset.prod_empty, mul_one]
      rw [hprod, Finset.inf_insert, Finset.inf_empty, inf_top_eq]

private lemma basicOpen_prodSub_ordFinset {X : Scheme} (sX : X ⟶ Spec (CommRingCat.of K))
    {c q : ℕ} (t : Fin c → Sec sX ⊤) (α : Fin (q + 1) ↪o Fin c) :
    X.basicOpen (secToΓ sX ⊤ (prodSub t (ordFinset α))) =
      opensInter (fun i : Fin c => X.basicOpen (secToΓ sX ⊤ (t i))) α := by
  have hne : (ordFinset α).Nonempty := ⟨α 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  rw [basicOpen_prodSub sX t (ordFinset α) hne]
  apply Opens.ext; ext x
  change x ∈ (ordFinset α).inf (fun i => X.basicOpen (secToΓ sX ⊤ (t i))) ↔
    x ∈ opensInter (fun i : Fin c => X.basicOpen (secToΓ sX ⊤ (t i))) α
  rw [mem_finset_inf_opens, mem_opensInter]
  constructor
  · intro h k; exact h (α k) (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  · intro h i hi
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
    exact h k

private lemma basicOpenSubFam_inter_eq {X : Scheme} (sX : X ⟶ Spec (CommRingCat.of K))
    {c q : ℕ} (t : Fin c → Sec sX ⊤) (α : Fin (q + 1) ↪o Fin c) :
    opensInter (basicOpenSubFam sX t) α =
      (basicOpenSup sX t).ι ⁻¹ᵁ X.basicOpen (secToΓ sX ⊤ (prodSub t (ordFinset α))) := by
  apply Opens.ext; ext x
  change x ∈ opensInter (basicOpenSubFam sX t) α ↔
    (basicOpenSup sX t).ι x ∈ X.basicOpen (secToΓ sX ⊤ (prodSub t (ordFinset α)))
  rw [mem_opensInter, basicOpen_prodSub_ordFinset sX t α, mem_opensInter]
  rfl

private def locEmptyEquivK {A : Type} [CommRing A] [Algebra K A] {c : ℕ} (t : Fin c → A)
    (α : Fin 0 ↪o Fin c) : A ≃ₐ[K] LocSub A t (ordFinset α) := by
  have h1 : prodSub t (ordFinset α) = 1 := by
    have hempty : ordFinset α = ∅ := by
      rw [ordEmpty_unique α]; exact ordFinset_ordEmpty c
    rw [hempty, prodSub_eq, Finset.prod_empty]
  refine AlgEquiv.ofBijective (IsScalarTower.toAlgHom K A (LocSub A t (ordFinset α))) ⟨?_, ?_⟩
  · intro a b hab
    obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq (prodSub t (ordFinset α)) hab
    simpa [h1] using hm
  · intro z
    obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj (prodSub t (ordFinset α)) z
    have h2 : algebraMap A (LocSub A t (ordFinset α)) (prodSub t (ordFinset α)) = 1 :=
      (congrArg (algebraMap A (LocSub A t (ordFinset α))) h1).trans (map_one _)
    rw [h2, one_pow, mul_one] at ha
    exact ⟨a, ha.symm⟩

private lemma locEmptyEquivK_apply {A : Type} [CommRing A] [Algebra K A] {c : ℕ} (t : Fin c → A)
    (α : Fin 0 ↪o Fin c) (a : A) :
    locEmptyEquivK (K := K) t α a = algebraMap A (LocSub A t (ordFinset α)) a := rfl

end AffineComparisonHelpers

section AffinePurityPrep

variable {K : Type} [Field K]
variable {X : Scheme} (sX : X ⟶ Spec (CommRingCat.of K))
variable (hTop : IsAffineOpen (⊤ : X.Opens))
variable {c : ℕ} (t : Fin c → Sec sX ⊤)

private def locSubToBasicOpen (S : Finset (Fin c)) :
    LocSub (Sec sX ⊤) t S ≃ₐ[K] Sec sX (X.basicOpen (secToΓ sX ⊤ (prodSub t S))) :=
  let W : X.Opens := X.basicOpen (secToΓ sX ⊤ (prodSub t S))
  let algW : Algebra (Sec sX ⊤) (Sec sX W) := (secRes sX (X.basicOpen_le _)).toRingHom.toAlgebra
  let _ := algW
  have _ : IsLocalization.Away (prodSub t S) (Sec sX W) :=
    isLocalization_of_algebraMap_eq_local (Submonoid.powers (prodSub t S))
      (X.presheaf.map (homOfLE (X.basicOpen_le (secToΓ sX ⊤ (prodSub t S)))).op).hom.toAlgebra
      algW (fun _ => rfl) (hTop.isLocalization_basicOpen (secToΓ sX ⊤ (prodSub t S)))
  let eLocA : LocSub (Sec sX ⊤) t S ≃ₐ[Sec sX ⊤] Sec sX W :=
    IsLocalization.algEquiv (Submonoid.powers (prodSub t S))
      (LocSub (Sec sX ⊤) t S) (Sec sX W)
  { toRingEquiv := eLocA.toRingEquiv
    commutes' := fun k => by
      have h1 : algebraMap K (LocSub (Sec sX ⊤) t S) k =
          algebraMap (Sec sX ⊤) (LocSub (Sec sX ⊤) t S) (algebraMap K (Sec sX ⊤) k) :=
        IsScalarTower.algebraMap_apply K (Sec sX ⊤) _ k
      rw [h1]
      change eLocA (algebraMap (Sec sX ⊤) _ (algebraMap K (Sec sX ⊤) k)) = _
      rw [eLocA.commutes]
      exact (secRes sX (X.basicOpen_le _)).commutes k }

private lemma locSubToBasicOpen_algebraMap (S : Finset (Fin c)) (a : Sec sX ⊤) :
    locSubToBasicOpen sX hTop t S (algebraMap (Sec sX ⊤) (LocSub (Sec sX ⊤) t S) a) =
      secRes sX (X.basicOpen_le (secToΓ sX ⊤ (prodSub t S))) a := by
  dsimp only [locSubToBasicOpen]
  let W : X.Opens := X.basicOpen (secToΓ sX ⊤ (prodSub t S))
  let algW : Algebra (Sec sX ⊤) (Sec sX W) := (secRes sX (X.basicOpen_le _)).toRingHom.toAlgebra
  let _ := algW
  have _ : IsLocalization.Away (prodSub t S) (Sec sX W) :=
    isLocalization_of_algebraMap_eq_local (Submonoid.powers (prodSub t S))
      (X.presheaf.map (homOfLE (X.basicOpen_le (secToΓ sX ⊤ (prodSub t S)))).op).hom.toAlgebra
      algW (fun _ => rfl) (hTop.isLocalization_basicOpen (secToΓ sX ⊤ (prodSub t S)))
  exact (IsLocalization.algEquiv (Submonoid.powers (prodSub t S))
    (LocSub (Sec sX ⊤) t S) (Sec sX W)).commutes a

private def secEqEquiv {K : Type} [CommRing K] {X : Scheme}
    (sX : X ⟶ Spec (CommRingCat.of K)) {U V : X.Opens} (h : U = V) :
    Sec sX U ≃ₐ[K] Sec sX V := by
  subst h; exact AlgEquiv.refl

private lemma locSubToCovU_hWU {q : ℕ} (α : Fin (q + 1) ↪o Fin c) :
    X.basicOpen (secToΓ sX ⊤ (prodSub t (ordFinset α))) ≤ basicOpenSup sX t := by
  have hle : X.basicOpen (secToΓ sX ⊤ (prodSub t (ordFinset α))) ≤
      X.basicOpen (secToΓ sX ⊤ (t (α 0))) := by
    rw [basicOpen_prodSub_ordFinset sX t α]
    exact opensInter_le (fun j : Fin c => X.basicOpen (secToΓ sX ⊤ (t j))) α 0
  exact hle.trans (le_iSup (fun j : Fin c => X.basicOpen (secToΓ sX ⊤ (t j))) (α 0))

/-- Canonical `K`-algebra isomorphism
`LocSub (Sec sX ⊤) t (ordFinset α) ≃ₐ[K] Sec (U.ι ≫ sX) (opensInter (basicOpenSubFam sX t) α)`. -/
def locSubToCovU {q : ℕ} (α : Fin (q + 1) ↪o Fin c) :
    LocSub (Sec sX ⊤) t (ordFinset α) ≃ₐ[K]
      Sec ((basicOpenSup sX t).ι ≫ sX) (opensInter (basicOpenSubFam sX t) α) :=
  let W : X.Opens := X.basicOpen (secToΓ sX ⊤ (prodSub t (ordFinset α)))
  (locSubToBasicOpen sX hTop t (ordFinset α)).trans
    ((openImmersionSecEquivLocal sX (basicOpenSup sX t) W (locSubToCovU_hWU sX t α)).trans
      (secEqEquiv ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam_inter_eq sX t α).symm))

lemma locSubToCovU_algebraMap {q : ℕ} (α : Fin (q + 1) ↪o Fin c) (a : Sec sX ⊤) :
    locSubToCovU sX hTop t α (algebraMap (Sec sX ⊤) (LocSub (Sec sX ⊤) t (ordFinset α)) a) =
      secPullback (f := (basicOpenSup sX t).ι) (sY := sX) (U := (⊤ : X.Opens)) rfl
        (fun _ _ => trivial) a := by
  let W : X.Opens := X.basicOpen (secToΓ sX ⊤ (prodSub t (ordFinset α)))
  have hInt : opensInter (basicOpenSubFam sX t) α = (basicOpenSup sX t).ι ⁻¹ᵁ W :=
    basicOpenSubFam_inter_eq sX t α
  change secEqEquiv ((basicOpenSup sX t).ι ≫ sX) hInt.symm
      (openImmersionSecEquivLocal sX (basicOpenSup sX t) W (locSubToCovU_hWU sX t α)
        (locSubToBasicOpen sX hTop t (ordFinset α)
          (algebraMap (Sec sX ⊤) (LocSub (Sec sX ⊤) t (ordFinset α)) a))) = _
  rw [locSubToBasicOpen_algebraMap]
  have haux : ∀ (O : (basicOpenSup sX t).toScheme.Opens) (hO : (basicOpenSup sX t).ι ⁻¹ᵁ W = O)
      (hle : O ≤ (basicOpenSup sX t).ι ⁻¹ᵁ (⊤ : X.Opens)),
      secEqEquiv ((basicOpenSup sX t).ι ≫ sX) hO
        (secPullback (f := (basicOpenSup sX t).ι) (sY := sX) rfl (le_refl ((basicOpenSup sX t).ι ⁻¹ᵁ W))
          (secRes sX (X.basicOpen_le (secToΓ sX ⊤ (prodSub t (ordFinset α)))) a)) =
      secPullback (f := (basicOpenSup sX t).ι) (sY := sX) (U := (⊤ : X.Opens)) rfl hle a := by
    intro O hO hle; subst hO
    change (X.presheaf.map (homOfLE (X.basicOpen_le _)).op ≫
        (basicOpenSup sX t).ι.appLE W ((basicOpenSup sX t).ι ⁻¹ᵁ W) (le_refl _)).hom a =
      ((basicOpenSup sX t).ι.appLE ⊤ ((basicOpenSup sX t).ι ⁻¹ᵁ W) hle).hom a
    rw [Scheme.Hom.map_appLE]
  exact haux _ hInt.symm _

private lemma locSubToCovU_face {q : ℕ} (α : Fin (q + 2) ↪o Fin c) (k : Fin (q + 2)) :
    (secRes ((basicOpenSup sX t).ι ≫ sX) (opensInter_le_face (basicOpenSubFam sX t) α k)).comp
        (locSubToCovU sX hTop t (ordFace k α)).toAlgHom =
      (locSubToCovU sX hTop t α).toAlgHom.comp
        (locSubMapK (K := K) t (ordFinset_ordFace_subset k α)) := by
  apply AlgHom.ext; intro z
  have hhom : ((secRes ((basicOpenSup sX t).ι ≫ sX)
        (opensInter_le_face (basicOpenSubFam sX t) α k)).toRingHom.comp
      (locSubToCovU sX hTop t (ordFace k α)).toAlgHom.toRingHom) =
    ((locSubToCovU sX hTop t α).toAlgHom.toRingHom.comp
      (locSubMapK (K := K) t (ordFinset_ordFace_subset k α)).toRingHom) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (prodSub t (ordFinset (ordFace k α))))
    ext a
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgEquiv.coe_toAlgHom]
    change secRes ((basicOpenSup sX t).ι ≫ sX) (opensInter_le_face (basicOpenSubFam sX t) α k)
        (locSubToCovU sX hTop t (ordFace k α) (algebraMap (Sec sX ⊤) _ a)) =
      locSubToCovU sX hTop t α (locSubMap t (ordFinset_ordFace_subset k α) (algebraMap (Sec sX ⊤) _ a))
    rw [locSubToCovU_algebraMap, locSubMap_algebraMap, locSubToCovU_algebraMap]
    have hle1 : opensInter (basicOpenSubFam sX t) (ordFace k α) ≤ (basicOpenSup sX t).ι ⁻¹ᵁ ⊤ :=
      fun _ _ => trivial
    have happ := Scheme.Hom.appLE_map (basicOpenSup sX t).ι hle1
      (homOfLE (opensInter_le_face (basicOpenSubFam sX t) α k)).op
    exact congrArg (fun f : Γ(X, ⊤) ⟶ Γ((basicOpenSup sX t).toScheme,
        opensInter (basicOpenSubFam sX t) α) => f.hom a) happ
  exact congrArg (fun f : LocSub (Sec sX ⊤) t (ordFinset (ordFace k α)) →+* _ => f z) hhom

private lemma locSubToCovU_zero (α : Fin 1 ↪o Fin c) :
    ((locSubToCovU sX hTop t α).toAlgHom.comp
      (locSubMapK (K := K) t (ordFinset_ordFace_subset 0 α))).comp
        (locEmptyEquivK (K := K) t (ordFace 0 α)).toAlgHom =
      secPullback (f := (basicOpenSup sX t).ι) (sY := sX) (U := (⊤ : X.Opens)) rfl
        (fun _ _ => trivial) := by
  ext a
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, locEmptyEquivK_apply]
  change locSubToCovU sX hTop t α (locSubMap t (ordFinset_ordFace_subset 0 α) (algebraMap (Sec sX ⊤) _ a)) = _
  rw [locSubMap_algebraMap, locSubToCovU_algebraMap]

private def sortedEmbOfInj {q : ℕ} (γ : Fin (q + 1) → Fin c) (hγ : Function.Injective γ) :
    Fin (q + 1) ↪o Fin c :=
  (Finset.univ.image γ).orderEmbOfFin (by rw [Finset.card_image_of_injective _ hγ, Finset.card_fin])

private def sortedInjEquiv {q : ℕ} (γ : Fin (q + 1) → Fin c) (hγ : Function.Injective γ) :
    Fin (q + 1) ≃ (Finset.univ.image γ) :=
  Equiv.ofBijective (fun k => ⟨γ k, Finset.mem_image_of_mem γ (Finset.mem_univ k)⟩)
    ⟨fun _ _ hij => hγ (congrArg Subtype.val hij),
     fun ⟨_, hy⟩ => let ⟨k, _, hk⟩ := Finset.mem_image.mp hy; ⟨k, Subtype.ext hk⟩⟩

private def sortedEmbEquiv {q : ℕ} (γ : Fin (q + 1) → Fin c) (hγ : Function.Injective γ) :
    Fin (q + 1) ≃ (Finset.univ.image γ) :=
  Equiv.ofBijective
    (fun k => ⟨sortedEmbOfInj γ hγ k, Finset.orderEmbOfFin_mem (Finset.univ.image γ) _ k⟩)
    ⟨fun _ _ hij => (sortedEmbOfInj γ hγ).injective (congrArg Subtype.val hij),
     fun ⟨y, hy⟩ => by
       have hy' : y ∈ Finset.univ.image (sortedEmbOfInj γ hγ) := by
         rwa [sortedEmbOfInj, Finset.image_orderEmbOfFin_univ]
       obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hy'
       exact ⟨k, Subtype.ext hk⟩⟩

private def sortedPermOfInj {q : ℕ} (γ : Fin (q + 1) → Fin c) (hγ : Function.Injective γ) :
    Equiv.Perm (Fin (q + 1)) :=
  (sortedInjEquiv γ hγ).trans (sortedEmbEquiv γ hγ).symm

private lemma sortedEmbOfInj_comp_perm {q : ℕ} (γ : Fin (q + 1) → Fin c)
    (hγ : Function.Injective γ) :
    (sortedEmbOfInj γ hγ : Fin (q + 1) → Fin c) ∘ sortedPermOfInj γ hγ = γ := by
  funext k
  exact congrArg Subtype.val ((sortedEmbEquiv γ hγ).apply_symm_apply (sortedInjEquiv γ hγ k))

private lemma sortedEmbOfInj_of_ordEmb {q : ℕ} (α : Fin (q + 1) ↪o Fin c) :
    sortedEmbOfInj (α : Fin (q + 1) → Fin c) α.injective = α := by
  dsimp only [sortedEmbOfInj]
  have hcard : (Finset.univ.image (α : Fin (q + 1) → Fin c)).card = q + 1 := by
    rw [Finset.card_image_of_injective _ α.injective, Finset.card_fin]
  exact (Finset.orderEmbOfFin_unique' hcard
    (fun k => Finset.mem_image_of_mem _ (Finset.mem_univ k))).symm

private lemma sortedPermOfInj_of_ordEmb {q : ℕ} (α : Fin (q + 1) ↪o Fin c) :
    sortedPermOfInj (α : Fin (q + 1) → Fin c) α.injective = 1 :=
  Equiv.ext fun k => α.injective (by
    have h := congrFun (sortedEmbOfInj_comp_perm (α : Fin (q + 1) → Fin c) α.injective) k
    rw [Function.comp_apply, sortedEmbOfInj_of_ordEmb] at h
    exact h)

private lemma sortedEmbOfInj_comp_right {q : ℕ} (γ : Fin (q + 1) → Fin c)
    (hγ : Function.Injective γ) (τ : Equiv.Perm (Fin (q + 1))) :
    sortedEmbOfInj (γ ∘ τ) (hγ.comp τ.injective) = sortedEmbOfInj γ hγ := by
  have hS : Finset.univ.image (γ ∘ τ) = Finset.univ.image γ := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨k, hk⟩ => ⟨τ k, hk⟩, fun ⟨k, hk⟩ => ⟨τ.symm k, by simpa using hk⟩⟩
  apply ordEmb_eq_of_ordFinset_eq
  dsimp only [ordFinset, sortedEmbOfInj]
  rw [Finset.image_orderEmbOfFin_univ, Finset.image_orderEmbOfFin_univ, hS]

private lemma sortedPermOfInj_comp_right {q : ℕ} (γ : Fin (q + 1) → Fin c)
    (hγ : Function.Injective γ) (τ : Equiv.Perm (Fin (q + 1))) :
    sortedPermOfInj (γ ∘ τ) (hγ.comp τ.injective) = sortedPermOfInj γ hγ * τ :=
  Equiv.ext fun k => (sortedEmbOfInj γ hγ).injective (by
    have h1 := congrFun (sortedEmbOfInj_comp_perm (γ ∘ τ) (hγ.comp τ.injective)) k
    rw [Function.comp_apply, sortedEmbOfInj_comp_right] at h1
    have h2 := congrFun (sortedEmbOfInj_comp_perm γ hγ) (τ k)
    exact h1.trans h2.symm)

private lemma opensInter_eq_sortedEmb {q : ℕ} (γ : Fin (q + 1) → Fin c)
    (hγ : Function.Injective γ) :
    opensInter (basicOpenSubFam sX t) γ =
      opensInter (basicOpenSubFam sX t) (sortedEmbOfInj γ hγ) := by
  have hcomp := sortedEmbOfInj_comp_perm γ hγ
  have h1 : opensInter (basicOpenSubFam sX t)
      ((sortedEmbOfInj γ hγ : Fin (q + 1) → Fin c) ∘ sortedPermOfInj γ hγ) =
      opensInter (basicOpenSubFam sX t) (sortedEmbOfInj γ hγ) :=
    opensInter_comp_perm (basicOpenSubFam sX t) (sortedEmbOfInj γ hγ) (sortedPermOfInj γ hγ)
  rwa [hcomp] at h1

private def cechAltOfOrd (p q : ℕ) (g : algCechDeRhamObj K t p (q + 1)) :
    cechObj ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) p q := fun γ =>
  if hγ : Function.Injective γ then
    (Equiv.Perm.sign (sortedPermOfInj γ hγ) : ℤ) •
      deRhamSecRes ((basicOpenSup sX t).ι ≫ sX) (le_of_eq (opensInter_eq_sortedEmb sX t γ hγ)) p
        (deRhamMap (locSubToCovU sX hTop t (sortedEmbOfInj γ hγ)).toAlgHom p (g (sortedEmbOfInj γ hγ)))
  else 0

private lemma cechAltOfOrd_isAlt (p q : ℕ) (g : algCechDeRhamObj K t p (q + 1)) :
    IsAltCech ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t)
      (cechAltOfOrd sX hTop t p q g) := by
  refine ⟨fun γ hni => ?_, fun γ τ => ?_⟩
  · dsimp only [cechAltOfOrd]; rw [dite_eq_right hni]
  · by_cases hγ : Function.Injective γ
    · have hγτ : Function.Injective (γ ∘ τ) := hγ.comp τ.injective
      dsimp only [cechAltOfOrd]
      rw [dite_eq_left hγτ, dite_eq_left hγ, map_zsmul, deRhamSecRes_comp_apply, smul_smul]
      have hα := sortedEmbOfInj_comp_right γ hγ τ
      have hσ := sortedPermOfInj_comp_right γ hγ τ
      rw [hσ, map_mul, Units.val_mul, mul_comm (Equiv.Perm.sign _ : ℤ)]
      congr 1
      have haux : ∀ (α₁ α₂ : Fin (q + 1) ↪o Fin c) (h : α₁ = α₂)
          (p1 : opensInter (basicOpenSubFam sX t) (γ ∘ τ) ≤ opensInter (basicOpenSubFam sX t) α₁)
          (p2 : opensInter (basicOpenSubFam sX t) (γ ∘ τ) ≤ opensInter (basicOpenSubFam sX t) α₂),
          deRhamSecRes ((basicOpenSup sX t).ι ≫ sX) p1 p
            (deRhamMap (locSubToCovU sX hTop t α₁).toAlgHom p (g α₁)) =
          deRhamSecRes ((basicOpenSup sX t).ι ≫ sX) p2 p
            (deRhamMap (locSubToCovU sX hTop t α₂).toAlgHom p (g α₂)) := by
        intro α₁ α₂ h p1 p2; subst h; rfl
      exact haux _ _ hα _ _
    · have hγτ : ¬ Function.Injective (γ ∘ τ) := fun h => hγ (fun i j hij =>
        τ.symm.injective (h (a₁ := τ.symm i) (a₂ := τ.symm j) (by simpa using hij)))
      dsimp only [cechAltOfOrd]
      rw [dite_eq_right hγτ, dite_eq_right hγ, map_zero, smul_zero]

private lemma cechAltToOrd_left_inv (p q : ℕ)
    (x : cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) p q) :
    (⟨cechAltOfOrd sX hTop t p q (fun α => deRhamMap (locSubToCovU sX hTop t α).symm.toAlgHom p (x.1 α)),
      cechAltOfOrd_isAlt sX hTop t p q _⟩ :
      cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) p q) = x := by
  apply Subtype.ext; funext γ
  by_cases hγ : Function.Injective γ
  · dsimp only [cechAltOfOrd]
    rw [dite_eq_left hγ]
    let ω : deRhamSec ((basicOpenSup sX t).ι ≫ sX)
        (opensInter (basicOpenSubFam sX t) (sortedEmbOfInj γ hγ)) p := x.1 (sortedEmbOfInj γ hγ)
    change (Equiv.Perm.sign (sortedPermOfInj γ hγ) : ℤ) •
        deRhamSecRes ((basicOpenSup sX t).ι ≫ sX) _ p
          (deRhamMap (locSubToCovU sX hTop t (sortedEmbOfInj γ hγ)).toAlgHom p
            (deRhamMap (locSubToCovU sX hTop t (sortedEmbOfInj γ hγ)).symm.toAlgHom p ω)) =
      x.1 γ
    rw [deRhamMap_algEquiv_apply_symm]
    have hcomp := sortedEmbOfInj_comp_perm γ hγ
    have hc := x.2.2 (sortedEmbOfInj γ hγ) (sortedPermOfInj γ hγ)
    have hcongr := deRhamSecRes_cech_congr ((basicOpenSup sX t).ι ≫ sX)
      (basicOpenSubFam sX t) x.1 hcomp (le_refl _) (le_of_eq (by rw [hcomp]))
    rw [deRhamSecRes_id, LinearMap.id_apply] at hcongr
    have hstep := congrArg
      (deRhamSecRes ((basicOpenSup sX t).ι ≫ sX) (le_of_eq (by rw [hcomp])) p)
      (hc.symm.trans hcongr)
    rw [deRhamSecRes_comp_apply, deRhamSecRes_id, LinearMap.id_apply, map_zsmul,
        deRhamSecRes_comp_apply] at hstep
    exact hstep
  · dsimp only [cechAltOfOrd]; rw [dite_eq_right hγ, x.2.1 γ hγ]

private lemma cechAltToOrd_right_inv (p q : ℕ) (g : algCechDeRhamObj K t p (q + 1)) :
    (fun α => deRhamMap (locSubToCovU sX hTop t α).symm.toAlgHom p
      (cechAltOfOrd sX hTop t p q g α)) = g := by
  funext α
  dsimp only [cechAltOfOrd]
  rw [dite_eq_left α.injective, sortedPermOfInj_of_ordEmb, map_one, Units.val_one, one_zsmul]
  have haux : ∀ (α₁ : Fin (q + 1) ↪o Fin c) (h : α₁ = α)
      (hle : opensInter (basicOpenSubFam sX t) α ≤ opensInter (basicOpenSubFam sX t) α₁),
      deRhamMap (locSubToCovU sX hTop t α).symm.toAlgHom p
        (deRhamSecRes ((basicOpenSup sX t).ι ≫ sX) hle p
          (deRhamMap (locSubToCovU sX hTop t α₁).toAlgHom p (g α₁))) = g α := by
    intro α₁ h hle; subst h
    rw [deRhamSecRes_id, LinearMap.id_apply, deRhamMap_algEquiv_symm_apply]
  exact haux _ (sortedEmbOfInj_of_ordEmb α) _

/-- Linear equivalence identifying alternating Čech cochains
`cechAltSubmodule (U.ι ≫ sX) (basicOpenSubFam sX t) p q` with ordered-embedding
algebraic cochains `algCechDeRhamObj K t p (q + 1)`. -/
def cechAltToOrd (p q : ℕ) :
    cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) p q ≃ₗ[K]
      algCechDeRhamObj K t p (q + 1) where
  toFun c α := deRhamMap (locSubToCovU sX hTop t α).symm.toAlgHom p (c.1 α)
  map_add' c₁ c₂ := funext fun α => map_add _ (c₁.1 α) (c₂.1 α)
  map_smul' r c := funext fun α => map_smul _ r (c.1 α)
  invFun g := ⟨cechAltOfOrd sX hTop t p q g, cechAltOfOrd_isAlt sX hTop t p q g⟩
  left_inv := cechAltToOrd_left_inv sX hTop t p q
  right_inv := cechAltToOrd_right_inv sX hTop t p q

private lemma cechAltToOrd_dV_raw (p q : ℕ)
    (x : cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) p q)
    (α : Fin (q + 2) ↪o Fin c) :
    deRhamMap (locSubToCovU sX hTop t α).symm.toAlgHom p
        (cechDiff ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) p q x.1 α) =
      algCechDeRhamDV (K := K) t p (q + 1) (cechAltToOrd sX hTop t p q x) α := by
  change deRhamMap (locSubToCovU sX hTop t α).symm.toAlgHom p
      (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
        deRhamSecRes _ (opensInter_le_face (basicOpenSubFam sX t) α k) p
          (x.1 (α ∘ k.succAbove))) =
    ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
      deRhamMap (locSubMapK (K := K) t (ordFinset_ordFace_subset k α)) p
        (deRhamMap (locSubToCovU sX hTop t (ordFace k α)).symm.toAlgHom p (x.1 (ordFace k α)))
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul]
  congr 1
  let ω : deRhamModule K (Sec ((basicOpenSup sX t).ι ≫ sX)
      (opensInter (basicOpenSubFam sX t) (⇑α ∘ k.succAbove))) p := x.1 (ordFace k α)
  change deRhamMap (locSubToCovU sX hTop t α).symm.toAlgHom p
      (deRhamMap (secRes _ (opensInter_le_face (basicOpenSubFam sX t) α k)) p ω) =
    deRhamMap (locSubMapK (K := K) t (ordFinset_ordFace_subset k α)) p
      (deRhamMap (locSubToCovU sX hTop t (ordFace k α)).symm.toAlgHom p ω)
  rw [← deRhamMap_comp_apply, ← deRhamMap_comp_apply]
  refine congrArg (fun φ => deRhamMap φ p ω) ?_
  have hface := locSubToCovU_face sX hTop t α k
  ext z
  let z' : Sec ((basicOpenSup sX t).ι ≫ sX) (opensInter (basicOpenSubFam sX t) (ordFace k α)) := z
  have h1 := congrArg (fun φ => (locSubToCovU sX hTop t α).symm
    (φ ((locSubToCovU sX hTop t (ordFace k α)).symm z'))) hface
  change (locSubToCovU sX hTop t α).symm
      (secRes _ (opensInter_le_face (basicOpenSubFam sX t) α k)
        (locSubToCovU sX hTop t (ordFace k α) ((locSubToCovU sX hTop t (ordFace k α)).symm z'))) =
    (locSubToCovU sX hTop t α).symm
      (locSubToCovU sX hTop t α
        (locSubMapK (K := K) t (ordFinset_ordFace_subset k α)
          ((locSubToCovU sX hTop t (ordFace k α)).symm z'))) at h1
  rw [AlgEquiv.apply_symm_apply, AlgEquiv.symm_apply_apply] at h1
  exact h1

private lemma singleOpenCover_inter_eq :
    opensInter (singleOpenCover hTop).open_ (fun _ : Fin 1 => (0 : Fin 1)) = ⊤ := by
  apply Opens.ext; ext x
  change x ∈ opensInter (singleOpenCover hTop).open_ (fun _ : Fin 1 => (0 : Fin 1)) ↔ True
  rw [mem_opensInter]
  exact ⟨fun _ => trivial, fun _ _ => trivial⟩

end AffinePurityPrep

section AffinePurityMain

variable {K : Type} [Field K] [CharZero K]
variable {X : Scheme} (sX : X ⟶ Spec (CommRingCat.of K))
variable (hTop : IsAffineOpen (⊤ : X.Opens))
variable {c : ℕ} (t : Fin c → Sec sX ⊤)

private def singleTopEquiv :
    Sec sX (opensInter (singleOpenCover hTop).open_ (fun _ : Fin 1 => (0 : Fin 1))) ≃ₐ[K]
      Sec sX ⊤ :=
  secEqEquiv sX (singleOpenCover_inter_eq hTop)

private lemma cechSingleToOrd_left_inv (p : ℕ)
    (x : cechAltSubmodule sX (singleOpenCover hTop).open_ p 0) :
    (⟨fun γ =>
        have hγ : γ = fun _ : Fin 1 => (0 : Fin 1) := by funext i; exact Subsingleton.elim _ _
        deRhamSecRes sX (le_of_eq (by rw [hγ])) p
          (deRhamMap (singleTopEquiv sX hTop).symm.toAlgHom p
            (deRhamMap (locEmptyEquivK (K := K) t (ordEmpty c)).symm.toAlgHom p
              (deRhamMap (locEmptyEquivK (K := K) t (ordEmpty c)).toAlgHom p
                (deRhamMap (singleTopEquiv sX hTop).toAlgHom p (x.1 (fun _ : Fin 1 => (0 : Fin 1))))))),
      isAltCech_zero sX (singleOpenCover hTop).open_ p _⟩ :
      cechAltSubmodule sX (singleOpenCover hTop).open_ p 0) = x := by
  apply Subtype.ext; funext γ
  have hγ : γ = fun _ : Fin 1 => (0 : Fin 1) := by funext i; exact Subsingleton.elim _ _
  subst hγ
  change deRhamSecRes sX _ p _ = _
  rw [deRhamSecRes_id, LinearMap.id_apply, deRhamMap_algEquiv_symm_apply,
    deRhamMap_algEquiv_symm_apply]

omit [CharZero K] in
private lemma cechSingleToOrd_right_inv (p : ℕ) (g : algCechDeRhamObj K t p 0) :
    (fun α =>
      deRhamMap (locEmptyEquivK (K := K) t α).toAlgHom p
        (deRhamMap (singleTopEquiv sX hTop).toAlgHom p
          (deRhamSecRes sX (le_of_eq rfl) p
            (deRhamMap (singleTopEquiv sX hTop).symm.toAlgHom p
              (deRhamMap (locEmptyEquivK (K := K) t (ordEmpty c)).symm.toAlgHom p
                (g (ordEmpty c))))))) = g := by
  funext α
  have hα := ordEmpty_unique α
  subst hα
  rw [deRhamSecRes_id, LinearMap.id_apply, deRhamMap_algEquiv_apply_symm,
    deRhamMap_algEquiv_apply_symm]

/-- Linear equivalence on the 1-open cover `singleOpenCover hTop`:
`cechAltSubmodule sX (singleOpenCover hTop).open_ p 0 ≃ₗ[K] algCechDeRhamObj K t p 0`. -/
def cechSingleToOrd (p : ℕ) :
    cechAltSubmodule sX (singleOpenCover hTop).open_ p 0 ≃ₗ[K] algCechDeRhamObj K t p 0 where
  toFun x α :=
    deRhamMap (locEmptyEquivK (K := K) t α).toAlgHom p
      (deRhamMap (singleTopEquiv sX hTop).toAlgHom p (x.1 (fun _ : Fin 1 => (0 : Fin 1))))
  map_add' x₁ x₂ := by
    funext α
    change deRhamMap (locEmptyEquivK (K := K) t α).toAlgHom p
        (deRhamMap (singleTopEquiv sX hTop).toAlgHom p (x₁.1 (fun _ => 0) + x₂.1 (fun _ => 0))) = _
    rw [map_add, map_add]; rfl
  map_smul' r x := by
    funext α
    change deRhamMap (locEmptyEquivK (K := K) t α).toAlgHom p
        (deRhamMap (singleTopEquiv sX hTop).toAlgHom p (r • x.1 (fun _ => 0))) = _
    rw [map_smul, map_smul]; rfl
  invFun g :=
    ⟨fun γ =>
      have hγ : γ = fun _ : Fin 1 => (0 : Fin 1) := by funext i; exact Subsingleton.elim _ _
      deRhamSecRes sX (le_of_eq (by rw [hγ])) p
        (deRhamMap (singleTopEquiv sX hTop).symm.toAlgHom p
          (deRhamMap (locEmptyEquivK (K := K) t (ordEmpty c)).symm.toAlgHom p (g (ordEmpty c)))),
     isAltCech_zero sX (singleOpenCover hTop).open_ p _⟩
  left_inv := cechSingleToOrd_left_inv sX hTop t p
  right_inv := cechSingleToOrd_right_inv sX hTop t p

private lemma cechAltToOrd_dH (p q : ℕ)
    (x : cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t).open_ p q) :
    cechAltToOrd sX hTop t (p + 1) q
        ((cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).dH p q x) =
      algCechDeRhamDH (K := K) t p (q + 1) (cechAltToOrd sX hTop t p q x) := by
  funext α
  change deRhamMap (locSubToCovU sX hTop t α).symm.toAlgHom (p + 1)
      (deRhamDiff K _ p (x.1 α)) =
    deRhamDiff K _ p (deRhamMap (locSubToCovU sX hTop t α).symm.toAlgHom p (x.1 α))
  exact deRhamMap_diff (locSubToCovU sX hTop t α).symm.toAlgHom p (x.1 α)

private lemma cechAltToOrd_dV (p q : ℕ)
    (x : cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t).open_ p q) :
    cechAltToOrd sX hTop t p (q + 1)
        ((cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).dV p q x) =
      algCechDeRhamDV (K := K) t p (q + 1) (cechAltToOrd sX hTop t p q x) :=
  funext fun α => cechAltToOrd_dV_raw sX hTop t p q x α

private lemma cechSingleToOrd_dH (p : ℕ)
    (x : cechAltSubmodule sX (singleOpenCover hTop).open_ p 0) :
    cechSingleToOrd sX hTop t (p + 1) ((cechAltBicomplex sX (singleOpenCover hTop)).dH p 0 x) =
      algCechDeRhamDH (K := K) t p 0 (cechSingleToOrd sX hTop t p x) := by
  funext α
  change deRhamMap (locEmptyEquivK (K := K) t α).toAlgHom (p + 1)
      (deRhamMap _ (p + 1) (deRhamDiff K _ p (x.1 (fun _ => 0)))) =
    deRhamDiff K _ p (deRhamMap (locEmptyEquivK (K := K) t α).toAlgHom p
      (deRhamMap _ p (x.1 (fun _ => 0))))
  rw [deRhamMap_diff, deRhamMap_diff]

private def pullbackAltSinglePhi :=
  pullbackChainMap (f := (basicOpenSup sX t).ι) (sY := sX) rfl
    (basicOpenCover sX hTop t) (singleOpenCover hTop) (fun _ => 0) (fun _ _ _ => trivial)

private lemma pullbackAltSingle_isAlt (m : ℕ)
    (x : (cechAltComplex sX (singleOpenCover hTop)).obj (Int.ofNat m))
    (p q : ℕ) (h : PLift (p + q = m)) :
    IsAltCech ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t)
      (((pullbackAltSinglePhi sX hTop t).f (Int.ofNat m)
        ((cechAltIncl sX (singleOpenCover hTop)).f (Int.ofNat m) x)) p q h) := by
  cases q with
  | zero => exact isAltCech_zero ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) p _
  | succ q' =>
    have hx0 : x p (q' + 1) h = 0 :=
      @Subsingleton.elim _ (cechAltSubmodule_subsingleton_of_ge sX
        (singleOpenCover hTop).open_ p (q' + 1) (Nat.succ_le_succ (Nat.zero_le q'))) _ 0
    have hval : ((pullbackAltSinglePhi sX hTop t).f (Int.ofNat m)
        ((cechAltIncl sX (singleOpenCover hTop)).f (Int.ofNat m) x)) p (q' + 1) h = 0 := by
      funext α
      change deRhamMap (secPullback (f := (basicOpenSup sX t).ι) (sY := sX) rfl _) p
          ((x p (q' + 1) h).1 _) = 0
      rw [hx0]; exact map_zero _
    rw [hval]
    exact (cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX)
      (basicOpenSubFam sX t) p (q' + 1)).zero_mem

private def pullbackAltSingleNat (m : ℕ) :
    (cechAltComplex sX (singleOpenCover hTop)).obj (Int.ofNat m) →ₗ[K]
    (cechAltComplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).obj (Int.ofNat m) where
  toFun x p q h :=
    ⟨((pullbackAltSinglePhi sX hTop t).f (Int.ofNat m)
      ((cechAltIncl sX (singleOpenCover hTop)).f (Int.ofNat m) x)) p q h,
      pullbackAltSingle_isAlt sX hTop t m x p q h⟩
  map_add' x₁ x₂ := by
    funext p q h; apply Subtype.ext
    have htot := (congrArg ((pullbackAltSinglePhi sX hTop t).f (Int.ofNat m))
      (map_add ((cechAltIncl sX (singleOpenCover hTop)).f (Int.ofNat m)) x₁ x₂)).trans
      (map_add ((pullbackAltSinglePhi sX hTop t).f (Int.ofNat m)) _ _)
    exact congrFun (congrFun (congrFun htot p) q) h
  map_smul' r x := by
    funext p q h; apply Subtype.ext
    have htot := (congrArg ((pullbackAltSinglePhi sX hTop t).f (Int.ofNat m))
      (map_smul ((cechAltIncl sX (singleOpenCover hTop)).f (Int.ofNat m)) r x)).trans
      (map_smul ((pullbackAltSinglePhi sX hTop t).f (Int.ofNat m)) r _)
    exact congrFun (congrFun (congrFun htot p) q) h

private lemma pullbackAltSingle_comm_nat (m : ℕ)
    (x : (cechAltComplex sX (singleOpenCover hTop)).obj (Int.ofNat m)) :
    (cechAltComplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).d (Int.ofNat m)
        (pullbackAltSingleNat sX hTop t m x) =
      pullbackAltSingleNat sX hTop t (m + 1)
        ((cechAltComplex sX (singleOpenCover hTop)).d (Int.ofNat m) x) := by
  let φ := pullbackAltSinglePhi sX hTop t
  let inclX := cechAltIncl sX (singleOpenCover hTop)
  let inclU := cechAltIncl ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)
  have h1 := inclU.comm_apply (Int.ofNat m) (pullbackAltSingleNat sX hTop t m x)
  have h2 := φ.comm_apply (Int.ofNat m) (inclX.f (Int.ofNat m) x)
  have h3 := inclX.comm_apply (Int.ofNat m) x
  have hEq : inclU.f (Int.ofNat m + 1) ((cechAltComplex ((basicOpenSup sX t).ι ≫ sX)
        (basicOpenCover sX hTop t)).d (Int.ofNat m) (pullbackAltSingleNat sX hTop t m x)) =
      inclU.f (Int.ofNat m + 1) (pullbackAltSingleNat sX hTop t (m + 1)
        ((cechAltComplex sX (singleOpenCover hTop)).d (Int.ofNat m) x)) :=
    h1.symm.trans (h2.trans (congrArg (φ.f (Int.ofNat m + 1)) h3))
  funext p q h; apply Subtype.ext
  exact congrFun (congrFun (congrFun hEq p) q) h

private lemma pullbackAltSingle_comm_negZero :
    (0 : (cechAltComplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).obj (Int.ofNat 0)) =
      pullbackAltSingleNat sX hTop t 0 0 := by
  funext p q h; apply Subtype.ext; funext α
  exact (congrFun (congrFun (congrFun (congrFun
    (map_zero ((pullbackAltSinglePhi sX hTop t).f (Int.ofNat 0))) p) q) h) α).symm

/-- Pullback chain map restricted to alternating complexes
`cechAltComplex sX CovX → cechAltComplex (U.ι ≫ sX) CovU`. -/
def pullbackAltSingle :
    KChainMap
      (cechAltComplex sX (singleOpenCover hTop))
      (cechAltComplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)) where
  f n := match n with
    | Int.ofNat m => pullbackAltSingleNat sX hTop t m
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat m => LinearMap.ext (pullbackAltSingle_comm_nat sX hTop t m)
    | Int.negSucc 0 => LinearMap.ext fun _ => pullbackAltSingle_comm_negZero sX hTop t
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

lemma pullbackAltSingle_sq :
    let ρ : Fin (basicOpenCover sX hTop t).m → Fin (singleOpenCover hTop).m := fun _ => 0
    have hρ : ∀ i, (basicOpenCover sX hTop t).open_ i ≤
        (basicOpenSup sX t).ι ⁻¹ᵁ (singleOpenCover hTop).open_ (ρ i) := fun _ _ _ => trivial
    (pullbackChainMap (f := (basicOpenSup sX t).ι) (sY := sX) rfl
        (basicOpenCover sX hTop t) (singleOpenCover hTop) ρ hρ).comp
      (cechAltIncl sX (singleOpenCover hTop)) =
    (cechAltIncl ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).comp
      (pullbackAltSingle sX hTop t) := by
  apply KChainMap.ext; intro n; cases n with
  | ofNat _ => exact LinearMap.ext fun _ => rfl
  | negSucc _ => exact LinearMap.ext fun _ => rfl

private lemma cechAltToOrd_pullback_zero (p : ℕ)
    (x : (cechAltBicomplex sX (singleOpenCover hTop)).totObj p) :
    cechAltToOrd sX hTop t p 0 (((pullbackAltSingle sX hTop t).f (Int.ofNat p) x) p 0 ⟨add_zero p⟩) =
      algCechDeRhamDV (K := K) t p 0 (cechSingleToOrd sX hTop t p (x p 0 ⟨add_zero p⟩)) := by
  funext α
  let ω0 : deRhamSec sX (opensInter (singleOpenCover hTop).open_ (fun _ : Fin 1 => (0 : Fin 1))) p :=
    (x p 0 ⟨add_zero p⟩).1 (fun _ : Fin 1 => (0 : Fin 1))
  change deRhamMap (locSubToCovU sX hTop t α).symm.toAlgHom p
      (deRhamMap (secPullback (f := (basicOpenSup sX t).ι) (sY := sX) rfl _) p ω0) =
    ∑ k : Fin 1, (-1 : ℤ) ^ k.1 •
      deRhamMap (locSubMapK (K := K) t (ordFinset_ordFace_subset k α)) p
        (cechSingleToOrd sX hTop t p (x p 0 ⟨add_zero p⟩) (ordFace k α))
  rw [Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_zsmul]
  let eTop := singleTopEquiv sX hTop
  change deRhamMap (locSubToCovU sX hTop t α).symm.toAlgHom p
      (deRhamMap (secPullback (f := (basicOpenSup sX t).ι) (sY := sX) rfl _) p ω0) =
    deRhamMap (locSubMapK (K := K) t (ordFinset_ordFace_subset 0 α)) p
      (deRhamMap (locEmptyEquivK (K := K) t (ordFace 0 α)).toAlgHom p
        (deRhamMap eTop.toAlgHom p ω0))
  rw [← deRhamMap_comp_apply, ← deRhamMap_comp_apply, ← deRhamMap_comp_apply]
  refine congrArg (fun φ => deRhamMap φ p ω0) ?_
  ext a
  apply (locSubToCovU sX hTop t α).injective
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]
  have h0 := AlgHom.congr_fun (locSubToCovU_zero sX hTop t α) (eTop a)
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at h0
  rw [h0]
  have haux : ∀ (O : X.Opens) (hO : O = ⊤) (a' : Sec sX O)
      (hle : opensInter (basicOpenSubFam sX t) α ≤ (basicOpenSup sX t).ι ⁻¹ᵁ O),
      secPullback (f := (basicOpenSup sX t).ι) (sY := sX) rfl hle a' =
      secPullback (f := (basicOpenSup sX t).ι) (sY := sX) (U := (⊤ : X.Opens)) rfl
        (fun _ _ => trivial) (secEqEquiv sX hO a') := by
    intro O hO a' hle; subst hO; rfl
  exact haux _ (singleOpenCover_inter_eq hTop) a _

private lemma objEq_sub_nat (n' : ℕ) : Int.ofNat (n' + 1) - 1 = Int.ofNat n' := by
  change (n' + 1 : ℤ) - 1 = (n' : ℤ); omega

/-- Extract the second component of `Fib(pullbackAltSingle)` in degree `n' + 1` as a `totObj n'`. -/
def fibAltSnd (n' : ℕ) :
    (KComplex.fib (pullbackAltSingle sX hTop t)).obj (Int.ofNat (n' + 1)) →ₗ[K]
      (cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).totObj n' :=
  ((cechAltComplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).objEq
    (objEq_sub_nat n')).toLinearMap.comp (LinearMap.snd K _ _)

private lemma fibAltSnd_d (m : ℕ)
    (xy : (KComplex.fib (pullbackAltSingle sX hTop t)).obj (Int.ofNat m)) :
    fibAltSnd sX hTop t m ((KComplex.fib (pullbackAltSingle sX hTop t)).d (Int.ofNat m) xy) =
      (pullbackAltSingle sX hTop t).f (Int.ofNat m) xy.1 -
        (cechAltComplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).dEq
          (sub_add_cancel (Int.ofNat m) 1) xy.2 := by
  have hcomp : ∀ (C : KComplex.{0, 0} K) (i j : ℤ) (h1 : i = j) (h2 : j = i) (z : C.obj i),
      C.objEq h2 (C.objEq h1 z) = z := by intro C i j h1 h2 z; subst h1; rfl
  exact hcomp (cechAltComplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t))
    (Int.ofNat m) (Int.ofNat m + 1 - 1) _ _ _

private lemma fibAltSnd_dEq_nat (m' : ℕ)
    (xy : (KComplex.fib (pullbackAltSingle sX hTop t)).obj (Int.ofNat (m' + 1))) :
    (cechAltComplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).dEq
        (sub_add_cancel (Int.ofNat (m' + 1)) 1) xy.2 =
      (cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).totD m'
        (fibAltSnd sX hTop t m' xy) := by
  have haux : ∀ (C : KComplex.{0, 0} K) (i j : ℤ) (hij : i = j) (hik : i + 1 = Int.ofNat (m' + 1))
      (hjk : j + 1 = Int.ofNat (m' + 1)) (z : C.obj i),
      C.dEq hik z = C.dEq hjk (C.objEq hij z) := by
    intro C i j hij hik hjk z; subst hij; rfl
  exact haux (cechAltComplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t))
    (Int.ofNat (m' + 1) - 1) (Int.ofNat m') (objEq_sub_nat m')
    (sub_add_cancel (Int.ofNat (m' + 1)) 1) rfl xy.2

private def fibAltToAlgToFun (n : ℕ)
    (xy : (KComplex.fib (pullbackAltSingle sX hTop t)).obj (Int.ofNat n)) :
    (algCechDeRhamBicomplex K (Sec sX ⊤) t).totObj n := fun p q h =>
  match q, h with
  | 0, h =>
    have hp : p = n := by have := h.down; omega
    hp ▸ cechSingleToOrd sX hTop t n (xy.1 n 0 ⟨add_zero n⟩)
  | q' + 1, h =>
    match n, h with
    | 0, h => absurd h.down (by omega)
    | n' + 1, h =>
      (-1 : ℤ) ^ (p + q') • cechAltToOrd sX hTop t p q'
        (fibAltSnd sX hTop t n' xy p q' ⟨by have := h.down; omega⟩)

private lemma fibAltToAlgFun_add (n : ℕ)
    (xy₁ xy₂ : (KComplex.fib (pullbackAltSingle sX hTop t)).obj (Int.ofNat n)) :
    fibAltToAlgToFun sX hTop t n (xy₁ + xy₂) =
      fibAltToAlgToFun sX hTop t n xy₁ + fibAltToAlgToFun sX hTop t n xy₂ := by
  funext p q h
  cases q with
  | zero =>
    have hp : p = n := by have := h.down; omega
    subst hp
    exact map_add (cechSingleToOrd sX hTop t p) _ _
  | succ q' =>
    cases n with
    | zero => exact absurd h.down (by omega)
    | succ n' =>
      let a₁ : cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) p q' :=
        fibAltSnd sX hTop t n' xy₁ p q' ⟨by have := h.down; omega⟩
      let a₂ : cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) p q' :=
        fibAltSnd sX hTop t n' xy₂ p q' ⟨by have := h.down; omega⟩
      have hsum : (fibAltSnd sX hTop t n' (xy₁ + xy₂) p q' ⟨by have := h.down; omega⟩ :
          cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) p q') = a₁ + a₂ := by
        rw [map_add]; rfl
      change (-1 : ℤ) ^ (p + q') • cechAltToOrd sX hTop t p q'
          (fibAltSnd sX hTop t n' (xy₁ + xy₂) p q' ⟨by have := h.down; omega⟩) =
        (-1 : ℤ) ^ (p + q') • cechAltToOrd sX hTop t p q' a₁ +
        (-1 : ℤ) ^ (p + q') • cechAltToOrd sX hTop t p q' a₂
      rw [hsum, map_add (cechAltToOrd sX hTop t p q') a₁ a₂, smul_add]

private lemma fibAltToAlgFun_smul (n : ℕ) (r : K)
    (xy : (KComplex.fib (pullbackAltSingle sX hTop t)).obj (Int.ofNat n)) :
    fibAltToAlgToFun sX hTop t n (r • xy) = r • fibAltToAlgToFun sX hTop t n xy := by
  funext p q h
  cases q with
  | zero =>
    have hp : p = n := by have := h.down; omega
    subst hp
    exact map_smul (cechSingleToOrd sX hTop t p) r _
  | succ q' =>
    cases n with
    | zero => exact absurd h.down (by omega)
    | succ n' =>
      let a : cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) p q' :=
        fibAltSnd sX hTop t n' xy p q' ⟨by have := h.down; omega⟩
      have hsm : (fibAltSnd sX hTop t n' (r • xy) p q' ⟨by have := h.down; omega⟩ :
          cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) p q') = r • a := by
        rw [map_smul]; rfl
      change (-1 : ℤ) ^ (p + q') • cechAltToOrd sX hTop t p q'
          (fibAltSnd sX hTop t n' (r • xy) p q' ⟨by have := h.down; omega⟩) =
        r • ((-1 : ℤ) ^ (p + q') • cechAltToOrd sX hTop t p q' a)
      rw [hsm, map_smul (cechAltToOrd sX hTop t p q') r a, smul_comm]

private def fibAltToAlgFun (n : ℕ) :
    (KComplex.fib (pullbackAltSingle sX hTop t)).obj (Int.ofNat n) →ₗ[K]
      (algCechDeRhamBicomplex K (Sec sX ⊤) t).totObj n where
  toFun := fibAltToAlgToFun sX hTop t n
  map_add' := fibAltToAlgFun_add sX hTop t n
  map_smul' := fibAltToAlgFun_smul sX hTop t n

private lemma fibAltSnd_d_succ (m' : ℕ)
    (xy : (KComplex.fib (pullbackAltSingle sX hTop t)).obj (Int.ofNat (m' + 1)))
    (p q : ℕ) (h : PLift (p + q = m' + 1)) :
    fibAltSnd sX hTop t (m' + 1)
        ((KComplex.fib (pullbackAltSingle sX hTop t)).d (Int.ofNat (m' + 1)) xy) p q h =
      ((pullbackAltSingle sX hTop t).f (Int.ofNat (m' + 1)) xy.1) p q h -
        (cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).totD m'
          (fibAltSnd sX hTop t m' xy) p q h := by
  have h1 := fibAltSnd_d sX hTop t (m' + 1) xy
  rw [fibAltSnd_dEq_nat sX hTop t m' xy] at h1
  exact congrFun (congrFun (congrFun h1 p) q) h

private lemma zsmul_neg_one_pow_succ_sub {M : Type*} [AddCommGroup M] (k : ℕ) (a b : M) :
    (-1 : ℤ) ^ (k + 0) • a + (-1 : ℤ) ^ (k + 1) • b = (-1 : ℤ) ^ ((k + 1) + 0) • (b - a) := by
  rw [add_zero k, add_zero (k + 1)]
  rcases neg_one_pow_eq_or ℤ k with h | h
  · rw [pow_succ (-1 : ℤ) k, h, one_mul, one_zsmul, neg_one_zsmul, neg_one_zsmul, neg_sub]
    abel
  · rw [pow_succ (-1 : ℤ) k, h, neg_one_mul, neg_neg, one_zsmul, one_zsmul, neg_one_zsmul]
    abel

private lemma zsmul_neg_one_pow_neg_succ {M : Type*} [AddCommGroup M] (r : ℕ) (a : M) :
    (-1 : ℤ) ^ (0 + r) • a = -((-1 : ℤ) ^ (0 + (r + 1)) • a) := by
  rw [zero_add r, zero_add (r + 1)]
  rcases neg_one_pow_eq_or ℤ r with h | h
  · rw [pow_succ (-1 : ℤ) r, h, one_mul, one_zsmul, neg_one_zsmul, neg_neg]
  · rw [pow_succ (-1 : ℤ) r, h, neg_one_mul, neg_neg, one_zsmul, neg_one_zsmul]

private lemma zsmul_neg_one_pow_pair {M : Type*} [AddCommGroup M] (p r : ℕ) (a b : M) :
    (-1 : ℤ) ^ (p + (r + 1)) • a + (-1 : ℤ) ^ (p + 1) • ((-1 : ℤ) ^ ((p + 1) + r) • b) =
      -((-1 : ℤ) ^ ((p + 1) + (r + 1)) • (a + (-1 : ℤ) ^ (p + 1) • b)) := by
  have h1 : (p + 1) + (r + 1) = (p + (r + 1)) + 1 := by omega
  have h2 : (p + 1) + r = p + (r + 1) := by omega
  rw [h1, h2]
  rcases neg_one_pow_eq_or ℤ (p + (r + 1)) with hpr | hpr <;>
    rcases neg_one_pow_eq_or ℤ (p + 1) with hp | hp <;>
    simp only [pow_succ (-1 : ℤ) (p + (r + 1)), hpr, hp, one_mul, neg_one_mul, neg_neg,
      one_zsmul, neg_one_zsmul] <;>
    abel

omit [CharZero K] in
private lemma map_neg_one_pow_zsmul {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module K M] [Module K N] (f : M →ₗ[K] N) (k : ℕ) (x : M) :
    f ((-1 : ℤ) ^ k • x) = (-1 : ℤ) ^ k • f x := by
  rcases neg_one_pow_eq_or ℤ k with h | h
  · rw [h, one_zsmul, one_zsmul]
  · rw [h, neg_one_zsmul, neg_one_zsmul, map_neg]

private lemma neg_one_pow_zsmul_neg {M : Type*} [AddCommGroup M] (k : ℕ) (x : M) :
    (-1 : ℤ) ^ k • (-x) = -((-1 : ℤ) ^ k • x) := by
  rcases neg_one_pow_eq_or ℤ k with h | h
  · rw [h, one_zsmul, one_zsmul]
  · rw [h, neg_one_zsmul, neg_one_zsmul]

private lemma fibAltToAlgFun_comm_q1_succ (m' : ℕ)
    (xy : (KComplex.fib (pullbackAltSingle sX hTop t)).obj (Int.ofNat (m' + 1))) :
    (algCechDeRhamBicomplex K (Sec sX ⊤) t).totD (m' + 1) (fibAltToAlgFun sX hTop t (m' + 1) xy)
        (m' + 1) 1 ⟨rfl⟩ =
      fibAltToAlgFun sX hTop t ((m' + 1) + 1)
        ((KComplex.fib (pullbackAltSingle sX hTop t)).d (Int.ofNat (m' + 1)) xy) (m' + 1) 1 ⟨rfl⟩ := by
  have h1 : (algCechDeRhamBicomplex K (Sec sX ⊤) t).totD (m' + 1)
      (fibAltToAlgFun sX hTop t (m' + 1) xy) (m' + 1) 1 ⟨rfl⟩ =
      algCechDeRhamDH (K := K) t m' 1
        ((-1 : ℤ) ^ (m' + 0) • cechAltToOrd sX hTop t m' 0
          (fibAltSnd sX hTop t m' xy m' 0 ⟨add_zero m'⟩)) +
      (-1 : ℤ) ^ (m' + 1) • algCechDeRhamDV (K := K) t (m' + 1) 0
        (cechSingleToOrd sX hTop t (m' + 1) (xy.1 (m' + 1) 0 ⟨add_zero (m' + 1)⟩)) :=
    KBicomplex.totD_succ_succ (algCechDeRhamBicomplex K (Sec sX ⊤) t) (m' + 1) m' 0 ⟨rfl⟩ _
  have h2 : fibAltToAlgFun sX hTop t ((m' + 1) + 1)
      ((KComplex.fib (pullbackAltSingle sX hTop t)).d (Int.ofNat (m' + 1)) xy) (m' + 1) 1 ⟨rfl⟩ =
      (-1 : ℤ) ^ ((m' + 1) + 0) • cechAltToOrd sX hTop t (m' + 1) 0
        ((((pullbackAltSingle sX hTop t).f (Int.ofNat (m' + 1)) xy.1) (m' + 1) 0 ⟨add_zero (m' + 1)⟩ :
            cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) (m' + 1) 0) -
         ((cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).dH m' 0
           (fibAltSnd sX hTop t m' xy m' 0 ⟨add_zero m'⟩) :
            cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) (m' + 1) 0)) := by
    have hpt := fibAltSnd_d_succ sX hTop t m' xy (m' + 1) 0 ⟨add_zero (m' + 1)⟩
    have htot := KBicomplex.totD_succ_zero (cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX)
      (basicOpenCover sX hTop t)) m' m' ⟨add_zero (m' + 1)⟩ (fibAltSnd sX hTop t m' xy)
    change (-1 : ℤ) ^ ((m' + 1) + 0) • cechAltToOrd sX hTop t (m' + 1) 0
        (fibAltSnd sX hTop t (m' + 1)
          ((KComplex.fib (pullbackAltSingle sX hTop t)).d (Int.ofNat (m' + 1)) xy)
          (m' + 1) 0 ⟨add_zero (m' + 1)⟩) = _
    refine congrArg (fun v => (-1 : ℤ) ^ ((m' + 1) + 0) • cechAltToOrd sX hTop t (m' + 1) 0 v) ?_
    exact hpt.trans (congrArg (_ - ·) htot)
  have ha := cechAltToOrd_pullback_zero sX hTop t (m' + 1) xy.1
  have hb := cechAltToOrd_dH sX hTop t m' 0 (fibAltSnd sX hTop t m' xy m' 0 ⟨add_zero m'⟩)
  have hsub := map_sub (cechAltToOrd sX hTop t (m' + 1) 0)
    (((pullbackAltSingle sX hTop t).f (Int.ofNat (m' + 1)) xy.1) (m' + 1) 0 ⟨add_zero (m' + 1)⟩)
    ((cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).dH m' 0
      (fibAltSnd sX hTop t m' xy m' 0 ⟨add_zero m'⟩))
  have hL := map_neg_one_pow_zsmul (algCechDeRhamDH (K := K) t m' 1) (m' + 0)
    (cechAltToOrd sX hTop t m' 0 (fibAltSnd sX hTop t m' xy m' 0 ⟨add_zero m'⟩))
  have hL' := h1.trans (congrArg (· + _) hL)
  have hR' := h2.trans (congrArg (fun v => (-1 : ℤ) ^ ((m' + 1) + 0) • v)
    (hsub.trans (congrArg₂ (· - ·) ha hb)))
  exact hL'.trans ((zsmul_neg_one_pow_succ_sub m' _ _).trans hR'.symm)

private lemma fibAltToAlgFun_comm_qsucc_hRHS0 (m' p r : ℕ) (h : PLift (p + (r + 2) = (m' + 1) + 1))
    (xy : (KComplex.fib (pullbackAltSingle sX hTop t)).obj (Int.ofNat (m' + 1))) :
    fibAltToAlgFun sX hTop t ((m' + 1) + 1)
      ((KComplex.fib (pullbackAltSingle sX hTop t)).d (Int.ofNat (m' + 1)) xy) p (r + 2) h =
      -((-1 : ℤ) ^ (p + (r + 1)) • cechAltToOrd sX hTop t p (r + 1)
        ((cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).totD m'
          (fibAltSnd sX hTop t m' xy) p (r + 1) ⟨by have := h.down; omega⟩)) := by
  have hpr : p + (r + 1) = m' + 1 := by have := h.down; omega
  have hpt := fibAltSnd_d_succ sX hTop t m' xy p (r + 1) ⟨hpr⟩
  have hφ0 : ((pullbackAltSingle sX hTop t).f (Int.ofNat (m' + 1)) xy.1) p (r + 1) ⟨hpr⟩ = 0 := by
    apply Subtype.ext; funext α
    have hc0 : xy.1 p (r + 1) ⟨hpr⟩ = 0 :=
      @Subsingleton.elim _ (cechAltSubmodule_subsingleton_of_ge sX
        (singleOpenCover hTop).open_ p (r + 1) (Nat.succ_le_succ (Nat.zero_le r))) _ 0
    change deRhamMap (secPullback (f := (basicOpenSup sX t).ι) (sY := sX) rfl _) p
        ((xy.1 p (r + 1) ⟨hpr⟩).1 _) = 0
    rw [hc0]; exact map_zero _
  let w : cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) p (r + 1) :=
    (cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).totD m'
      (fibAltSnd sX hTop t m' xy) p (r + 1) ⟨hpr⟩
  have hneg : (fibAltSnd sX hTop t (m' + 1)
      ((KComplex.fib (pullbackAltSingle sX hTop t)).d (Int.ofNat (m' + 1)) xy) p (r + 1) ⟨hpr⟩ :
      cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) p (r + 1)) = -w := by
    rw [hpt, hφ0, zero_sub]; rfl
  change (-1 : ℤ) ^ (p + (r + 1)) • cechAltToOrd sX hTop t p (r + 1)
      (fibAltSnd sX hTop t (m' + 1)
        ((KComplex.fib (pullbackAltSingle sX hTop t)).d (Int.ofNat (m' + 1)) xy) p (r + 1) ⟨hpr⟩) =
    -((-1 : ℤ) ^ (p + (r + 1)) • cechAltToOrd sX hTop t p (r + 1) w)
  rw [hneg, map_neg (cechAltToOrd sX hTop t p (r + 1)) w, neg_one_pow_zsmul_neg]

private lemma fibAltToAlgFun_comm_qsucc_zero (m' r : ℕ) (h : PLift (0 + (r + 2) = (m' + 1) + 1))
    (xy : (KComplex.fib (pullbackAltSingle sX hTop t)).obj (Int.ofNat (m' + 1))) :
    (algCechDeRhamBicomplex K (Sec sX ⊤) t).totD (m' + 1) (fibAltToAlgFun sX hTop t (m' + 1) xy)
        0 (r + 2) h =
      fibAltToAlgFun sX hTop t ((m' + 1) + 1)
        ((KComplex.fib (pullbackAltSingle sX hTop t)).d (Int.ofNat (m' + 1)) xy) 0 (r + 2) h := by
  have hpr : 0 + (r + 1) = m' + 1 := by have := h.down; omega
  have hr : 0 + r = m' := by omega
  let y0 : cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenSubFam sX t) 0 r :=
    fibAltSnd sX hTop t m' xy 0 r ⟨hr⟩
  have hLHS : (algCechDeRhamBicomplex K (Sec sX ⊤) t).totD (m' + 1)
      (fibAltToAlgFun sX hTop t (m' + 1) xy) 0 (r + 2) h =
      algCechDeRhamDV (K := K) t 0 (r + 1) ((-1 : ℤ) ^ (0 + r) • cechAltToOrd sX hTop t 0 r y0) :=
    KBicomplex.totD_zero_succ (algCechDeRhamBicomplex K (Sec sX ⊤) t) (m' + 1) (r + 1) h _
  have htot := KBicomplex.totD_zero_succ (cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX)
    (basicOpenCover sX hTop t)) m' r ⟨hpr⟩ (fibAltSnd sX hTop t m' xy)
  have hRHS := (fibAltToAlgFun_comm_qsucc_hRHS0 sX hTop t m' 0 r h xy).trans
    (congrArg (fun v => -((-1 : ℤ) ^ (0 + (r + 1)) • cechAltToOrd sX hTop t 0 (r + 1) v)) htot)
  have hdV := cechAltToOrd_dV sX hTop t 0 r y0
  have hmap := map_neg_one_pow_zsmul (algCechDeRhamDV (K := K) t 0 (r + 1)) (0 + r)
    (cechAltToOrd sX hTop t 0 r y0)
  rw [hLHS, hRHS, hmap, hdV]
  exact zsmul_neg_one_pow_neg_succ r _

private lemma fibAltToAlgFun_comm_qsucc_succ (m' p' r : ℕ)
    (h : PLift ((p' + 1) + (r + 2) = (m' + 1) + 1))
    (xy : (KComplex.fib (pullbackAltSingle sX hTop t)).obj (Int.ofNat (m' + 1))) :
    (algCechDeRhamBicomplex K (Sec sX ⊤) t).totD (m' + 1) (fibAltToAlgFun sX hTop t (m' + 1) xy)
        (p' + 1) (r + 2) h =
      fibAltToAlgFun sX hTop t ((m' + 1) + 1)
        ((KComplex.fib (pullbackAltSingle sX hTop t)).d (Int.ofNat (m' + 1)) xy) (p' + 1) (r + 2) h := by
  have hpr : (p' + 1) + (r + 1) = m' + 1 := by have := h.down; omega
  have h1 : p' + (r + 1) = m' := by omega
  have h2 : (p' + 1) + r = m' := by omega
  let y1 := fibAltSnd sX hTop t m' xy p' (r + 1) ⟨h1⟩
  let y2 := fibAltSnd sX hTop t m' xy (p' + 1) r ⟨h2⟩
  let a := (cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).dH p' (r + 1) y1
  let b := (cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).dV (p' + 1) r y2
  have hLHS : (algCechDeRhamBicomplex K (Sec sX ⊤) t).totD (m' + 1)
      (fibAltToAlgFun sX hTop t (m' + 1) xy) (p' + 1) (r + 2) h =
      algCechDeRhamDH (K := K) t p' (r + 2) ((-1 : ℤ) ^ (p' + (r + 1)) • cechAltToOrd sX hTop t p' (r + 1) y1) +
      (-1 : ℤ) ^ (p' + 1) • algCechDeRhamDV (K := K) t (p' + 1) (r + 1)
        ((-1 : ℤ) ^ ((p' + 1) + r) • cechAltToOrd sX hTop t (p' + 1) r y2) :=
    KBicomplex.totD_succ_succ (algCechDeRhamBicomplex K (Sec sX ⊤) t) (m' + 1) p' (r + 1) h _
  have htot : (cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).totD m'
      (fibAltSnd sX hTop t m' xy) (p' + 1) (r + 1) ⟨hpr⟩ =
      a + (-1 : ℤ) ^ (p' + 1) • b :=
    KBicomplex.totD_succ_succ (cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX)
      (basicOpenCover sX hTop t)) m' p' r ⟨hpr⟩ (fibAltSnd sX hTop t m' xy)
  have hRHS := (fibAltToAlgFun_comm_qsucc_hRHS0 sX hTop t m' (p' + 1) r h xy).trans
    (congrArg (fun v => -((-1 : ℤ) ^ ((p' + 1) + (r + 1)) • cechAltToOrd sX hTop t (p' + 1) (r + 1) v)) htot)
  have hadd : cechAltToOrd sX hTop t (p' + 1) (r + 1) (a + (-1 : ℤ) ^ (p' + 1) • b) =
      cechAltToOrd sX hTop t (p' + 1) (r + 1) a +
      (-1 : ℤ) ^ (p' + 1) • cechAltToOrd sX hTop t (p' + 1) (r + 1) b :=
    (map_add (cechAltToOrd sX hTop t (p' + 1) (r + 1)) a _).trans
      (congrArg _ (map_neg_one_pow_zsmul (cechAltToOrd sX hTop t (p' + 1) (r + 1)).toLinearMap (p' + 1) b))
  have hdH := cechAltToOrd_dH sX hTop t p' (r + 1) y1
  have hdV := cechAltToOrd_dV sX hTop t (p' + 1) r y2
  have hmapH := map_neg_one_pow_zsmul (algCechDeRhamDH (K := K) t p' (r + 2)) (p' + (r + 1))
    (cechAltToOrd sX hTop t p' (r + 1) y1)
  have hmapV := map_neg_one_pow_zsmul (algCechDeRhamDV (K := K) t (p' + 1) (r + 1)) ((p' + 1) + r)
    (cechAltToOrd sX hTop t (p' + 1) r y2)
  have hL' := hLHS.trans (congrArg₂ (· + ·) hmapH
    (congrArg (fun v => (-1 : ℤ) ^ (p' + 1) • v) hmapV))
  have hR' := hRHS.trans (congrArg (fun v => -((-1 : ℤ) ^ ((p' + 1) + (r + 1)) • v))
    (hadd.trans (congrArg₂ (· + ·) hdH (congrArg (fun v => (-1 : ℤ) ^ (p' + 1) • v) hdV))))
  exact hL'.trans ((zsmul_neg_one_pow_pair p' r _ _).trans hR'.symm)

private lemma fibAltToAlgFun_comm (m : ℕ)
    (xy : (KComplex.fib (pullbackAltSingle sX hTop t)).obj (Int.ofNat m)) :
    (algCechDeRhamBicomplex K (Sec sX ⊤) t).totD m (fibAltToAlgFun sX hTop t m xy) =
      fibAltToAlgFun sX hTop t (m + 1)
        ((KComplex.fib (pullbackAltSingle sX hTop t)).d (Int.ofNat m) xy) := by
  funext p q h
  cases q with
  | zero =>
    have hp : p = m + 1 := by have := h.down; omega
    subst hp
    let x : (cechAltBicomplex sX (singleOpenCover hTop)).totObj m := xy.1
    change (algCechDeRhamBicomplex K (Sec sX ⊤) t).totD m (fibAltToAlgFun sX hTop t m xy) (m + 1) 0 ⟨add_zero (m + 1)⟩ =
      cechSingleToOrd sX hTop t (m + 1)
        (((cechAltBicomplex sX (singleOpenCover hTop)).totD m x) (m + 1) 0 ⟨add_zero (m + 1)⟩)
    rw [KBicomplex.totD_succ_zero (algCechDeRhamBicomplex K (Sec sX ⊤) t) m m,
        KBicomplex.totD_succ_zero (cechAltBicomplex sX (singleOpenCover hTop)) m m]
    exact (cechSingleToOrd_dH sX hTop t m (x m 0 ⟨add_zero m⟩)).symm
  | succ q' =>
    cases q' with
    | zero =>
      have hp : p = m := by have := h.down; omega
      subst hp
      cases p with
      | zero =>
        have hval0 : fibAltSnd sX hTop t 0
            ((KComplex.fib (pullbackAltSingle sX hTop t)).d (Int.ofNat 0) xy) =
            (pullbackAltSingle sX hTop t).f (Int.ofNat 0) xy.1 := by
          rw [fibAltSnd_d sX hTop t 0 xy]
          have hd0 : (cechAltComplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).dEq
              (sub_add_cancel (Int.ofNat 0) 1) xy.2 = 0 := rfl
          rw [hd0, sub_zero]
        change (algCechDeRhamBicomplex K (Sec sX ⊤) t).totD 0 (fibAltToAlgFun sX hTop t 0 xy) 0 1 ⟨rfl⟩ =
          (-1 : ℤ) ^ (0 + 0) • cechAltToOrd sX hTop t 0 0
            (fibAltSnd sX hTop t 0 ((KComplex.fib (pullbackAltSingle sX hTop t)).d (Int.ofNat 0) xy) 0 0 ⟨rfl⟩)
        rw [hval0, KBicomplex.totD_zero_succ (algCechDeRhamBicomplex K (Sec sX ⊤) t) 0 0]
        change algCechDeRhamDV (K := K) t 0 0 (cechSingleToOrd sX hTop t 0 (xy.1 0 0 ⟨rfl⟩)) =
          (-1 : ℤ) ^ 0 • cechAltToOrd sX hTop t 0 0
            (((pullbackAltSingle sX hTop t).f (Int.ofNat 0) xy.1) 0 0 ⟨rfl⟩)
        rw [pow_zero, one_zsmul]
        exact (cechAltToOrd_pullback_zero sX hTop t 0 xy.1).symm
      | succ m' => exact fibAltToAlgFun_comm_q1_succ sX hTop t m' xy
    | succ r =>
      cases m with
      | zero => have := h.down; omega
      | succ m' =>
        cases p with
        | zero => exact fibAltToAlgFun_comm_qsucc_zero sX hTop t m' r h xy
        | succ p' => exact fibAltToAlgFun_comm_qsucc_succ sX hTop t m' p' r h xy

private lemma fibAltToAlg_comm_negZero
    (xy : (KComplex.fib (pullbackAltSingle sX hTop t)).obj (-1)) :
    (0 : (algCechDeRhamBicomplex K (Sec sX ⊤) t).totObj 0) =
      fibAltToAlgFun sX hTop t 0 ((KComplex.fib (pullbackAltSingle sX hTop t)).d (-1) xy) := by
  have hd1 : (KComplex.fib (pullbackAltSingle sX hTop t)).d (-1) xy = 0 := by
    refine Prod.ext rfl ?_
    have hsubU : Subsingleton ((cechAltComplex ((basicOpenSup sX t).ι ≫ sX)
        (basicOpenCover sX hTop t)).obj (-1 + 1 - 1)) := by
      have hneg : (-1 : ℤ) + 1 - 1 = Int.negSucc 0 := rfl
      rw [hneg]; exact inferInstanceAs (Subsingleton PUnit)
    exact @Subsingleton.elim _ hsubU _ _
  rw [hd1, map_zero]

/-- Degreewise-bijective chain map
`Fib(pullbackAltSingle) → Tot(algCechDeRhamBicomplex K (Sec sX ⊤) t)`
with exact sign twist `(-1)^(p + q')`. -/
def fibAltToAlg :
    KChainMap
      (KComplex.fib (pullbackAltSingle sX hTop t))
      (algCechDeRhamBicomplex K (Sec sX ⊤) t).tot where
  f n := match n with
    | Int.ofNat m => fibAltToAlgFun sX hTop t m
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat m => LinearMap.ext (fibAltToAlgFun_comm sX hTop t m)
    | Int.negSucc 0 => LinearMap.ext (fibAltToAlg_comm_negZero sX hTop t)
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

private lemma neg_one_pow_zsmul_inj {M : Type*} [AddCommGroup M] (k : ℕ) {a b : M}
    (h : (-1 : ℤ) ^ k • a = (-1 : ℤ) ^ k • b) : a = b := by
  rcases neg_one_pow_eq_or ℤ k with h1 | h1
  · rw [h1, one_zsmul, one_zsmul] at h; exact h
  · rw [h1, neg_one_zsmul, neg_one_zsmul] at h; exact neg_injective h

private lemma neg_one_pow_zsmul_invol {M : Type*} [AddCommGroup M] (k : ℕ) (a : M) :
    (-1 : ℤ) ^ k • ((-1 : ℤ) ^ k • a) = a := by
  rcases neg_one_pow_eq_or ℤ k with h1 | h1
  · rw [h1, one_zsmul, one_zsmul]
  · rw [h1, neg_one_zsmul, neg_one_zsmul, neg_neg]

lemma fibAltToAlg_bijective (n : ℤ) :
    Function.Bijective ((fibAltToAlg sX hTop t).f n) := by
  cases n with
  | negSucc k =>
    have hsub1 : Subsingleton ((cechAltComplex sX (singleOpenCover hTop)).obj (Int.negSucc k)) :=
      inferInstanceAs (Subsingleton PUnit)
    have hsub2 : Subsingleton ((cechAltComplex ((basicOpenSup sX t).ι ≫ sX)
        (basicOpenCover sX hTop t)).obj (Int.negSucc k - 1)) := by
      have hneg : Int.negSucc k - 1 = Int.negSucc (k + 1) := by omega
      rw [hneg]; exact inferInstanceAs (Subsingleton PUnit)
    have hsub3 : Subsingleton ((algCechDeRhamBicomplex K (Sec sX ⊤) t).tot.obj (Int.negSucc k)) :=
      inferInstanceAs (Subsingleton PUnit)
    refine ⟨fun _ _ _ => Prod.ext (@Subsingleton.elim _ hsub1 _ _) (@Subsingleton.elim _ hsub2 _ _),
            fun _ => ⟨(PUnit.unit, (cechAltComplex ((basicOpenSup sX t).ι ≫ sX)
                (basicOpenCover sX hTop t)).objEq (show Int.negSucc (k + 1) = Int.negSucc k - 1 by omega) PUnit.unit),
              @Subsingleton.elim _ hsub3 _ _⟩⟩
  | ofNat m =>
    constructor
    · intro xy₁ xy₂ hEq
      refine Prod.ext ?_ ?_
      · funext p q h
        cases q with
        | zero =>
          have hp : p = m := by have := h.down; omega
          subst hp
          have hpt := congrFun (congrFun (congrFun hEq p) 0) ⟨add_zero p⟩
          exact (cechSingleToOrd sX hTop t p).injective hpt
        | succ q' =>
          exact @Subsingleton.elim _
            (cechAltSubmodule_subsingleton_of_ge sX (singleOpenCover hTop).open_ p (q' + 1)
              (Nat.succ_le_succ (Nat.zero_le q'))) _ _
      · cases m with
        | zero =>
          have hsub0 : Subsingleton ((cechAltComplex ((basicOpenSup sX t).ι ≫ sX)
              (basicOpenCover sX hTop t)).obj (Int.ofNat 0 - 1)) := by
            have hneg : Int.ofNat 0 - 1 = Int.negSucc 0 := rfl
            rw [hneg]; exact inferInstanceAs (Subsingleton PUnit)
          exact @Subsingleton.elim _ hsub0 _ _
        | succ m' =>
          apply ((cechAltComplex ((basicOpenSup sX t).ι ≫ sX)
            (basicOpenCover sX hTop t)).objEq (objEq_sub_nat m')).injective
          change fibAltSnd sX hTop t m' xy₁ = fibAltSnd sX hTop t m' xy₂
          funext p q' h
          have hpt := congrFun (congrFun (congrFun hEq p) (q' + 1)) ⟨by have := h.down; omega⟩
          change (-1 : ℤ) ^ (p + q') • cechAltToOrd sX hTop t p q' (fibAltSnd sX hTop t m' xy₁ p q' h) =
            (-1 : ℤ) ^ (p + q') • cechAltToOrd sX hTop t p q' (fibAltSnd sX hTop t m' xy₂ p q' h) at hpt
          exact (cechAltToOrd sX hTop t p q').injective (neg_one_pow_zsmul_inj (p + q') hpt)
    · intro z
      let x : (cechAltBicomplex sX (singleOpenCover hTop)).totObj m := fun p q h =>
        match q, h with
        | 0, h =>
          have hp : p = m := by have := h.down; omega
          hp ▸ (cechSingleToOrd sX hTop t m).symm (z m 0 ⟨add_zero m⟩)
        | _ + 1, _ => 0
      cases m with
      | zero =>
        refine ⟨(x, (cechAltComplex ((basicOpenSup sX t).ι ≫ sX)
          (basicOpenCover sX hTop t)).objEq (show Int.negSucc 0 = Int.ofNat 0 - 1 from rfl) PUnit.unit), ?_⟩
        funext p q h
        have hpq : p + q = 0 := h.down
        have hp : p = 0 := by omega
        have hq : q = 0 := by omega
        subst hp; subst hq
        exact (cechSingleToOrd sX hTop t 0).apply_symm_apply (z 0 0 ⟨rfl⟩)
      | succ m' =>
        let y : (cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).totObj m' := fun p q' h =>
          (-1 : ℤ) ^ (p + q') • (cechAltToOrd sX hTop t p q').symm (z p (q' + 1) ⟨by have := h.down; omega⟩)
        refine ⟨(x, (cechAltComplex ((basicOpenSup sX t).ι ≫ sX)
          (basicOpenCover sX hTop t)).objEq (objEq_sub_nat m').symm y), ?_⟩
        funext p q h
        cases q with
        | zero =>
          have hp : p = m' + 1 := by have := h.down; omega
          subst hp
          exact (cechSingleToOrd sX hTop t (m' + 1)).apply_symm_apply (z (m' + 1) 0 ⟨add_zero (m' + 1)⟩)
        | succ q' =>
          have hy_eq : fibAltSnd sX hTop t m'
              (x, (cechAltComplex ((basicOpenSup sX t).ι ≫ sX)
                (basicOpenCover sX hTop t)).objEq (objEq_sub_nat m').symm y) = y := by
            have hcomp : ∀ (C : KComplex.{0, 0} K) (i j : ℤ) (h1 : i = j) (h2 : j = i) (v : C.obj i),
                C.objEq h2 (C.objEq h1 v) = v := by intro C i j h1 h2 v; subst h1; rfl
            exact hcomp (cechAltComplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t))
              (Int.ofNat m') (Int.ofNat (m' + 1) - 1) (objEq_sub_nat m').symm (objEq_sub_nat m') y
          change (-1 : ℤ) ^ (p + q') • cechAltToOrd sX hTop t p q'
              (fibAltSnd sX hTop t m' (x, (cechAltComplex ((basicOpenSup sX t).ι ≫ sX)
                (basicOpenCover sX hTop t)).objEq (objEq_sub_nat m').symm y) p q' ⟨by have := h.down; omega⟩) =
            z p (q' + 1) h
          rw [hy_eq]
          change (-1 : ℤ) ^ (p + q') • cechAltToOrd sX hTop t p q'
              ((-1 : ℤ) ^ (p + q') • (cechAltToOrd sX hTop t p q').symm (z p (q' + 1) h)) = z p (q' + 1) h
          rw [map_zsmul, neg_one_pow_zsmul_invol]
          exact (cechAltToOrd sX hTop t p q').apply_symm_apply (z p (q' + 1) h)

variable [X.IsSeparated]

/-- The affine mapping-fiber model and the augmented algebraic Čech complex
have canonically isomorphic cohomology. -/
def affineSupportAlgEquiv
    (hX : Nonempty (FinAffineCover X))
    (hOff : Nonempty (FinAffineCover (basicOpenSup sX t).toScheme)) (n : ℤ) :
    H_dR_support (j := (basicOpenSup sX t).ι) (sX := sX) rfl hX hOff n ≃ₗ[K]
      (algCechDeRhamBicomplex K (Sec sX ⊤) t).tot.H n :=
  let eCov := H_dR_support_equiv (j := (basicOpenSup sX t).ι) (sX := sX) rfl hX hOff
    (singleOpenCover hTop) (basicOpenCover sX hTop t) (fun _ ↦ 0)
    (fun _ ↦ le_preimage_top (basicOpenSup sX t).ι _) n
  let hq1 := KComplex.fibMap_isQuasiIso _ _ (pullbackAltSingle_sq sX hTop t)
    (cechAltIncl_isQuasiIso sX (singleOpenCover hTop))
    (cechAltIncl_isQuasiIso ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t))
  let hq2 := KChainMap.isQuasiIso_of_bijective _ (fibAltToAlg_bijective sX hTop t)
  (eCov.symm.trans (hq1.equiv n).symm).trans (hq2.equiv n)

/-- Supported geometric cohomology on an affine chart is the coherent row. -/
def affineSupportRowEquiv {d c : ℕ}
    (b : Module.Basis (Fin d) (Sec sX ⊤) (Ω[Sec sX ⊤⁄K]))
    (t : Fin (c + 1) → Sec sX ⊤) (hreg : IsPermRegular (Sec sX ⊤) t)
    (hX : Nonempty (FinAffineCover X))
    (hOff : Nonempty (FinAffineCover (basicOpenSup sX t).toScheme)) (n : ℤ) :
    H_dR_support (j := (basicOpenSup sX t).ι) (sX := sX) rfl hX hOff n ≃ₗ[K]
      (coherentRowComplex K t).H n :=
  (affineSupportAlgEquiv sX hTop t hX hOff n).trans
    ((coherentRowProjection_isQuasiIso b t hreg).equiv n)

end AffinePurityMain

/-- Affine geometric de Rham cohomology in terms of global differential forms. -/
def affineDeRhamEquiv {K : Type} [Field K] {Z : Scheme} [Z.IsSeparated] [IsAffine Z]
    (sZ : Z ⟶ Spec (CommRingCat.of K)) (hZ : Nonempty (FinAffineCover Z)) (n : ℤ) :
    H_dR sZ hZ n ≃ₗ[K] (deRhamComplex K (Sec sZ ⊤)).H n :=
  (H_dR_equiv sZ hZ hZ.some n).symm.trans
    ((cechDeRhamAug_isQuasiIso sZ hZ.some).equiv n).symm

/-- The local geometric normal Gysin map, with the shifted normal chain map's
normalization. The algebra equivalence identifies the chosen affine closed
subscheme with the quotient by the equations. -/
def localNormalGysin {K : Type} [Field K] [CharZero K]
    {X Z : Scheme} [X.IsSeparated] [Z.IsSeparated] [IsAffine Z]
    (sX : X ⟶ Spec (CommRingCat.of K)) (sZ : Z ⟶ Spec (CommRingCat.of K))
    (hTop : IsAffineOpen (⊤ : X.Opens)) {d c : ℕ}
    (b : Module.Basis (Fin d) (Sec sX ⊤) (Ω[Sec sX ⊤⁄K]))
    (t : Fin (c + 1) → Sec sX ⊤) (hreg : IsPermRegular (Sec sX ⊤) t)
    (eZ : Sec sZ ⊤ ≃ₐ[K] (Sec sX ⊤ ⧸ Ideal.span (Set.range t)))
    (hX : Nonempty (FinAffineCover X))
    (hOff : Nonempty (FinAffineCover (basicOpenSup sX t).toScheme))
    (hZ : Nonempty (FinAffineCover Z)) (q : ℕ) :
    H_dR sZ hZ q →ₗ[K]
      H_dR_support (j := (basicOpenSup sX t).ι) (sX := sX) rfl hX hOff
        ((q : ℤ) + 2 * (c + 1)) :=
  let n := Int.ofNat (2 * (c + 1) + q)
  let F : H_dR sZ hZ q →ₗ[K]
      H_dR_support (j := (basicOpenSup sX t).ι) (sX := sX) rfl hX hOff n :=
    (affineSupportRowEquiv sX hTop b t hreg hX hOff n).symm.toLinearMap.comp
      (((normalRowChainMap t).mapH n).comp
        ((normalSourceH t q).comp
          (((deRhamComplexMap eZ.toAlgHom).mapH q).comp
            (affineDeRhamEquiv sZ hZ q).toLinearMap)))
  have hn : n = (q : ℤ) + 2 * (c + 1) := by
    change ((2 * (c + 1) + q : ℕ) : ℤ) = _
    push_cast
    omega
  hn ▸ F

/-- Naturality of the normal chain map on cohomology, before geometric transport. -/
theorem normalRowChainMap_mapH_natural {K A B : Type} [Field K]
    [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    {r : ℕ} (φ : A →ₐ[K] B) (t : Fin r → A) (n : ℤ) :
    ((coherentRowChainMap φ t).mapH n).comp ((normalRowChainMap t).mapH n) =
      ((normalRowChainMap (φ ∘ t)).mapH n).comp ((normalRowSourceMap φ t).mapH n) := by
  rw [← KChainMap.mapH_comp, ← KChainMap.mapH_comp, normalRowChainMap_natural]

section SignedNormalization

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {r : ℕ}

/-- The signed normal map sends the unit form to the positive ordered normal fraction. -/
theorem signedNormalRowMap_one (t : Fin r → A) :
    signedNormalRowMap t 0 (deRhamOne (K := K)) = genFrac (normalWedge t) t := by
  have hOne : deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range t))) 0
      (deRhamOne (K := K) (A := A)) = deRhamOne := by
    simp only [deRhamOne, deRhamMap_ιMulti]
    congr 1
    funext i
    exact Fin.elim0 i
  change (-1 : ℤ) ^ (r * 0) • normalRowMap t 0 deRhamOne = _
  rw [Nat.mul_zero, pow_zero, one_zsmul, ← hOne, normalRowMap_map, normalLiftMap_one]

/-- The projection formula with the normal chain map's degree-dependent sign. -/
theorem signedNormalRowMap_projection (t : Fin r → A) (q : ℕ) (ω : deRhamModule K A q) :
    signedNormalRowMap t q
      (deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range t))) q ω) =
      (-1 : ℤ) ^ (r * q) • rightWedgeGenFrac t r q
        (normalRowMap t 0 (deRhamOne (K := K))) ω :=
  congrArg (fun x ↦ (-1 : ℤ) ^ (r * q) • x) (normalRowMap_projection t q ω)

end SignedNormalization

end QcrGysinBTCoherentRowGlobal

/-! ## Part 5: Unit normalization and affine-row comparisons -/

namespace QcrGysinBTCoherentRowCompat

open QcrGysinBTCoherentRow QcrGysinBTCoherentRowClose
open QcrGysinBTCoherentRowSeal QcrGysinBTCoherentRowGlobal

section Algebra

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

theorem deRhamMap_one {B : Type} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B) :
    deRhamMap φ 0 (deRhamOne (K := K)) = deRhamOne := by
  simp only [deRhamOne, deRhamMap_ιMulti]
  congr 1
  funext i
  exact Fin.elim0 i

theorem deRhamOne_closed : deRhamDiff K A 0 deRhamOne = 0 := by
  apply Subtype.ext
  simp [deRhamDiff, deRhamOne, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_zero_apply]
  rw [← map_one (algebraMap A (DeRhamAlg K A)), deRhamTotalDiff_algebraMap,
    Derivation.map_one_eq_zero, map_zero]

/-- The cohomology class of the constant unit zero-form. -/
def deRhamOneClass : (deRhamComplex K A).H 0 :=
  (deRhamComplex K A).mkH 0 deRhamOne deRhamOne_closed

theorem deRhamComplexMap_oneClass {B : Type} [CommRing B] [Algebra K B]
    (φ : A →ₐ[K] B) :
    (deRhamComplexMap φ).mapH 0 deRhamOneClass = deRhamOneClass := by
  change (deRhamComplex K B).mkH 0 (deRhamMap φ 0 deRhamOne) _ = _
  congr 1
  exact deRhamMap_one φ

end Algebra

/-- The sign comparing the normal row with the positive mapping-fiber class. -/
def gysinUnit {K : Type} [Field K] (c : ℕ) : Kˣ :=
  (-1) ^ (2 * c + 1)

@[simp] theorem gysinUnit_eq_neg_one {K : Type} [Field K] (c : ℕ) :
    gysinUnit (K := K) c = -1 := by
  simp [gysinUnit, pow_add, pow_mul]

private def degreeCast (S : ℤ → Type) {n m : ℤ} (h : n = m) (x : S n) : S m :=
  h ▸ x

theorem equiv_degree_transport
    {K : Type} [Field K] (R : KComplex K) {S : ℤ → Type}
    [∀ n, AddCommGroup (S n)] [∀ n, Module K (S n)]
    (e : ∀ n, S n ≃ₗ[K] R.H n) {n m : ℤ} (h : n = m) (x : S n) :
    e m (h ▸ x) = R.H_equiv h (e n x) := by
  subst m
  rfl

/-- Naturality of the quotient cohomology's inclusion in the shifted normal source. -/
theorem normalSourceH_natural
    {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    {r : ℕ} (φ : A →ₐ[K] B) (t : Fin r → A) (q : ℕ) :
    ((normalRowSourceMap φ t).mapH (Int.ofNat (2 * r + q))).comp (normalSourceH t q) =
      (normalSourceH (φ ∘ t) q).comp ((deRhamComplexMap (quotientMap φ t)).mapH q) := by
  apply LinearMap.ext
  intro α
  induction α using Submodule.Quotient.induction_on with
  | H η =>
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    let n := Int.ofNat (2 * r + q)
    have h : Int.ofNat (r + q) = n - r := by
      change ((r + q : ℕ) : ℤ) = ((2 * r + q : ℕ) : ℤ) - r
      push_cast
      omega
    change (quotientDeRhamRowMap φ t).totMap.f (n - r)
        ((quotientDeRhamRow t).tot.objEq h (rowFormSlot t q η.val)) =
      (quotientDeRhamRow (φ ∘ t)).tot.objEq h
        (rowFormSlot (φ ∘ t) q (deRhamMap (quotientMap φ t) q η.val))
    rw [KComplex.chainMap_objEq]
    apply congrArg ((quotientDeRhamRow (φ ∘ t)).tot.objEq h)
    funext p k hpk e
    have hp : p = q := by have := hpk.down; have := e.down; omega
    subst p
    rfl

/-- The normal map on quotient de Rham cohomology, before geometric transport. -/
def normalGysinH
    {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {r : ℕ} (t : Fin r → A) (q : ℕ) :
    (deRhamComplex K (A ⧸ Ideal.span (Set.range t))).H q →ₗ[K]
      (coherentRowComplex K t).H (Int.ofNat (2 * r + q)) :=
  ((normalRowChainMap t).mapH (Int.ofNat (2 * r + q))).comp (normalSourceH t q)

/-- The complete algebraic normal map is natural on cohomology. -/
theorem normalGysinH_natural
    {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    {r : ℕ} (φ : A →ₐ[K] B) (t : Fin r → A) (q : ℕ) :
    ((coherentRowChainMap φ t).mapH (Int.ofNat (2 * r + q))).comp (normalGysinH t q) =
      (normalGysinH (φ ∘ t) q).comp ((deRhamComplexMap (quotientMap φ t)).mapH q) := by
  unfold normalGysinH
  rw [← LinearMap.comp_assoc, normalRowChainMap_mapH_natural, LinearMap.comp_assoc,
    normalSourceH_natural, ← LinearMap.comp_assoc]

private theorem equiv_H_transport
    {K U : Type} [Field K] [AddCommGroup U] [Module K U]
    (R : KComplex K) {S : ℤ → Type}
    [∀ n, AddCommGroup (S n)] [∀ n, Module K (S n)]
    (e : ∀ n, S n ≃ₗ[K] R.H n) {n m : ℤ} (h : n = m)
    (F : U →ₗ[K] R.H n) (α : U) :
    e m ((h ▸ ((e n).symm.toLinearMap.comp F)) α) = R.H_equiv h (F α) := by
  subst m
  exact (e n).apply_symm_apply _

/-- The defining geometric map, computed in the affine coherent-row model. -/
theorem localNormalGysin_row
    {K : Type} [Field K] [CharZero K]
    {X Z : Scheme} [X.IsSeparated] [Z.IsSeparated] [IsAffine Z]
    (sX : X ⟶ Spec (CommRingCat.of K)) (sZ : Z ⟶ Spec (CommRingCat.of K))
    (hTop : IsAffineOpen (⊤ : X.Opens)) {d c : ℕ}
    (b : Module.Basis (Fin d) (Sec sX ⊤) (Ω[Sec sX ⊤⁄K]))
    (t : Fin (c + 1) → Sec sX ⊤) (hreg : IsPermRegular (Sec sX ⊤) t)
    (eZ : Sec sZ ⊤ ≃ₐ[K] (Sec sX ⊤ ⧸ Ideal.span (Set.range t)))
    (hX : Nonempty (FinAffineCover X))
    (hOff : Nonempty (FinAffineCover (basicOpenSup sX t).toScheme))
    (hZ : Nonempty (FinAffineCover Z)) (q : ℕ) (α : H_dR sZ hZ q) :
    affineSupportRowEquiv sX hTop b t hreg hX hOff ((q : ℤ) + 2 * (c + 1))
        (localNormalGysin sX sZ hTop b t hreg eZ hX hOff hZ q α) =
      (coherentRowComplex K t).H_equiv
        (by change ((2 * (c + 1) + q : ℕ) : ℤ) = _; push_cast; omega)
        (normalGysinH t q
          ((deRhamComplexMap eZ.toAlgHom).mapH q (affineDeRhamEquiv sZ hZ q α))) := by
  unfold localNormalGysin
  dsimp only
  apply equiv_H_transport

/-- The matrix numerator formula with the degree sign used by the chain map. -/
theorem signedNormalRowMap_of_matrix
    {K A : Type} [Field K] [CommRing A] [Algebra K A] {r : ℕ}
    (M : Matrix (Fin r) (Fin r) A) (hM : IsUnit M.det)
    (t : Fin r → A) (q : ℕ) (ω : deRhamModule K A q) :
    signedNormalRowMap (M.mulVec t) q
      (deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range (M.mulVec t)))) q ω) =
      (-1 : ℤ) ^ (r * q) •
        genFrac (M.det • deRhamWedge K A r q (normalWedge t) ω) (M.mulVec t) := by
  change (-1 : ℤ) ^ (r * q) • normalRowMap (M.mulVec t) q _ = _
  rw [normalRowMap_of_matrix M hM]

private theorem shift_objEq {K : Type} [CommRing K] (C : KComplex K)
    (r : ℕ) {a b d : ℤ} (h : a = b) (h' : b + r = d)
    (x : C.obj (a + r)) :
    C.objEq h' ((QcrGysinBTHodge.shiftComplex C r).objEq h x) =
      C.objEq (by omega : a + r = d) x := by
  subst b
  rfl

private theorem tot_objEq {K : Type} [CommRing K] (B : KBicomplex K)
    {a b : ℕ} (h : a = b) (x : B.totObj a) :
    (show B.totObj b from B.tot.objEq (congrArg Int.ofNat h) x) =
      fun p q hpq ↦ x p q ⟨hpq.down.trans h.symm⟩ := by
  subst b
  rfl

section NormalEvaluation

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {r : ℕ}

theorem normalRowChainMap_slot (t : Fin r → A) (q : ℕ)
    (η : deRhamModule K (A ⧸ Ideal.span (Set.range t)) q) :
    (normalRowChainMap t).f (Int.ofNat (2 * r + q))
        ((quotientDeRhamRow t).tot.objEq
          (by change ((r + q : ℕ) : ℤ) = ((2 * r + q : ℕ) : ℤ) - r; push_cast; omega)
          (rowFormSlot t q η)) (r + q) r ⟨by omega⟩ ⟨rfl⟩ =
      signedNormalRowMap t q η := by
  change ((coherentRowComplex K t).objEq
    (by omega : (Int.ofNat (2 * r + q) - r) + r = Int.ofNat (2 * r + q))
    ((_ : KChainMap (quotientDeRhamRow t).tot
      (QcrGysinBTHodge.shiftComplex (coherentRowComplex K t) r)).f
      (Int.ofNat (2 * r + q) - r)
      ((quotientDeRhamRow t).tot.objEq _ (rowFormSlot t q η))))
        (r + q) r ⟨by omega⟩ ⟨rfl⟩ = _
  rw [KComplex.chainMap_objEq]
  erw [shift_objEq]
  change ((coherentRowBicomplex (K := K) t).tot.objEq
    (congrArg Int.ofNat (by omega : (r + q) + r = 2 * r + q))
    (QcrGysinBTHodge.shiftRowInclFun (coherentRowBicomplex (K := K) t) r (r + q)
      (fun p k h e ↦ signedNormalRowMap t p (rowFormSlot t q η p k h e))))
      (r + q) r ⟨by omega⟩ ⟨rfl⟩ = _
  refine (congrArg (fun x : (coherentRowBicomplex (K := K) t).totObj (2 * r + q) ↦
    x (r + q) r ⟨by omega⟩ ⟨rfl⟩)
      (tot_objEq (coherentRowBicomplex (K := K) t) (by omega) _)).trans ?_
  exact congrArg (fun x ↦ x ⟨rfl⟩)
    (QcrGysinBTHodge.shiftRowInclFun_add (coherentRowBicomplex (K := K) t)
      r (r + q) _ q r ⟨by omega⟩)

theorem coherentRow_slot_injective (t : Fin r → A) (p n : ℕ)
    (hn : p + r = n) :
    Function.Injective (fun x : (coherentRowComplex K t).obj (Int.ofNat n) ↦
      x p r ⟨hn⟩ ⟨rfl⟩) := by
  intro x y hxy
  funext a k h e
  have hk : k = r := e.down
  subst k
  have ha : a = p := by have := h.down; omega
  subst a
  exact hxy

end NormalEvaluation

theorem incl_totSingle {K : Type} [Field K] [CharZero K]
    {X : Scheme} (s : X ⟶ Spec (CommRingCat.of K)) (V : FinAffineCover X)
    (p q : ℕ) (θ : cechAltSubmodule s V.open_ p q) :
    (cechAltIncl s V).f (Int.ofNat (p + q)) ((cechAltBicomplex s V).totSingle rfl θ) =
      (cechDeRhamBicomplex s V).totSingle rfl θ.val := by
  funext a b h
  change (((cechAltBicomplex s V).totSingle rfl θ) a b h).val = _
  by_cases ha : a = p
  · subst a
    by_cases hb : b = q
    · subst b
      simp [KBicomplex.totSingle]
    · simp [KBicomplex.totSingle, hb]; rfl
  · simp [KBicomplex.totSingle, ha]; rfl

theorem equiv_cancel {K A B C D E : Type} [CommRing K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D]
    [AddCommGroup E] [Module K E]
    (e₁ : A ≃ₗ[K] B) (e₂ : C ≃ₗ[K] A) (e₃ : C ≃ₗ[K] D) (e₄ : D ≃ₗ[K] E)
    (x : C) : e₄ (e₃ ((e₁.symm.trans e₂.symm) (e₁ (e₂ x)))) = e₄ (e₃ x) := by
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

section AffineEvaluation

variable {K : Type} [Field K] [CharZero K]
variable {X : Scheme} [X.IsSeparated]
variable (sX : X ⟶ Spec (CommRingCat.of K)) (hTop : IsAffineOpen (⊤ : X.Opens))
variable {c : ℕ} (t : Fin (c + 1) → Sec sX ⊤)

omit [X.IsSeparated] in
def affineAltSupportIncl :=
  KComplex.fibMap (cechAltIncl sX (singleOpenCover hTop))
    (cechAltIncl ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t))
    (pullbackAltSingle_sq sX hTop t)

omit [X.IsSeparated] in
def altPair (p q n : ℕ) (hn : p + q + 1 = n)
    (θ : cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t).open_ p q) :
    (KComplex.fib (pullbackAltSingle sX hTop t)).obj (Int.ofNat n) :=
  (0, (cechAltComplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).objEq
    (show Int.ofNat (p + q) = Int.ofNat n - 1 by
      change ((p + q : ℕ) : ℤ) = (n : ℤ) - 1; push_cast; omega)
    ((cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).totSingle rfl θ))

omit [X.IsSeparated] in
theorem altPair_slot (p q n : ℕ) (hn : p + q + 1 = n)
    (θ : cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t).open_ p q) :
    (fibAltToAlg sX hTop t).f (Int.ofNat n) (altPair sX hTop t p q n hn θ)
      p (q + 1) ⟨by omega⟩ = (-1 : ℤ) ^ (p + q) • cechAltToOrd sX hTop t p q θ := by
  subst n
  have hs : fibAltSnd sX hTop t (p + q) (altPair sX hTop t p q (p + q + 1) rfl θ) =
      (cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).totSingle rfl θ := by
    change (cechAltComplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).objEq _
      ((cechAltComplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).objEq _ _) = _
    erw [KComplex.objEq_objEq_apply]
    rfl
  change (-1 : ℤ) ^ (p + q) • cechAltToOrd sX hTop t p q
    (fibAltSnd sX hTop t (p + q) (altPair sX hTop t p q (p + q + 1) rfl θ) p q ⟨rfl⟩) = _
  rw [hs]
  exact congrArg (fun x ↦ (-1 : ℤ) ^ (p + q) • cechAltToOrd sX hTop t p q x)
    (KBicomplex.totSingle_self
      (cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t))
      (n := p + q) (p₀ := p) (q₀ := q) rfl θ)

omit [X.IsSeparated] in
private theorem altPair_closed (p q n : ℕ) (hn : p + q + 1 = n)
    (θ : cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t).open_ p q)
    (hH : (cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).dH p q θ = 0)
    (hV : (cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).dV p q θ = 0) :
    (KComplex.fib (pullbackAltSingle sX hTop t)).d (Int.ofNat n)
      (altPair sX hTop t p q n hn θ) = 0 := by
  apply KComplex.fib_zero_closed
  apply KComplex.objEq_closed
  exact (cechAltBicomplex ((basicOpenSup sX t).ι ≫ sX)
    (basicOpenCover sX hTop t)).totSingle_closed rfl θ hH hV

omit [X.IsSeparated] in
private theorem altPair_incl (p q n : ℕ) (hn : p + q + 1 = n)
    (θ : cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t).open_ p q) :
    (affineAltSupportIncl sX hTop t).f (Int.ofNat n) (altPair sX hTop t p q n hn θ) =
      (0, (cechDeRhamComplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).objEq
        (show Int.ofNat (p + q) = Int.ofNat n - 1 by
          change ((p + q : ℕ) : ℤ) = (n : ℤ) - 1; push_cast; omega)
        ((cechDeRhamBicomplex ((basicOpenSup sX t).ι ≫ sX)
          (basicOpenCover sX hTop t)).totSingle rfl θ.val)) := by
  apply Prod.ext
  · change (cechAltIncl sX (singleOpenCover hTop)).f (Int.ofNat n) 0 = 0
    exact map_zero _
  · change (cechAltIncl ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).f _
      ((cechAltComplex ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)).objEq _ _) = _
    erw [KComplex.chainMap_objEq]
    apply congrArg ((cechDeRhamComplex ((basicOpenSup sX t).ι ≫ sX)
      (basicOpenCover sX hTop t)).objEq
        (show Int.ofNat (p + q) = Int.ofNat n - 1 by
          change ((p + q : ℕ) : ℤ) = (n : ℤ) - 1; push_cast; omega))
    exact incl_totSingle _ _ p q θ

omit [X.IsSeparated] in
private def altPairClass (p q n : ℕ) (hn : p + q + 1 = n)
    (θ : ClosedCech ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t) p q)
    (hAlt : IsAltCech ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t).open_ θ.val) :
    (KComplex.fib (pullbackAltSingle sX hTop t)).H (Int.ofNat n) :=
  (KComplex.fib (pullbackAltSingle sX hTop t)).mkH _
    (altPair sX hTop t p q n hn ⟨θ.val, hAlt⟩)
    (altPair_closed sX hTop t p q n hn ⟨θ.val, hAlt⟩
      (Subtype.ext θ.deRham_closed) (Subtype.ext θ.cech_closed))

private theorem toSupportClass_alt
    (hX : Nonempty (FinAffineCover X))
    (hOff : Nonempty (FinAffineCover (basicOpenSup sX t).toScheme))
    (p q n : ℕ) (hn : p + q + 1 = n)
    (θ : ClosedCech ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t) p q)
    (hAlt : IsAltCech ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t).open_ θ.val) :
    θ.toSupportClass (j := (basicOpenSup sX t).ι) (sX := sX) rfl hX hOff
      (singleOpenCover hTop) (basicOpenCover sX hTop t) (fun _ ↦ 0)
      (fun _ ↦ le_preimage_top (basicOpenSup sX t).ι _)
      (show Int.ofNat (p + q) = Int.ofNat n - 1 by
        change ((p + q : ℕ) : ℤ) = (n : ℤ) - 1; push_cast; omega) =
    H_dR_support_equiv (j := (basicOpenSup sX t).ι) (sX := sX) rfl hX hOff
      (singleOpenCover hTop) (basicOpenCover sX hTop t) (fun _ ↦ 0)
      (fun _ ↦ le_preimage_top (basicOpenSup sX t).ι _) (Int.ofNat n)
      ((affineAltSupportIncl sX hTop t).mapH (Int.ofNat n)
        (altPairClass sX hTop t p q n hn θ hAlt)) := by
  refine (θ.toSupportClass_eq (j := (basicOpenSup sX t).ι) (sX := sX) rfl hX hOff
    (singleOpenCover hTop) (basicOpenCover sX hTop t) (fun _ ↦ 0)
    (fun _ ↦ le_preimage_top (basicOpenSup sX t).ι _) _).trans ?_
  apply congrArg (H_dR_support_equiv (j := (basicOpenSup sX t).ι) (sX := sX) rfl hX hOff
    (singleOpenCover hTop) (basicOpenCover sX hTop t) (fun _ ↦ 0)
    (fun _ ↦ le_preimage_top (basicOpenSup sX t).ι _) (Int.ofNat n))
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  exact (altPair_incl sX hTop t p q n hn ⟨θ.val, hAlt⟩).symm

omit [X.IsSeparated] in
def logAlt :
    cechAltSubmodule ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t).open_ (c + 1) c :=
  ⟨(localRegularImmersionCech sX hTop t).val,
    logarithmicCech_isAlt ((basicOpenSup sX t).ι ≫ sX)
      (basicOpenCover sX hTop t) (principalComplementGenerators sX t)
      (principalComplementGenerators_isUnit sX hTop t) c⟩

omit [X.IsSeparated] in
def logLocalizationMap :
    Sec ((basicOpenSup sX t).ι ≫ sX)
      ((basicOpenCover sX hTop t).inter (ordRefl (c + 1))) →ₐ[K] LocFull (Sec sX ⊤) t :=
  (locSubMapK t (Finset.subset_univ (ordFinset (ordRefl (c + 1))))).comp
    (locSubToCovU sX hTop t (ordRefl (c + 1))).symm.toAlgHom

omit [X.IsSeparated] in
def localizedLogUnits : Fin (c + 1) → (LocFull (Sec sX ⊤) t)ˣ :=
  fun i ↦ Units.map (logLocalizationMap sX hTop t).toMonoidHom
    (logarithmicCechUnit ((basicOpenSup sX t).ι ≫ sX) (basicOpenCover sX hTop t)
      (principalComplementGenerators sX t) (principalComplementGenerators_isUnit sX hTop t)
      (ordRefl (c + 1)) i)

omit [X.IsSeparated] [CharZero K] in
theorem localizedLogUnits_val (i : Fin (c + 1)) :
    (localizedLogUnits sX hTop t i : LocFull (Sec sX ⊤) t) =
      algebraMap (Sec sX ⊤) (LocFull (Sec sX ⊤) t) (t i) := by
  let α := ordRefl (c + 1)
  change locSubMap t (Finset.subset_univ (ordFinset α))
    ((locSubToCovU sX hTop t α).symm
      (↑(logarithmicCechUnit ((basicOpenSup sX t).ι ≫ sX)
        (basicOpenCover sX hTop t) (principalComplementGenerators sX t)
        (principalComplementGenerators_isUnit sX hTop t) α i) :
        Sec ((basicOpenSup sX t).ι ≫ sX) ((basicOpenCover sX hTop t).inter α))) = _
  rw [logarithmicCechUnit_val]
  have hval : secRes ((basicOpenSup sX t).ι ≫ sX)
      (le_top : (basicOpenCover sX hTop t).inter α ≤ ⊤)
        (principalComplementGenerators sX t i) =
      secPullback (f := (basicOpenSup sX t).ι) (sY := sX) rfl
        (le_preimage_top (basicOpenSup sX t).ι
          ((basicOpenCover sX hTop t).inter α)) (t i) := by
    change (((basicOpenSup sX t).ι.appLE ⊤ ⊤ _ ≫
      (basicOpenSup sX t).toScheme.presheaf.map (homOfLE _).op).hom (t i)) = _
    rw [Scheme.Hom.appLE_map]
    rfl
  erw [hval, ← locSubToCovU_algebraMap sX hTop t α (t i), AlgEquiv.symm_apply_apply]
  exact locSubMap_algebraMap t _ _

omit [X.IsSeparated] in
private theorem topRowProjection_logarithmic :
    topRowProjection t (c + 1) (cechAltToOrd sX hTop t (c + 1) c (logAlt sX hTop t)) =
      genFrac (normalWedge t) t := by
  have h1 : deRhamWedge K (LocFull (Sec sX ⊤) t) (c + 1) 0
      (regularImmersionTheta (K := K) (localizedLogUnits sX hTop t))
      (deRhamMap (IsScalarTower.toAlgHom K (Sec sX ⊤) (LocFull (Sec sX ⊤) t)) 0
        (deRhamOne (K := K))) =
      regularImmersionTheta (K := K) (localizedLogUnits sX hTop t) := by
    apply Subtype.ext
    rw [deRhamMap_one]
    simp only [deRhamWedge_coe, deRhamOne, exteriorPower.ιMulti_apply_coe,
      ExteriorAlgebra.ιMulti_zero_apply, mul_one]
  have h2 : deRhamWedge K (Sec sX ⊤) (c + 1) 0 (normalWedge t) (deRhamOne (K := K)) =
      normalWedge t := by
    apply Subtype.ext
    simp only [deRhamWedge_coe, deRhamOne, exteriorPower.ιMulti_apply_coe,
      ExteriorAlgebra.ιMulti_zero_apply, mul_one]
  change coherentQuotient t (c + 1)
    (deRhamMap (locSubMapK t (Finset.subset_univ (ordFinset (ordRefl (c + 1)))))
      (c + 1) (deRhamMap (locSubToCovU sX hTop t (ordRefl (c + 1))).symm.toAlgHom
        (c + 1) (regularImmersionTheta (logarithmicCechUnit ((basicOpenSup sX t).ι ≫ sX)
          (basicOpenCover sX hTop t) (principalComplementGenerators sX t)
          (principalComplementGenerators_isUnit sX hTop t) (ordRefl (c + 1)))))) = _
  rw [← deRhamMap_comp_apply]
  change coherentQuotient t (c + 1)
    (deRhamMap (logLocalizationMap sX hTop t) (c + 1) _) = _
  erw [regularImmersionTheta_map, ← h1]
  rw [coherentQuotient_theta_wedge t (localizedLogUnits sX hTop t)
    (localizedLogUnits_val sX hTop t) 0 (deRhamOne (K := K)), h2]

omit [X.IsSeparated] in
private theorem normal_one_cochain :
    ((coherentRowProjection t).comp (fibAltToAlg sX hTop t)).f (Int.ofNat (2 * (c + 1)))
      (altPair sX hTop t (c + 1) c (2 * (c + 1)) (by omega) (logAlt sX hTop t)) =
    -(normalRowChainMap t).f (Int.ofNat (2 * (c + 1)))
      ((quotientDeRhamRow t).tot.objEq
        (show Int.ofNat ((c + 1) + 0) = Int.ofNat (2 * (c + 1)) - (c + 1) by
          change (((c + 1) + 0 : ℕ) : ℤ) = ((2 * (c + 1) : ℕ) : ℤ) - (c + 1)
          push_cast
          omega)
        (rowFormSlot t 0 deRhamOne)) := by
  apply coherentRow_slot_injective t (c + 1) (2 * (c + 1)) (by omega)
  change topRowProjection t (c + 1)
    ((fibAltToAlg sX hTop t).f (Int.ofNat (2 * (c + 1)))
      (altPair sX hTop t (c + 1) c (2 * (c + 1)) (by omega) (logAlt sX hTop t))
      (c + 1) (c + 1) ⟨by omega⟩) =
    -((normalRowChainMap t).f (Int.ofNat (2 * (c + 1)))
      ((quotientDeRhamRow t).tot.objEq _ (rowFormSlot t 0 deRhamOne)))
      (c + 1) (c + 1) ⟨by omega⟩ ⟨rfl⟩
  refine Eq.trans ?_ (congrArg Neg.neg
    ((normalRowChainMap_slot t 0 deRhamOne).trans (signedNormalRowMap_one t))).symm
  calc
    _ = topRowProjection t (c + 1)
        ((-1 : ℤ) ^ (c + 1 + c) • cechAltToOrd sX hTop t (c + 1) c (logAlt sX hTop t)) :=
      congrArg (topRowProjection t (c + 1))
        (altPair_slot sX hTop t (c + 1) c (2 * (c + 1)) (by omega) (logAlt sX hTop t))
    _ = _ := by
      rw [map_zsmul]
      refine (congrArg (fun x ↦ (-1 : ℤ) ^ (c + 1 + c) • x)
        (topRowProjection_logarithmic sX hTop t)).trans ?_
      have hs : (-1 : ℤ) ^ (c + 1 + c) = -1 := by
        rw [show c + 1 + c = 2 * c + 1 by omega, pow_add, pow_mul]
        norm_num
      rw [hs, neg_one_zsmul]

theorem affineSupportRowEquiv_alt {d : ℕ}
    (b : Module.Basis (Fin d) (Sec sX ⊤) (Ω[Sec sX ⊤⁄K]))
    (hreg : IsPermRegular (Sec sX ⊤) t)
    (hX : Nonempty (FinAffineCover X))
    (hOff : Nonempty (FinAffineCover (basicOpenSup sX t).toScheme)) (n : ℤ)
    (α : (KComplex.fib (pullbackAltSingle sX hTop t)).H n) :
    affineSupportRowEquiv sX hTop b t hreg hX hOff n
      (H_dR_support_equiv (j := (basicOpenSup sX t).ι) (sX := sX) rfl hX hOff (singleOpenCover hTop)
        (basicOpenCover sX hTop t) (fun _ ↦ 0)
        (fun _ ↦ le_preimage_top (basicOpenSup sX t).ι _) n
        ((affineAltSupportIncl sX hTop t).mapH n α)) =
      (coherentRowProjection t).mapH n ((fibAltToAlg sX hTop t).mapH n α) := by
  unfold affineSupportRowEquiv affineSupportAlgEquiv
  dsimp only [LinearEquiv.trans_apply]
  exact equiv_cancel _ _ _ _ α

private theorem affineSupportRowEquiv_unit_nat {d : ℕ}
    (b : Module.Basis (Fin d) (Sec sX ⊤) (Ω[Sec sX ⊤⁄K]))
    (hreg : IsPermRegular (Sec sX ⊤) t)
    (hX : Nonempty (FinAffineCover X))
    (hOff : Nonempty (FinAffineCover (basicOpenSup sX t).toScheme)) :
    affineSupportRowEquiv sX hTop b t hreg hX hOff (Int.ofNat (2 * (c + 1)))
      ((localRegularImmersionCech sX hTop t).toSupportClass
        (j := (basicOpenSup sX t).ι) (sX := sX) rfl hX hOff
        (singleOpenCover hTop) (basicOpenCover sX hTop t) (fun _ ↦ 0)
        (fun _ ↦ le_preimage_top (basicOpenSup sX t).ι _)
        (show Int.ofNat (c + 1 + c) = Int.ofNat (2 * (c + 1)) - 1 by
          change ((c + 1 + c : ℕ) : ℤ) = ((2 * (c + 1) : ℕ) : ℤ) - 1
          push_cast
          omega)) = -normalGysinH t 0 deRhamOneClass := by
  let θ := localRegularImmersionCech sX hTop t
  have hAlt := (logAlt sX hTop t).property
  refine (congrArg (affineSupportRowEquiv sX hTop b t hreg hX hOff
    (Int.ofNat (2 * (c + 1))))
    (toSupportClass_alt sX hTop t hX hOff (c + 1) c (2 * (c + 1))
      (by omega) θ hAlt)).trans ?_
  refine (affineSupportRowEquiv_alt sX hTop t b hreg hX hOff _
    (altPairClass sX hTop t (c + 1) c (2 * (c + 1)) (by omega) θ hAlt)).trans ?_
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  exact normal_one_cochain sX hTop t

private theorem localCech_support_transport
    (hX : Nonempty (FinAffineCover X))
    (hOff : Nonempty (FinAffineCover (basicOpenSup sX t).toScheme))
    {a b : ℤ} (h : a = b)
    (ha : Int.ofNat (c + 1 + c) = a - 1)
    (hb : Int.ofNat (c + 1 + c) = b - 1) :
    (h ▸ (localRegularImmersionCech sX hTop t).toSupportClass
      (j := (basicOpenSup sX t).ι) (sX := sX) rfl hX hOff
      (singleOpenCover hTop) (basicOpenCover sX hTop t) (fun _ ↦ 0)
      (fun _ ↦ le_preimage_top (basicOpenSup sX t).ι _) ha) =
    (localRegularImmersionCech sX hTop t).toSupportClass
      (j := (basicOpenSup sX t).ι) (sX := sX) rfl hX hOff
      (singleOpenCover hTop) (basicOpenCover sX hTop t) (fun _ ↦ 0)
      (fun _ ↦ le_preimage_top (basicOpenSup sX t).ι _) hb := by
  subst b
  rfl

end AffineEvaluation

/-- The normal Gysin unit is the negative positive-connecting fundamental class.
The explicit transport accounts for `0 + 2(c+1)` in `localNormalGysin`'s degree. -/
theorem localNormalGysin_one
    {K : Type} [Field K] [CharZero K]
    {X Z : Scheme} [X.IsSeparated] [Z.IsSeparated] [IsAffine Z]
    (sX : X ⟶ Spec (CommRingCat.of K)) (sZ : Z ⟶ Spec (CommRingCat.of K))
    (hTop : IsAffineOpen (⊤ : X.Opens)) {d c : ℕ}
    (b : Module.Basis (Fin d) (Sec sX ⊤) (Ω[Sec sX ⊤⁄K]))
    (t : Fin (c + 1) → Sec sX ⊤) (hreg : IsPermRegular (Sec sX ⊤) t)
    (eZ : Sec sZ ⊤ ≃ₐ[K] (Sec sX ⊤ ⧸ Ideal.span (Set.range t)))
    (hX : Nonempty (FinAffineCover X))
    (hOff : Nonempty (FinAffineCover (basicOpenSup sX t).toScheme))
    (hZ : Nonempty (FinAffineCover Z)) :
    localNormalGysin sX sZ hTop b t hreg eZ hX hOff hZ 0
        ((affineDeRhamEquiv sZ hZ 0).symm deRhamOneClass) =
      (gysinUnit (K := K) c : K) • ((zero_add (2 * (c + 1 : ℤ))).symm ▸
        localRegularImmersionClass sX hTop t hX hOff) := by
  let n := Int.ofNat (2 * (c + 1))
  let m := (0 : ℤ) + 2 * (c + 1)
  let S := fun k ↦ H_dR_support (j := (basicOpenSup sX t).ι) (sX := sX) rfl hX hOff k
  have hn : n = m := by dsimp [n, m]; omega
  have ha : Int.ofNat (c + 1 + c) = n - 1 := by dsimp [n]; omega
  have hb : Int.ofNat (c + 1 + c) = m - 1 := by dsimp [m]; omega
  let a := (localRegularImmersionCech sX hTop t).toSupportClass
    (j := (basicOpenSup sX t).ι) (sX := sX) rfl hX hOff
    (singleOpenCover hTop) (basicOpenCover sX hTop t) (fun _ ↦ 0)
    (fun _ ↦ le_preimage_top (basicOpenSup sX t).ι _) ha
  have ht : degreeCast S (zero_add (2 * (c + 1 : ℤ))).symm
      (localRegularImmersionClass sX hTop t hX hOff) = degreeCast S hn a :=
    (localCech_support_transport sX hTop t hX hOff _ _ hb).trans
      (localCech_support_transport sX hTop t hX hOff hn ha hb).symm
  have hrow : affineSupportRowEquiv sX hTop b t hreg hX hOff m
      (degreeCast S (zero_add (2 * (c + 1 : ℤ))).symm
        (localRegularImmersionClass sX hTop t hX hOff)) =
      -(coherentRowComplex K t).H_equiv hn (normalGysinH t 0 deRhamOneClass) := by
    refine (congrArg (affineSupportRowEquiv sX hTop b t hreg hX hOff m) ht).trans ?_
    refine (equiv_degree_transport (coherentRowComplex K t)
      (affineSupportRowEquiv sX hTop b t hreg hX hOff) hn a).trans ?_
    exact (congrArg ((coherentRowComplex K t).H_equiv hn)
      (affineSupportRowEquiv_unit_nat sX hTop t b hreg hX hOff)).trans (map_neg _ _)
  apply (affineSupportRowEquiv sX hTop b t hreg hX hOff m).injective
  calc
    _ = (coherentRowComplex K t).H_equiv hn (normalGysinH t 0 deRhamOneClass) := by
      refine (localNormalGysin_row sX sZ hTop b t hreg eZ hX hOff hZ 0
        ((affineDeRhamEquiv sZ hZ 0).symm deRhamOneClass)).trans ?_
      apply congrArg ((coherentRowComplex K t).H_equiv hn)
      apply congrArg (normalGysinH t 0)
      exact (congrArg ((deRhamComplexMap eZ.toAlgHom).mapH 0)
        ((affineDeRhamEquiv sZ hZ 0).apply_symm_apply deRhamOneClass)).trans
        (deRhamComplexMap_oneClass eZ.toAlgHom)
    _ = affineSupportRowEquiv sX hTop b t hreg hX hOff m
        ((gysinUnit (K := K) c : K) • degreeCast S (zero_add (2 * (c + 1 : ℤ))).symm
          (localRegularImmersionClass sX hTop t hX hOff)) := by
      rw [map_smul, hrow]
      simp

end QcrGysinBTCoherentRowCompat

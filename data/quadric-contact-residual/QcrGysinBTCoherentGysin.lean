import Proposal.QcrGysinBTMonicFractions
import Proposal.QcrGysinBTProductEval
import Mathlib.Algebra.Module.Torsion.Basic

/-!
# QcrGysinBTCoherentGysin

Consolidated module combining: `QcrGysinBTCoherentGysin`, `QcrGysinBTCoherentGysinClose`.
-/

set_option autoImplicit false

section

/-!
# Local coherent four-normal fractions and logarithmic projections

The ordered normal numerator retains all absolute differential terms. The fraction
map kills the ideal and conormal relations and descends to their explicit quotient.
The localized ordered logarithmic form gives the same fraction. The chart coefficient
is the five by five determinant, with a Schur formula on the unit-Jacobian locus.
The principal supported cup and the actual incidence divisor-Gysin projection retain
their complement primitives.

This module does not identify the explicit ambient-form quotient with
`deRhamModule K (A ⧸ I) 3`. It does not construct the comparison of the actual
incidence double fiber with coherent fractions, compute its universal unit, or
prove compatibility with the curve's two-open lift. These remain proof obligations;
the local fraction identities and projection identities alone do not discharge them.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open HodgeComputer.CechDeRham
open QcrSymbols QcrGysinBT QcrGysinBTFinal QcrGysinBTTheorem
open QcrGysinBTFinalGlue QcrGysinBTClosing QcrGysinBTNormalCup
open QcrGysinBTStdResidue QcrGysinBTStdSeal
open QcrGysinClass hiding sX hX iX
open QcrHypersurfaceResidue (sP5 hP5 traceP5)
open QcrHypersurfaceResidue (SmoothDivisorData SmoothDivisorHom)
open QcrHypersurfaceBridge (sX hX)
attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] H_dR_cup H_dR_support_cup_right
attribute [local irreducible] kunnethPushforward H_dR_kunnethMap H_dR_kunnethEquiv
attribute [local irreducible] traceP5 projectiveCurveSupportExcision projectiveExcisionTrace
attribute [local irreducible] supportedDivisorGysin projectiveDivisorRestrictionHom
attribute [local irreducible] projectiveHypersurfaceDivisorData projectiveRestrictedDivisorData
attribute [local irreducible] QcrGysinClassClosing.gammaSupported
attribute [local irreducible] correspondenceTrace restrictedCurveTrace
attribute [local irreducible] ambientToProjective sAmbientP5L sAmbientXL
attribute [local irreducible] projectiveHypersurfaceComplement projectiveCurveComplement
attribute [local irreducible] projectiveComplementInCurveComplement ambientCurveComplementMap
open QcrGysinBinding QcrGysinBindingFinal QcrTraceForm QcrTraceFormInstance
open QcrCurveIncidence (genericCurveScheme genericCurveAffineCover)
open QcrPfaffianFamily (PfaffianField)
open QcrGysinBTFourNormal QcrGysinBTFourNormalClose QcrGysinBTFourNormalSeal
open QcrGysinClassFinal QcrGysinClassClosing QcrCurveIncidence
attribute [local irreducible] incidenceSupportedCup curveTrace_dR ratFuncResidueClass
attribute [local irreducible] curveClass finiteCurveTrace

namespace QcrGysinBTCoherentGysin

open QcrGysinBTMonicFractions

section LocalFractions

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A]

/-- The four differentials in the prescribed generator order. -/
def normalWedge (f : Fin 4 → A) : deRhamModule K A 4 :=
  exteriorPower.ιMulti A 4 (fun i ↦ KaehlerDifferential.D K A (f i))

/-- The coherent fraction with first powers of the four normal equations. -/
def coherentLocalGysin (f : Fin 4 → A) (theta : deRhamModule K A 3) :
    GenFrac (deRhamModule K A 7) f :=
  genFrac (deRhamWedge K A 3 4 theta (normalWedge f)) f

/-- Linearity of the coherent fraction in the ambient lift. -/
def coherentLocalGysinLinear (f : Fin 4 → A) :
    deRhamModule K A 3 →ₗ[A] GenFrac (deRhamModule K A 7) f :=
  (genFracLinear f).comp ((deRhamWedge K A 3 4).flip (normalWedge f))

/-- The same numerator map with scalars restricted to the base. -/
def coherentLocalGysinKLinear (f : Fin 4 → A) :
    deRhamModule K A 3 →ₗ[K] GenFrac (deRhamModule K A 7) f :=
  (coherentLocalGysinLinear f).restrictScalars K

theorem coherentLocalGysinLinear_apply (f : Fin 4 → A) (theta : deRhamModule K A 3) :
    coherentLocalGysinLinear f theta = coherentLocalGysin f theta := rfl

/-- Ideal multiples vanish before any regularity or smoothness assumptions. -/
theorem coherentLocalGysin_smul_mem_ideal (f : Fin 4 → A) (a : A)
    (ha : a ∈ Ideal.span (Set.range f)) (theta : deRhamModule K A 3) :
    coherentLocalGysin f (a • theta) = 0 := by
  exact (congrArg (fun w ↦ genFrac w f)
    (LinearMap.congr_fun ((deRhamWedge K A 3 4).map_smul a theta) (normalWedge f))).trans
      (genFrac_smul_mem_ideal f a ha _)

private theorem differential_mul_two_normalWedge (f : Fin 4 → A) (i : Fin 4)
    (eta : deRhamModule K A 2) :
    ExteriorAlgebra.ι A (KaehlerDifferential.D K A (f i)) * eta.val *
      (normalWedge (K := K) f).val = 0 := by
  have hmem := eta.property
  simp only [← ExteriorAlgebra.ιMulti_span_fixedDegree A 2] at hmem
  generalize he : eta.val = x at hmem ⊢
  clear he eta
  induction hmem using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    rw [mul_assoc]
    change ExteriorAlgebra.ι A (KaehlerDifferential.D K A (f i)) *
      (ExteriorAlgebra.ιMulti A 2 v *
        ExteriorAlgebra.ιMulti A 4 (fun k ↦ KaehlerDifferential.D K A (f k))) = 0
    rw [ExteriorAlgebra.ιMulti_mul_ιMulti]
    simpa only [Fin.append_right, ExteriorAlgebra.ιMulti_apply] using
      ExteriorAlgebra.ι_mul_prod_list (R := A)
        (Fin.append v (fun k ↦ KaehlerDifferential.D K A (f k))) (Fin.natAdd 2 i)
  | zero => simp
  | add x y _ _ hx hy => simp only [mul_add, add_mul, hx, hy, add_zero]
  | smul a x _ hx => simp only [mul_smul_comm, smul_mul_assoc, hx, smul_zero]

/-- A normal differential, viewed as a homogeneous one-form. -/
def normalDifferential (f : Fin 4 → A) (i : Fin 4) : deRhamModule K A 1 :=
  exteriorPower.ιMulti A 1 (fun _ ↦ KaehlerDifferential.D K A (f i))

/-- A conormal relation wedges to zero already in the numerator. -/
theorem normalDifferential_wedge_normalWedge (f : Fin 4 → A) (i : Fin 4)
    (eta : deRhamModule K A 2) :
    deRhamWedge K A 3 4
      (deRhamWedge K A 1 2 (normalDifferential f i) eta) (normalWedge f) = 0 := by
  apply Subtype.ext
  simpa only [deRhamWedge_coe, normalDifferential, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one,
    ZeroMemClass.coe_zero] using differential_mul_two_normalWedge f i eta

/-- Each of the four differential relations is killed by the fraction map. -/
theorem coherentLocalGysin_normalDifferential (f : Fin 4 → A) (i : Fin 4)
    (eta : deRhamModule K A 2) :
    coherentLocalGysin f (deRhamWedge K A 1 2 (normalDifferential f i) eta) = 0 := by
  rw [coherentLocalGysin, normalDifferential_wedge_normalWedge]
  exact (genFracLinear f).map_zero

/-- The ambient relations generated by ideal multiples and conormal wedge terms. -/
def liftRelations (f : Fin 4 → A) : Submodule A (deRhamModule K A 3) :=
  Submodule.span A
    ({theta | ∃ a ∈ Ideal.span (Set.range f), ∃ eta : deRhamModule K A 3,
        theta = a • eta} ∪
      {theta | ∃ i : Fin 4, ∃ eta : deRhamModule K A 2,
        theta = deRhamWedge K A 1 2 (normalDifferential f i) eta})

/-- All relations between ambient lifts vanish in the coherent fraction. -/
theorem liftRelations_le_ker (f : Fin 4 → A) :
    liftRelations (K := K) f ≤ LinearMap.ker (coherentLocalGysinLinear f) := by
  apply Submodule.span_le.mpr
  intro theta htheta
  rcases htheta with ⟨a, ha, eta, rfl⟩ | ⟨i, eta, rfl⟩
  · exact coherentLocalGysin_smul_mem_ideal f a ha eta
  · exact coherentLocalGysin_normalDifferential f i eta

theorem coherentLocalGysin_eq_zero_of_mem (f : Fin 4 → A) (theta : deRhamModule K A 3)
    (htheta : theta ∈ liftRelations f) : coherentLocalGysin f theta = 0 :=
  liftRelations_le_ker f htheta

/-- Independence under changing an ambient lift by any generated relation. -/
theorem coherentLocalGysin_eq_of_sub_mem (f : Fin 4 → A)
    (theta eta : deRhamModule K A 3) (h : theta - eta ∈ liftRelations f) :
    coherentLocalGysin f theta = coherentLocalGysin f eta := by
  exact sub_eq_zero.mp ((map_sub (coherentLocalGysinLinear f) theta eta).symm.trans
    (coherentLocalGysin_eq_zero_of_mem f (theta - eta) h))

/-- Descent to ambient three-forms modulo the ideal and conormal relations. -/
def coherentLocalGysinQuotient (f : Fin 4 → A) :
    (deRhamModule K A 3 ⧸ liftRelations f) →ₗ[A] GenFrac (deRhamModule K A 7) f :=
  (liftRelations f).liftQ (coherentLocalGysinLinear f) (liftRelations_le_ker f)

theorem coherentLocalGysinQuotient_mk (f : Fin 4 → A) (theta : deRhamModule K A 3) :
    coherentLocalGysinQuotient f ((liftRelations f).mkQ theta) =
      coherentLocalGysin f theta := rfl

end LocalFractions

section LocalLogFractions

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A]

/-- The full intersection of the four principal complements. -/
abbrev NormalLocalization (f : Fin 4 → A) := Localization.Away (∏ i, f i)

/-- Each normal equation is a unit on the full principal intersection. -/
def localizedNormalUnit (f : Fin 4 → A) (i : Fin 4) : (NormalLocalization f)ˣ :=
  (IsLocalization.Away.isUnit_of_dvd (∏ j, f j)
    (Finset.dvd_prod_of_mem f (Finset.mem_univ i))).unit

theorem localizedNormalUnit_val (f : Fin 4 → A) (i : Fin 4) :
    (localizedNormalUnit f i : NormalLocalization f) =
      algebraMap A (NormalLocalization f) (f i) :=
  IsUnit.unit_spec _

theorem localizedNormalUnit_inv_prod (f : Fin 4 → A) :
    (∏ i, (↑((localizedNormalUnit f i)⁻¹) : NormalLocalization f)) =
      IsLocalization.Away.invSelf (∏ i, f i) := by
  apply (IsLocalization.Away.algebraMap_isUnit (∏ i, f i)
    (S := NormalLocalization f)).mul_left_cancel
  rw [IsLocalization.Away.mul_invSelf, map_prod, ← Finset.prod_mul_distrib]
  simp only [← localizedNormalUnit_val, Units.mul_inv, Finset.prod_const_one]

/-- The actual dlog form is the localized ordered normal numerator divided by
the product of equations. -/
theorem regularImmersionTheta_normalWedge (f : Fin 4 → A) :
    regularImmersionTheta (K := K) (localizedNormalUnit f) =
      IsLocalization.Away.invSelf (∏ i, f i) (S := NormalLocalization f) •
        deRhamMap (IsScalarTower.toAlgHom K A (NormalLocalization f)) 4 (normalWedge f) := by
  rw [regularImmersionTheta_eq, localizedNormalUnit_inv_prod, normalWedge, deRhamMap_ιMulti]
  congr 2
  funext i
  rw [localizedNormalUnit_val, kaehlerMap_D]
  rfl

private instance normalLocalization_formallyEtale (f : Fin 4 → A) :
    Algebra.FormallyEtale A (NormalLocalization f) :=
  Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (∏ i, f i))

/-- Take a localized seven-form to its class modulo the four principal faces. -/
def localizedTopFormToFraction (f : Fin 4 → A) :
    deRhamModule K (NormalLocalization f) 7 →ₗ[K] GenFrac (deRhamModule K A 7) f :=
  ((fractionBoundaries (deRhamModule K A 7) f).mkQ.restrictScalars K).comp
    ((deRhamModuleBaseChange K A (NormalLocalization f) 7).symm.toLinearMap.restrictScalars K)

theorem localizedTopFormToFraction_smul_map (f : Fin 4 → A) (omega : deRhamModule K A 7) :
    localizedTopFormToFraction f
      (IsLocalization.Away.invSelf (∏ i, f i) (S := NormalLocalization f) •
        deRhamMap (IsScalarTower.toAlgHom K A (NormalLocalization f)) 7 omega) =
      genFrac omega f := by
  change (fractionBoundaries (deRhamModule K A 7) f).mkQ
    ((deRhamModuleBaseChange K A (NormalLocalization f) 7).symm _) = _
  rw [← deRhamModuleBaseChange_tmul, LinearEquiv.symm_apply_apply]
  rfl

/-- The ordered logarithmic representative maps to the coherent local fraction,
with the ambient three-form preceding the four normal differentials. -/
theorem localized_log_wedge_eq_coherentLocalGysin (f : Fin 4 → A)
    (theta : deRhamModule K A 3) :
    localizedTopFormToFraction f
      (deRhamWedge K (NormalLocalization f) 3 4
        (deRhamMap (IsScalarTower.toAlgHom K A (NormalLocalization f)) 3 theta)
        (regularImmersionTheta (K := K) (localizedNormalUnit f))) =
      coherentLocalGysin f theta := by
  rw [regularImmersionTheta_normalWedge, map_smul, ← deRhamMap_wedge]
  exact localizedTopFormToFraction_smul_map f _

/-- Moving the ambient three-form past the four normal one-forms has positive sign. -/
theorem four_wedge_three_comm (v : Fin 4 → KaehlerDifferential K A)
    (theta : deRhamModule K A 3) :
    deRhamWedge K A 4 3 (exteriorPower.ιMulti A 4 v) theta =
      deRhamWedge K A 3 4 theta (exteriorPower.ιMulti A 4 v) := by
  apply Subtype.ext
  have hmem := theta.property
  simp only [← ExteriorAlgebra.ιMulti_span_fixedDegree A 3] at hmem
  change ExteriorAlgebra.ιMulti A 4 v * theta.val = theta.val * ExteriorAlgebra.ιMulti A 4 v
  generalize he : theta.val = x at hmem ⊢
  clear he theta
  induction hmem using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, rfl⟩ := hx
    simpa only [show (-1 : ℤˣ) ^ (3 * 4) = 1 from by decide, one_smul] using
      ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm A v u
  | zero => simp
  | add x y _ _ hx hy => simp only [mul_add, add_mul, hx, hy]
  | smul a x _ hx => simp only [mul_smul_comm, smul_mul_assoc, hx]

/-- The normals-first wedge occurring in the supported right cup has the same
fraction as the ambient-first coherent numerator. -/
theorem localized_log_cup_eq_coherentLocalGysin (f : Fin 4 → A)
    (theta : deRhamModule K A 3) :
    localizedTopFormToFraction f
      (deRhamWedge K (NormalLocalization f) 4 3
        (regularImmersionTheta (K := K) (localizedNormalUnit f))
        (deRhamMap (IsScalarTower.toAlgHom K A (NormalLocalization f)) 3 theta)) =
      coherentLocalGysin f theta := by
  rw [regularImmersionTheta, four_wedge_three_comm]
  exact localized_log_wedge_eq_coherentLocalGysin f theta

end LocalLogFractions

section ChartCoefficient

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

private theorem alternating_apply_eq_det_smul {n : ℕ} (b : Module.Basis (Fin n) R M)
    (F : M [⋀^Fin n]→ₗ[R] N) (v : Fin n → M) : F v = b.det v • F b := by
  have h : F = b.det.smulRight (F b) := by
    apply b.ext_alternating
    intro i hi
    let sigma : Equiv.Perm (Fin n) := Equiv.ofBijective i (Finite.injective_iff_bijective.mp hi)
    change F (b ∘ sigma) = b.det (b ∘ sigma) • F b
    simp [AlternatingMap.map_perm, Module.Basis.det_self]
  exact DFunLike.congr_fun h v

/-- Expanding one-forms in equally many ordered directions gives the determinant. -/
theorem wedge_linearCombination {n : ℕ} (e : Fin n → M) (C : Matrix (Fin n) (Fin n) R) :
    exteriorPower.ιMulti R n
      (fun i ↦ (Pi.basisFun R (Fin n)).constr R e (C i)) =
      C.det • exteriorPower.ιMulti R n e := by
  let L := (Pi.basisFun R (Fin n)).constr R e
  have h := alternating_apply_eq_det_smul (Pi.basisFun R (Fin n))
    ((exteriorPower.ιMulti R n).compLinearMap L) (fun i j ↦ C i j)
  have hdet : (Pi.basisFun R (Fin n)).det (fun i j ↦ C i j) = C.det := by
    exact Pi.basisFun_det_apply (fun i j ↦ C i j)
  rw [hdet] at h
  simpa only [AlternatingMap.compLinearMap_apply, L, Function.comp_def,
    Module.Basis.constr_basis] using h

/-- The five by five coefficient, including the parameter column. -/
def localGysinNumerator (a : Fin 5 → R) (D : Matrix (Fin 4) (Fin 5) R) : R :=
  (Matrix.of (Fin.cons a (fun i j ↦ D i j))).det

/-- In parameter-normal coordinates a horizontal lift contributes its coefficient
times the relative normal Jacobian. -/
theorem localGysinNumerator_horizontal (a : R) (D : Matrix (Fin 4) (Fin 5) R) :
    localGysinNumerator (Fin.cons a (fun _ ↦ 0)) D =
      a * (D.submatrix id Fin.succ).det := by
  rw [localGysinNumerator, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ,
    Fin.val_zero, pow_zero, one_mul, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  rfl

/-- Adding a combination of normal rows to the lift leaves the coefficient fixed. -/
theorem localGysinNumerator_add_normalRows (a : Fin 5 → R)
    (D : Matrix (Fin 4) (Fin 5) R) (c : Fin 4 → R) :
    localGysinNumerator (a + ∑ i, c i • (fun j ↦ D i j)) D = localGysinNumerator a D := by
  let C := Matrix.of (Fin.cons a (fun i j ↦ D i j))
  have h := Matrix.det_updateRow_sum C 0 (Fin.cons (1 : R) c)
  have hu : C.updateRow 0 (∑ k : Fin 5, (Fin.cons (1 : R) c : Fin 5 → R) k • (fun j ↦ C k j)) =
      Matrix.of (Fin.cons (a + ∑ i, c i • (fun j ↦ D i j)) (fun i j ↦ D i j)) := by
    ext i j
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · rw [Matrix.updateRow_self]
      simp [C, Fin.sum_univ_succ]
    · rw [Matrix.updateRow_ne (Fin.succ_ne_zero k)]
      rfl
  rw [hu] at h
  simpa only [Fin.cons_zero, one_smul, C, localGysinNumerator] using h

/-- The generic coefficient `a` is computed modulo the four differential rows. -/
theorem localGysinNumerator_eq_jacobian_mul (a : Fin 5 → R)
    (D : Matrix (Fin 4) (Fin 5) R) (c : Fin 4 → R) (x : R)
    (h : a = Fin.cons x (fun _ ↦ 0) + ∑ i, c i • (fun j ↦ D i j)) :
    localGysinNumerator a D = (D.submatrix id Fin.succ).det * x := by
  rw [h, localGysinNumerator_add_normalRows, localGysinNumerator_horizontal, mul_comm]

/-- Schur elimination of the normal columns, with the parameter column retained.
On an étale locus the relative Jacobian provides the coefficients `c`. -/
theorem localGysinNumerator_schur (a : Fin 5 → R)
    (D : Matrix (Fin 4) (Fin 5) R) (c : Fin 4 → R)
    (hc : ∀ j : Fin 4, a j.succ = ∑ i, c i * D i j.succ) :
    localGysinNumerator a D = (D.submatrix id Fin.succ).det *
      (a 0 - ∑ i, c i * D i 0) := by
  apply localGysinNumerator_eq_jacobian_mul a D c
  ext j
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · simp only [Pi.add_apply, Fin.cons_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact (sub_add_cancel _ _).symm
  · simpa only [Pi.add_apply, Fin.cons_succ, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, zero_add] using hc k

/-- The normal-row coefficients on the locus where the relative Jacobian is a unit. -/
def schurNormalCoefficients (a : Fin 5 → R) (D : Matrix (Fin 4) (Fin 5) R) : Fin 4 → R :=
  (D.submatrix id Fin.succ).transpose⁻¹.mulVec (fun j ↦ a j.succ)

theorem localGysinNumerator_schur_of_isUnit (a : Fin 5 → R)
    (D : Matrix (Fin 4) (Fin 5) R) (hJ : IsUnit (D.submatrix id Fin.succ).det) :
    localGysinNumerator a D = (D.submatrix id Fin.succ).det *
      (a 0 - ∑ i, schurNormalCoefficients a D i * D i 0) := by
  apply localGysinNumerator_schur
  have hJT : IsUnit (D.submatrix id Fin.succ).transpose.det := by
    rwa [Matrix.det_transpose]
  have h := congrArg (fun C : Matrix (Fin 4) (Fin 4) R ↦ C.mulVec (fun j ↦ a j.succ))
    ((D.submatrix id Fin.succ).transpose.mul_nonsing_inv hJT)
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec] at h
  intro j
  simpa only [schurNormalCoefficients, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.submatrix_apply, id_eq, mul_comm] using (congrFun h j).symm

/-- The two base differentials precede the parameter and four normal directions.
The bottom left block retains all coefficient-field terms in the normals. -/
def chartCoefficientMatrix (a : Fin 5 → R) (D : Matrix (Fin 4) (Fin 5) R)
    (B : Matrix (Fin 4) (Fin 2) R) : Matrix (Fin 7) (Fin 7) R :=
  (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) R) 0
    (Matrix.of (Fin.cons (0 : Fin 2 → R) (fun i j ↦ B i j)))
    (Matrix.of (Fin.cons a (fun i j ↦ D i j)))).submatrix
      (finSumFinEquiv : Fin 2 ⊕ Fin 5 ≃ Fin 7).symm
      (finSumFinEquiv : Fin 2 ⊕ Fin 5 ≃ Fin 7).symm

/-- Absolute base terms disappear against the preceding base two-form. -/
theorem chartCoefficientMatrix_det (a : Fin 5 → R) (D : Matrix (Fin 4) (Fin 5) R)
    (B : Matrix (Fin 4) (Fin 2) R) :
    (chartCoefficientMatrix a D B).det = localGysinNumerator a D := by
  rw [chartCoefficientMatrix, Matrix.det_submatrix_equiv_self,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
  rfl

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A]

/-- The seven one-forms with the displayed absolute chart coefficients. -/
def chartRowForms (e : Fin 7 → KaehlerDifferential K A) (a : Fin 5 → A)
    (D : Matrix (Fin 4) (Fin 5) A) (B : Matrix (Fin 4) (Fin 2) A) :
    Fin 7 → KaehlerDifferential K A :=
  fun i ↦ (Pi.basisFun A (Fin 7)).constr A e (chartCoefficientMatrix a D B i)

/-- The coefficient of the actual ordered numerator in a chart expansion.
The first three rows represent the ambient lift; the last four represent `df`.
The matrix includes both parameter derivatives and coefficient-field terms. -/
theorem localGysinNumerator_formula (f : Fin 4 → A) (theta : deRhamModule K A 3)
    (e : Fin 7 → KaehlerDifferential K A) (a : Fin 5 → A)
    (D : Matrix (Fin 4) (Fin 5) A) (B : Matrix (Fin 4) (Fin 2) A)
    (htheta : theta = exteriorPower.ιMulti A 3
      (fun i ↦ chartRowForms e a D B (Fin.castAdd 4 i)))
    (hdf : ∀ i, KaehlerDifferential.D K A (f i) =
      chartRowForms e a D B (Fin.natAdd 3 i)) :
    deRhamWedge K A 3 4 theta (normalWedge f) =
      localGysinNumerator a D • exteriorPower.ιMulti A 7 e := by
  have hn : normalWedge (K := K) f = exteriorPower.ιMulti A 4
      (fun i ↦ chartRowForms e a D B (Fin.natAdd 3 i)) :=
    congrArg (exteriorPower.ιMulti A 4) (funext hdf)
  rw [htheta, hn]
  have hw := wedge_linearCombination e (chartCoefficientMatrix a D B)
  rw [chartCoefficientMatrix_det] at hw
  apply Subtype.ext
  change ExteriorAlgebra.ιMulti A 3 _ * ExteriorAlgebra.ιMulti A 4 _ = _
  rw [ExteriorAlgebra.ιMulti_mul_ιMulti, Fin.append_castAdd_natAdd]
  exact congrArg Subtype.val hw

/-- The same coefficient formula after taking the principal fraction class. -/
theorem coherentLocalGysin_coefficient (f : Fin 4 → A) (theta : deRhamModule K A 3)
    (e : Fin 7 → KaehlerDifferential K A) (a : Fin 5 → A)
    (D : Matrix (Fin 4) (Fin 5) A) (B : Matrix (Fin 4) (Fin 2) A)
    (htheta : theta = exteriorPower.ιMulti A 3
      (fun i ↦ chartRowForms e a D B (Fin.castAdd 4 i)))
    (hdf : ∀ i, KaehlerDifferential.D K A (f i) =
      chartRowForms e a D B (Fin.natAdd 3 i)) :
    coherentLocalGysin f theta =
      genFrac (localGysinNumerator a D • exteriorPower.ιMulti A 7 e) f := by
  rw [coherentLocalGysin, localGysinNumerator_formula f theta e a D B htheta hdf]

end ChartCoefficient

section PrincipalCup

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
variable (s : X ⟶ Spec (CommRingCat.of K)) (hTop : IsAffineOpen (⊤ : X.Opens))
variable (f : Fin 4 → Sec s ⊤)

/-- Right cup of the positive four-normal representative with an ambient cochain. -/
def principalCupCochain (z : (cechDeRhamComplex s (singleOpenCover hTop)).obj 3) :
    (localRegularImmersionSupportComplex s hTop f).obj 11 :=
  (supportCupPairing rfl (singleOpenCover hTop) (basicOpenCover s hTop f) (fun _ ↦ 0)
    (fun _ ↦ le_preimage_top (basicOpenSup s f).ι _)).cup 8 3
      (localRegularImmersionCocycle s hTop f) z

/-- The principal cup retains the positive complement representative and has
zero ambient entry. The total Čech cup contains its own Koszul sign. -/
theorem principalCupCochain_entries
    (z : (cechDeRhamComplex s (singleOpenCover hTop)).obj 3) :
    principalCupCochain s hTop f z =
      (0, cechCupInt ((basicOpenSup s f).ι ≫ s) (basicOpenCover s hTop f) 7 3
        (localRegularImmersionCocycle s hTop f).2
        ((pullbackChainMap rfl (basicOpenCover s hTop f) (singleOpenCover hTop)
          (fun _ ↦ 0) (fun _ ↦ le_preimage_top (basicOpenSup s f).ι _)).f 3 z)) := by
  exact supportCupPairing_zero_fst rfl (singleOpenCover hTop) (basicOpenCover s hTop f)
    (fun _ ↦ 0) (fun _ ↦ le_preimage_top (basicOpenSup s f).ι _) 8 3
    (localRegularImmersionCocycle s hTop f).2 z

theorem principalCupCochain_closed
    (z : (cechDeRhamComplex s (singleOpenCover hTop)).obj 3)
    (hz : (cechDeRhamComplex s (singleOpenCover hTop)).d 3 z = 0) :
    (localRegularImmersionSupportComplex s hTop f).d 11 (principalCupCochain s hTop f z) = 0 :=
  (supportCupPairing rfl (singleOpenCover hTop) (basicOpenCover s hTop f) (fun _ ↦ 0)
    (fun _ ↦ le_preimage_top (basicOpenSup s f).ι _)).closed 8 3
      (localRegularImmersionCocycle s hTop f) z
      (localRegularImmersionCocycle_closed s hTop f) hz

end PrincipalCup

section DoubleFiber

attribute [local irreducible] SmoothDivisorData.logComplex SmoothDivisorData.incl1
attribute [local irreducible] SmoothDivisorData.shift2Z SmoothDivisorData.fibResMap
attribute [local irreducible] SmoothDivisorHom.logPullback SmoothDivisorHom.shift2ZPullback
attribute [local irreducible] doubleFiberProjection KComplex.fibSwap
attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] KChainMap.mapH KComplex.fibMap KComplex.fibProj
attribute [local irreducible] H_dR_support_equiv H_dR_equiv pullbackChainMap
attribute [local irreducible] incidenceLogCup incidenceLogResidueEquiv

/-- The actual supported divisor Gysin is the two-entry projection of its
logarithmic lift, including canonical support-cover transport. -/
theorem supportedDivisorGysin_incidenceLogCup (alpha : H_dR sX hX 4) :
    let e := supportedLogResidueEquiv projectiveDivisorRestrictionHom hAmbient hUC
    let w := e.symm (incidenceSupportedCup alpha)
    supportedDivisorGysin projectiveDivisorRestrictionHom hAmbientP5L
      (hProjectiveOpen projectiveCurveComplement) hAmbient hUC (incidenceSupportedCup alpha) =
    H_dR_support_equiv rfl hAmbientP5L (hProjectiveOpen projectiveCurveComplement)
      projectiveHypersurfaceDivisorData.covM projectiveRestrictedDivisorData.covM
      projectiveDivisorRestrictionHom.ρ projectiveDivisorRestrictionHom.hρM 12
        ((doubleFiberProjection projectiveHypersurfaceDivisorData.incl1
          projectiveRestrictedDivisorData.incl1 (ambientRestriction projectiveDivisorRestrictionHom)
          projectiveDivisorRestrictionHom.logPullback
          projectiveDivisorRestrictionHom.incl1_natural).mapH 12 w) := by
  intro e w
  have h := supportedDivisorGysin_supportedLogResidueEquiv
    (K := GenericField) (D₁ := projectiveHypersurfaceDivisorData)
    (D₂ := projectiveRestrictedDivisorData)
    projectiveDivisorRestrictionHom hAmbientP5L (hProjectiveOpen projectiveCurveComplement)
    hAmbient hUC w
  exact (congrArg (supportedDivisorGysin projectiveDivisorRestrictionHom hAmbientP5L
    (hProjectiveOpen projectiveCurveComplement) hAmbient hUC)
      (e.apply_symm_apply (incidenceSupportedCup alpha)).symm).trans h

end DoubleFiber

end QcrGysinBTCoherentGysin

end

end

section

/-!
# Descent of coherent four-normal fractions to quotient differential forms

Surjective algebra maps induce surjections on differential forms. For the ideal
spanned by four equations, the degree-three kernel is exactly `liftRelations`.
The proof constructs the degree-one quotient presentation using the universal
Kähler derivation and descends alternating maps to obtain the exterior cube.
Consequently `coherentLocalGysinOnQuotient` is defined on the actual quotient's
three-forms and agrees with both frozen localized logarithmic wedge formulas.

The universal supported-divisor normalization and compatibility with the curve's
two-open lift are not established in this module.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open HodgeComputer.CechDeRham
open QcrSymbols QcrGysinBT QcrGysinBTFinal QcrGysinBTTheorem
open QcrGysinBTFinalGlue QcrGysinBTClosing QcrGysinBTNormalCup
open QcrGysinBTStdResidue QcrGysinBTStdSeal
open QcrGysinClass hiding sX hX iX
open QcrHypersurfaceResidue (sP5 hP5 traceP5)
open QcrHypersurfaceBridge (sX hX)
attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] H_dR_cup H_dR_support_cup_right
attribute [local irreducible] kunnethPushforward H_dR_kunnethMap H_dR_kunnethEquiv
attribute [local irreducible] traceP5 projectiveCurveSupportExcision projectiveExcisionTrace
attribute [local irreducible] supportedDivisorGysin projectiveDivisorRestrictionHom
attribute [local irreducible] projectiveHypersurfaceDivisorData projectiveRestrictedDivisorData
attribute [local irreducible] QcrGysinClassClosing.gammaSupported
attribute [local irreducible] correspondenceTrace restrictedCurveTrace
attribute [local irreducible] ambientToProjective sAmbientP5L sAmbientXL
attribute [local irreducible] projectiveHypersurfaceComplement projectiveCurveComplement
attribute [local irreducible] projectiveComplementInCurveComplement ambientCurveComplementMap
open QcrGysinBinding QcrGysinBindingFinal QcrTraceForm QcrTraceFormInstance
open QcrCurveIncidence (genericCurveScheme genericCurveAffineCover)
open QcrPfaffianFamily (PfaffianField)
open QcrGysinBTFourNormal
open QcrGysinClassFinal QcrGysinClassClosing QcrCurveIncidence

attribute [local irreducible] incidenceSupportedCup curveTrace_dR ratFuncResidueClass
attribute [local irreducible] curveClass finiteCurveTrace

open QcrGysinBTCoherentGysin QcrGysinBTMonicFractions

attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] KChainMap.mapH KComplex.fibMap KComplex.fibProj
attribute [local irreducible] H_dR_support_equiv H_dR_equiv pullbackChainMap

namespace QcrGysinBTCoherentGysinClose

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
    alternatingLiftValue q hq F (q ∘ v) = F v := by
  exact alternating_eq_of_comp_eq q F hF _ _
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
  map_eq_zero_of_eq' v i j hv hij := by
    exact F.map_eq_zero_of_eq _ (congrArg (Function.surjInv hq) hv) hij

end AlternatingDescent

section QuotientForms

variable {K A B : Type} [CommRing K] [CommRing A] [CommRing B]
variable [Algebra K A] [Algebra K B]

theorem kaehlerMap_surjective (g : A →ₐ[K] B) (hg : Function.Surjective g) :
    Function.Surjective (kaehlerMap g) := by
  let : Algebra A B := g.toRingHom.toAlgebra
  have : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun k ↦ (g.commutes k).symm
  exact KaehlerDifferential.map_surjective_of_surjective K K A B hg

/-- Surjective algebra maps induce surjections on differential forms in every degree. -/
theorem deRhamMap_surjective (g : A →ₐ[K] B) (hg : Function.Surjective g) (p : ℕ) :
    Function.Surjective (deRhamMap g p) := by
  classical
  intro omega
  have hmem : omega ∈ Submodule.span B
      (Set.range (exteriorPower.ιMulti B p (M := KaehlerDifferential K B))) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hmem using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨v, rfl⟩ := hw
    choose u hu using fun i ↦ kaehlerMap_surjective g hg (v i)
    exact ⟨exteriorPower.ιMulti A p u, (deRhamMap_ιMulti K A g p u).trans
      (congrArg (exteriorPower.ιMulti B p) (funext hu))⟩
  | zero => exact ⟨0, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨u + v, map_add _ _ _⟩
  | smul b w _ hw =>
    obtain ⟨a, rfl⟩ := hg b
    obtain ⟨u, rfl⟩ := hw
    exact ⟨a • u, deRhamMap_smul g p a u⟩

/-- In particular, quotient three-forms always have ambient lifts. -/
theorem deRhamMap_quotient_surjective (I : Ideal A) (p : ℕ) :
    Function.Surjective (deRhamMap (Ideal.Quotient.mkₐ K I) p) :=
  deRhamMap_surjective _ (Ideal.Quotient.mk_surjective) p

private def conormalRelations (f : Fin 4 → A) : Submodule A (KaehlerDifferential K A) :=
  Submodule.span A
    ({w | ∃ a ∈ Ideal.span (Set.range f), ∃ eta : KaehlerDifferential K A, w = a • eta} ∪
      Set.range (fun i ↦ KaehlerDifferential.D K A (f i)))

private theorem conormalRelations_smul (f : Fin 4 → A) (a : A)
    (ha : a ∈ Ideal.span (Set.range f)) (eta : KaehlerDifferential K A) :
    a • eta ∈ conormalRelations (K := K) f :=
  Submodule.subset_span (Or.inl ⟨a, ha, eta, rfl⟩)

private theorem conormalRelations_D (f : Fin 4 → A) (a : A)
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

private abbrev ConormalQuotient (f : Fin 4 → A) :=
  KaehlerDifferential K A ⧸ conormalRelations (K := K) f

private theorem conormalQuotient_torsion (f : Fin 4 → A) :
    Module.IsTorsionBySet A (ConormalQuotient (K := K) f) (Ideal.span (Set.range f)) := by
  intro w a
  induction w using Submodule.Quotient.induction_on with
  | H w =>
    change (conormalRelations f).mkQ (a.val • w) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr (conormalRelations_smul f a.val a.property w)

private instance conormalQuotientModule (f : Fin 4 → A) :
    Module (A ⧸ Ideal.span (Set.range f)) (ConormalQuotient (K := K) f) :=
  (conormalQuotient_torsion f).module

private instance conormalQuotientTower (f : Fin 4 → A) :
    IsScalarTower K (A ⧸ Ideal.span (Set.range f)) (ConormalQuotient (K := K) f) :=
  (conormalQuotient_torsion f).isScalarTower

private def quotientDifferentialLinear (f : Fin 4 → A) :
    (A ⧸ Ideal.span (Set.range f)) →ₗ[K] ConormalQuotient (K := K) f :=
  ((Ideal.Quotient.mkₐ K (Ideal.span (Set.range f))).toLinearMap.liftOfSurjective
    Ideal.Quotient.mk_surjective)
    ⟨((conormalRelations f).mkQ.restrictScalars K).comp
      (KaehlerDifferential.D K A).toLinearMap, by
        intro a ha
        apply (Submodule.Quotient.mk_eq_zero _).mpr
        exact conormalRelations_D f a (Ideal.Quotient.eq_zero_iff_mem.mp ha)⟩

private theorem quotientDifferentialLinear_mk (f : Fin 4 → A) (a : A) :
    quotientDifferentialLinear (K := K) f (Ideal.Quotient.mk _ a) =
      (conormalRelations f).mkQ (KaehlerDifferential.D K A a) :=
  LinearMap.equivOfSurjective_apply _ _

private def quotientDifferential (f : Fin 4 → A) :
    Derivation K (A ⧸ Ideal.span (Set.range f)) (ConormalQuotient (K := K) f) where
  toLinearMap := quotientDifferentialLinear f
  map_one_eq_zero' := by
    change quotientDifferentialLinear f (Ideal.Quotient.mk _ 1) = 0
    rw [quotientDifferentialLinear_mk, Derivation.map_one_eq_zero, map_zero]
  leibniz' a b := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    change quotientDifferentialLinear f (Ideal.Quotient.mk _ (a * b)) = _
    rw [quotientDifferentialLinear_mk, Derivation.leibniz, map_add, map_smul, map_smul]
    rw [quotientDifferentialLinear_mk, quotientDifferentialLinear_mk]
    rfl

private theorem quotientDifferential_lift_map (f : Fin 4 → A)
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

private theorem kaehlerMap_quotient_ker_le (f : Fin 4 → A) (w : KaehlerDifferential K A)
    (hw : kaehlerMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range f))) w = 0) :
    w ∈ conormalRelations (K := K) f := by
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change (conormalRelations f).mkQ w = 0
  rw [← quotientDifferential_lift_map, hw, map_zero]

private def quotientAlternating (f : Fin 4 → A) :
    (KaehlerDifferential K A) [⋀^Fin 3]→ₗ[A] (deRhamModule K A 3 ⧸ liftRelations f) :=
  (liftRelations f).mkQ.compAlternatingMap (exteriorPower.ιMulti A 3)

private theorem quotientAlternating_head (f : Fin 4 → A)
    (v : Fin 3 → KaehlerDifferential K A) (k : Fin 4)
    (hv : v 0 = KaehlerDifferential.D K A (f k)) : quotientAlternating f v = 0 := by
  have heq : exteriorPower.ιMulti A 3 v = deRhamWedge K A 1 2
      (normalDifferential f k) (exteriorPower.ιMulti A 2 (fun i ↦ v i.succ)) := by
    apply Subtype.ext
    simp only [exteriorPower.ιMulti_apply_coe, deRhamWedge_coe, normalDifferential,
      ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one, hv]
    rfl
  change (liftRelations f).mkQ (exteriorPower.ιMulti A 3 v) = 0
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  rw [heq]
  exact Submodule.subset_span (Or.inr ⟨k, _, rfl⟩)

private theorem quotientAlternating_normal (f : Fin 4 → A)
    (v : Fin 3 → KaehlerDifferential K A) (i : Fin 3) (k : Fin 4) :
    quotientAlternating f (Function.update v i (KaehlerDifferential.D K A (f k))) = 0 := by
  classical
  let w := Function.update v i (KaehlerDifferential.D K A (f k))
  have h := quotientAlternating_head f (w ∘ Equiv.swap 0 i) k (by simp [w])
  rw [AlternatingMap.map_perm] at h
  exact (smul_eq_zero_iff_eq (Equiv.Perm.sign (Equiv.swap 0 i))).mp h

private theorem quotientAlternating_conormal (f : Fin 4 → A)
    (v : Fin 3 → KaehlerDifferential K A) (i : Fin 3) (w : KaehlerDifferential K A)
    (hw : w ∈ conormalRelations f) : quotientAlternating f (Function.update v i w) = 0 := by
  classical
  induction hw using Submodule.span_induction with
  | mem w hw =>
    rcases hw with ⟨a, ha, eta, rfl⟩ | ⟨k, rfl⟩
    · rw [AlternatingMap.map_update_smul]
      change (liftRelations f).mkQ (a • exteriorPower.ιMulti A 3 (Function.update v i eta)) = 0
      exact (Submodule.Quotient.mk_eq_zero _).mpr
        (Submodule.subset_span (Or.inl ⟨a, ha, _, rfl⟩))
    · exact quotientAlternating_normal f v i k
  | zero => exact (quotientAlternating f).map_coord_zero i (Function.update_self i 0 v)
  | add x y _ _ hx hy =>
    rw [AlternatingMap.map_update_add, hx, hy, add_zero]
  | smul a w _ hw =>
    rw [AlternatingMap.map_update_smul, hw, smul_zero]

private theorem quotientForms_torsion (f : Fin 4 → A) :
    Module.IsTorsionBySet A (deRhamModule K A 3 ⧸ liftRelations f)
      (Ideal.span (Set.range f)) := by
  intro w a
  induction w using Submodule.Quotient.induction_on with
  | H w =>
    change (liftRelations f).mkQ (a.val • w) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.subset_span (Or.inl ⟨a.val, a.property, w, rfl⟩))

private instance quotientFormsModule (f : Fin 4 → A) :
    Module (A ⧸ Ideal.span (Set.range f)) (deRhamModule K A 3 ⧸ liftRelations f) :=
  (quotientForms_torsion f).module

private instance quotientFormsTower (f : Fin 4 → A) :
    IsScalarTower K (A ⧸ Ideal.span (Set.range f)) (deRhamModule K A 3 ⧸ liftRelations f) :=
  (quotientForms_torsion f).isScalarTower

private def quotientAlternatingDescA (f : Fin 4 → A) :
    (KaehlerDifferential K (A ⧸ Ideal.span (Set.range f))) [⋀^Fin 3]→ₗ[A]
      (deRhamModule K A 3 ⧸ liftRelations f) :=
  alternatingDesc (KaehlerDifferential.map K K A (A ⧸ Ideal.span (Set.range f)))
    (KaehlerDifferential.map_surjective_of_surjective K K A _ Ideal.Quotient.mk_surjective)
    (quotientAlternating f) (fun v i w hw ↦
      quotientAlternating_conormal f v i w (kaehlerMap_quotient_ker_le f w hw))

private def quotientAlternatingDesc (f : Fin 4 → A) :
    (KaehlerDifferential K (A ⧸ Ideal.span (Set.range f)))
      [⋀^Fin 3]→ₗ[A ⧸ Ideal.span (Set.range f)]
      (deRhamModule K A 3 ⧸ liftRelations f) where
  toFun := quotientAlternatingDescA f
  map_update_add' v i x y := (quotientAlternatingDescA f).map_update_add v i x y
  map_update_smul' v i a w := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    change quotientAlternatingDescA f (Function.update v i (a • w)) =
      a • quotientAlternatingDescA f (Function.update v i w)
    exact (quotientAlternatingDescA f).map_update_smul v i a w
  map_eq_zero_of_eq' := (quotientAlternatingDescA f).map_eq_zero_of_eq

private def quotientFormsInverse (f : Fin 4 → A) :
    deRhamModule K (A ⧸ Ideal.span (Set.range f)) 3 →ₗ[A ⧸ Ideal.span (Set.range f)]
      (deRhamModule K A 3 ⧸ liftRelations f) :=
  exteriorPower.alternatingMapLinearEquiv (quotientAlternatingDesc f)

private theorem quotientFormsInverse_map (f : Fin 4 → A) (theta : deRhamModule K A 3) :
    quotientFormsInverse f
      (deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range f))) 3 theta) =
      (liftRelations f).mkQ theta := by
  have hmem : theta ∈ Submodule.span A
      (Set.range (exteriorPower.ιMulti A 3 (M := KaehlerDifferential K A))) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hmem using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨v, rfl⟩ := hw
    rw [deRhamMap_ιMulti]
    change exteriorPower.alternatingMapLinearEquiv (quotientAlternatingDesc f) _ = _
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    exact alternatingLiftValue_comp
      (KaehlerDifferential.map K K A (A ⧸ Ideal.span (Set.range f))) _
      (quotientAlternating f) (fun v i w hw ↦
        quotientAlternating_conormal f v i w (kaehlerMap_quotient_ker_le f w hw)) v
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul a w _ hw =>
    rw [deRhamMap_smul, map_smul, hw, map_smul]
    rfl

/-- Every relation between ambient lifts is an ideal or conormal relation. -/
theorem deRhamMap_quotient_ker_le_liftRelations (f : Fin 4 → A) :
    LinearMap.ker (deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range f))) 3) ≤
      (liftRelations (K := K) f).restrictScalars K := by
  intro theta htheta
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change (liftRelations f).mkQ theta = 0
  rw [← quotientFormsInverse_map, LinearMap.mem_ker.mp htheta, map_zero]

private theorem deRhamMap_normalDifferential (f : Fin 4 → A) (i : Fin 4) :
    deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range f))) 1
      (normalDifferential f i) = 0 := by
  have hi : Ideal.Quotient.mk (Ideal.span (Set.range f)) (f i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
  apply Subtype.ext
  simp only [normalDifferential, deRhamMap_ιMulti, kaehlerMap_D,
    Ideal.Quotient.mkₐ_eq_mk, hi, map_zero, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one,
    ZeroMemClass.coe_zero]

/-- Ideal and conormal relations are exactly the kernel of quotient three-forms. -/
theorem deRhamMap_quotient_ker (f : Fin 4 → A) :
    LinearMap.ker (deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range f))) 3) =
      (liftRelations (K := K) f).restrictScalars K := by
  apply le_antisymm (deRhamMap_quotient_ker_le_liftRelations f)
  intro theta htheta
  induction htheta using Submodule.span_induction with
  | mem w hw =>
    rcases hw with ⟨a, ha, eta, rfl⟩ | ⟨i, eta, rfl⟩
    · change deRhamMap _ 3 (a • eta) = 0
      rw [deRhamMap_smul]
      change Ideal.Quotient.mk _ a • _ = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_smul]
    · change deRhamMap _ 3 (deRhamWedge K A 1 2 (normalDifferential f i) eta) = 0
      rw [deRhamMap_wedge _ 1 2, deRhamMap_normalDifferential]
      exact LinearMap.congr_fun (map_zero (deRhamWedge K _ 1 2)) _
  | zero => exact map_zero _
  | add x y _ _ hx hy => exact (map_add _ x y).trans (by rw [hx, hy, add_zero])
  | smul a w _ hw =>
    change deRhamMap _ 3 (a • w) = 0
    rw [deRhamMap_smul, LinearMap.mem_ker.mp hw, smul_zero]

/-- The coherent local Gysin map on the actual quotient's three-forms. -/
def coherentLocalGysinOnQuotient (f : Fin 4 → A) :
    deRhamModule K (A ⧸ Ideal.span (Set.range f)) 3 →ₗ[K]
      GenFrac (deRhamModule K A 7) f :=
  ((coherentLocalGysinQuotient f).restrictScalars K).comp
    ((quotientFormsInverse f).restrictScalars K)

/-- Evaluation on any ambient lift agrees with the ordered coherent fraction. -/
theorem coherentLocalGysinOnQuotient_map (f : Fin 4 → A) (theta : deRhamModule K A 3) :
    coherentLocalGysinOnQuotient f
      (deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range f))) 3 theta) =
      coherentLocalGysin f theta := by
  change coherentLocalGysinQuotient f (quotientFormsInverse f _) = _
  rw [quotientFormsInverse_map, coherentLocalGysinQuotient_mk]

/-- The quotient-form map is uniquely determined by its value on ambient lifts. -/
theorem coherentLocalGysinOnQuotient_unique (f : Fin 4 → A)
    (G : deRhamModule K (A ⧸ Ideal.span (Set.range f)) 3 →ₗ[K]
      GenFrac (deRhamModule K A 7) f)
    (hG : ∀ theta, G (deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range f))) 3 theta) =
      coherentLocalGysin f theta) : G = coherentLocalGysinOnQuotient f := by
  ext omega
  obtain ⟨theta, rfl⟩ := deRhamMap_quotient_surjective (Ideal.span (Set.range f)) 3 omega
  rw [hG, coherentLocalGysinOnQuotient_map]

/-- The localized ordered logarithmic wedge realizes the quotient-form map. -/
theorem localized_log_wedge_eq_coherentLocalGysinOnQuotient (f : Fin 4 → A)
    (theta : deRhamModule K A 3) :
    localizedTopFormToFraction f
      (deRhamWedge K (NormalLocalization f) 3 4
        (deRhamMap (IsScalarTower.toAlgHom K A (NormalLocalization f)) 3 theta)
        (regularImmersionTheta (K := K) (localizedNormalUnit f))) =
      coherentLocalGysinOnQuotient f
        (deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range f))) 3 theta) := by
  rw [coherentLocalGysinOnQuotient_map]
  exact localized_log_wedge_eq_coherentLocalGysin f theta

/-- The normals-first localized wedge has the same quotient-form fraction. -/
theorem localized_log_cup_eq_coherentLocalGysinOnQuotient (f : Fin 4 → A)
    (theta : deRhamModule K A 3) :
    localizedTopFormToFraction f
      (deRhamWedge K (NormalLocalization f) 4 3
        (regularImmersionTheta (K := K) (localizedNormalUnit f))
        (deRhamMap (IsScalarTower.toAlgHom K A (NormalLocalization f)) 3 theta)) =
      coherentLocalGysinOnQuotient f
        (deRhamMap (Ideal.Quotient.mkₐ K (Ideal.span (Set.range f))) 3 theta) := by
  rw [coherentLocalGysinOnQuotient_map]
  exact localized_log_cup_eq_coherentLocalGysin f theta

end QuotientForms

end QcrGysinBTCoherentGysinClose

end

end

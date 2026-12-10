import HodgeComputer.Constructions.PolynomialCurves.WeierstrassConic
import HodgeComputer.Constructions.PolynomialCurves.ArithmeticLifting
import HodgeComputer.Constructions.ResidueCalculus.AlgebraicFields
import HodgeComputer.Constructions.ResidueCalculus.EvaluationMatrix
import HodgeComputer.Constructions.ResidueCalculus.FiniteDifferentials
import HodgeComputer.Constructions.ResidueCalculus.FiniteTrace
import HodgeComputer.Constructions.ResidueCalculus.PolynomialCalculus
import HodgeComputer.Constructions.ResidueCalculus.PolynomialFieldMap
import HodgeComputer.Constructions.ResidueCalculus.PolynomialFamilyBridge
import HodgeComputer.Constructions.ResidueCalculus.PolynomialNormal
import HodgeComputer.Constructions.ResidueCalculus.ResidueDerivatives
import HodgeComputer.Constructions.ResidueCalculus.ResiduePiolaPullback
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Residue primitives on Weierstrass Jacobian cones

A six-variable Weierstrass hypersurface `Y^2 = rhs(T, c₁, c₂, R, X)` over `ℂ`
whose integral scaled model admits a nonsingular 13-parameter Weierstrass-conic
family `(r(t), x(t), y(t))` of degrees `(2, 4, 6)` has a rational residue
primitive for every polynomial numerator `A`.  This module also supplies the
universal field embedding pulling such a residue primitive back into a target
function field along a rational Weierstrass map.

Extracted from the shared Jacobian-residue pipeline common to the accepted
cubic-Jacobian constructions (`data/cycle-three`, `data/holdout-moving-branch`,
`data/mixed-biweight`, and `data/mixed-polar`), building on the shared
`HoldoutCover` and `PolynomialCurves` libraries credited to `fqlx`,
`hodgepodgeconjecture`, `HeadOfNaps`, `benediamond`, and the Lean/Mathlib
contributors.
-/

noncomputable section

namespace WeierstrassJacobian

open ResidueCalculus WeierstrassConic Polynomial
open scoped BigOperators

/-- Coefficient ring in coordinates `(T, c₁, c₂, R, X)`. -/
abbrev Coeff := MvPolynomial (Fin 5) ℂ

/-- Ambient polynomial ring in coordinates `(Y, T, c₁, c₂, R, X)`. -/
abbrev Ambient := MvPolynomial (Fin 6) ℂ

/-- Integral ring of the four independent endpoint/base parameters `(c₁, c₂, r₀, x₀)`. -/
abbrev ParameterRing := MvPolynomial (Fin 4) ℤ

/-- Complex polynomial ring in the four independent parameters. -/
abbrev ComplexParameterRing := MvPolynomial (Fin 4) ℂ

/-- Complex function field in the four independent parameters. -/
abbrev ComplexParameterField := FractionRing ComplexParameterRing

def parameter (i : Fin 4) : ParameterRing := MvPolynomial.X i

def endpoints : Fin 2 → ParameterRing := ![parameter 2, parameter 3]

/-- Indices of `(R, X, Y)` inside ambient coordinates `(Y, T, c₁, c₂, R, X)`. -/
def selectedCoordinate : Fin 3 → Fin 6 := ![4, 5, 0]

lemma finSucc_C (c : ℂ) :
    MvPolynomial.finSuccEquiv ℂ 5 (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) :=
  (MvPolynomial.finSuccEquiv ℂ 5).commutes c

lemma finSucc_rename_succ (p : Coeff) :
    MvPolynomial.finSuccEquiv ℂ 5 (MvPolynomial.rename Fin.succ p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.rename_C, finSucc_C]
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.rename_X, map_mul, hp, MvPolynomial.finSuccEquiv_X_succ,
      ← Polynomial.C_mul]

lemma pderiv_zero_rename_succ (p : Coeff) :
    MvPolynomial.pderiv 0 (MvPolynomial.rename Fin.succ p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.rename_C, MvPolynomial.pderiv_C]
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.rename_X, MvPolynomial.pderiv_mul, hp, zero_mul, zero_add,
      MvPolynomial.pderiv_X, Pi.single_eq_of_ne (Fin.succ_ne_zero i), mul_zero]

@[simp] lemma pderiv_ofNat {σ R : Type*} [CommRing R] (i : σ) (n : ℕ) [n.AtLeastTwo] :
    MvPolynomial.pderiv i (no_index (OfNat.ofNat n) : MvPolynomial σ R) = 0 :=
  (MvPolynomial.pderiv i).map_natCast n

/-! ## Weierstrass hypersurface and its function field -/

/-- An irreducible monic Weierstrass hypersurface `Y^2 - rhs(T, c₁, c₂, R, X)`. -/
structure Target where
  rhs : Coeff
  irreducible : Irreducible (Polynomial.X ^ 2 - Polynomial.C rhs)

namespace Target

/-- Univariate Weierstrass equation `Y^2 - rhs`. -/
def equation (T : Target) : Polynomial Coeff :=
  Polynomial.X ^ 2 - Polynomial.C T.rhs

lemma equation_monic (T : Target) : T.equation.Monic :=
  Polynomial.monic_X_pow_sub_C T.rhs (by decide)

lemma equation_irreducible (T : Target) : Irreducible T.equation :=
  T.irreducible

/-- Six-variable Weierstrass hypersurface `Y^2 - rhs(T, c₁, c₂, R, X)`. -/
def hypersurface (T : Target) : Ambient :=
  MvPolynomial.X 0 ^ 2 - MvPolynomial.rename Fin.succ T.rhs

lemma hypersurface_univariate (T : Target) :
    MvPolynomial.finSuccEquiv ℂ 5 T.hypersurface = T.equation := by
  simp [hypersurface, equation, MvPolynomial.finSuccEquiv_X_zero, finSucc_rename_succ]

lemma normal_polynomial (T : Target) :
    MvPolynomial.pderiv 0 T.hypersurface = 2 * MvPolynomial.X 0 := by
  simp [hypersurface, pderiv_zero_rename_succ, MvPolynomial.pderiv_X]

lemma second_normal_polynomial (T : Target) :
    MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 T.hypersurface) = 2 := by
  have h2 : MvPolynomial.pderiv (0 : Fin 6) (2 : Ambient) = 0 :=
    (MvPolynomial.pderiv 0).map_natCast 2
  rw [normal_polynomial, MvPolynomial.pderiv_mul, h2, zero_mul, zero_add, MvPolynomial.pderiv_X]
  simp

/-- Coordinate ring `ℂ[Y, T, c₁, c₂, R, X] / (Y^2 - rhs)`. -/
abbrev Ring (T : Target) := AdjoinRoot T.equation

instance ring_isDomain (T : Target) : IsDomain T.Ring :=
  AdjoinRoot.isDomain_of_prime T.equation_irreducible.prime

/-- Function field of the Weierstrass hypersurface. -/
abbrev Field (T : Target) := FractionRing T.Ring

instance field_charZero (T : Target) : CharZero T.Field :=
  charZero_of_injective_ringHom (f := algebraMap ℂ T.Field) (algebraMap ℂ T.Field).injective

instance (priority := 2000) field_intAlgebra (T : Target) : Algebra ℤ T.Field :=
  Ring.toIntAlgebra _

def projection (T : Target) : Ambient →+* T.Ring :=
  (AdjoinRoot.mk T.equation).comp (MvPolynomial.finSuccEquiv ℂ 5).toRingHom

lemma projection_surjective (T : Target) : Function.Surjective T.projection :=
  (AdjoinRoot.mk_surjective (g := T.equation)).comp (MvPolynomial.finSuccEquiv ℂ 5).surjective

lemma projection_kernel (T : Target) (p : Ambient) :
    T.projection p = 0 ↔ T.hypersurface ∣ p := by
  change AdjoinRoot.mk T.equation (MvPolynomial.finSuccEquiv ℂ 5 p) = 0 ↔ _
  rw [AdjoinRoot.mk_eq_zero, ← T.hypersurface_univariate]
  exact map_dvd_iff (MvPolynomial.finSuccEquiv ℂ 5)

def residueMap (T : Target) : Ambient →+* T.Field :=
  (algebraMap T.Ring T.Field).comp T.projection

lemma residueMap_kernel (T : Target) (p : Ambient) :
    T.residueMap p = 0 ↔ T.hypersurface ∣ p := by
  constructor
  · intro h
    apply (T.projection_kernel p).mp
    apply IsFractionRing.injective T.Ring T.Field
    simpa only [residueMap, RingHom.comp_apply, map_zero] using h
  · intro h
    change algebraMap T.Ring T.Field (T.projection p) = 0
    rw [(T.projection_kernel p).mpr h, map_zero]

@[simp] lemma residueMap_C (T : Target) (c : ℂ) :
    T.residueMap (MvPolynomial.C c) = algebraMap ℂ T.Field c := by
  change algebraMap T.Ring T.Field
    (AdjoinRoot.mk T.equation (MvPolynomial.finSuccEquiv ℂ 5 (MvPolynomial.C c))) = _
  rw [finSucc_C]
  rfl

lemma normal_ne_zero (T : Target) :
    T.residueMap (integerPartial 0 T.hypersurface) ≠ 0 := by
  intro h
  have hdvd : T.equation ∣ (2 * Polynomial.X : Polynomial Coeff) := by
    have h1 := map_dvd (MvPolynomial.finSuccEquiv ℂ 5).toRingHom ((T.residueMap_kernel _).mp h)
    rw [integerPartial_apply, T.normal_polynomial] at h1
    change MvPolynomial.finSuccEquiv ℂ 5 T.hypersurface ∣
      MvPolynomial.finSuccEquiv ℂ 5 (2 * MvPolynomial.X 0) at h1
    rw [T.hypersurface_univariate, map_mul, map_ofNat, MvPolynomial.finSuccEquiv_X_zero] at h1
    exact h1
  have h2x : (2 * Polynomial.X : Polynomial Coeff) ≠ 0 := by
    intro hz
    have hc := congrArg (fun p : Polynomial Coeff => p.coeff 1) hz
    simp at hc
  have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd h2x
  have hdeg_eq : T.equation.natDegree = 2 := by
    rw [equation, Polynomial.natDegree_X_pow_sub_C]
  have hdeg_2x : (2 * Polynomial.X : Polynomial Coeff).natDegree = 1 := by
    have h2 : (2 : Polynomial Coeff) = Polynomial.C (2 : Coeff) :=
      (map_ofNat (Polynomial.C : Coeff →+* Polynomial Coeff) 2).symm
    rw [h2, Polynomial.natDegree_C_mul_X (2 : Coeff) two_ne_zero]
  omega

/-- Canonical tangent derivations on the Weierstrass function field. -/
def tangent (T : Target) (i : Fin 5) : Derivation ℤ T.Field T.Field :=
  residueTangent (K := T.Field) T.projection T.projection_surjective
    (integerPartial 0) (integerPartial i.succ) T.hypersurface T.projection_kernel T.normal_ne_zero

lemma tangent_apply (T : Target) (i : Fin 5) (p : Ambient) :
    T.tangent i (T.residueMap p) =
      T.residueMap (MvPolynomial.pderiv i.succ p) -
        T.residueMap (MvPolynomial.pderiv i.succ T.hypersurface) /
          T.residueMap (MvPolynomial.pderiv 0 T.hypersurface) *
            T.residueMap (MvPolynomial.pderiv 0 p) :=
  residueTangent_apply (K := T.Field) T.projection T.projection_surjective
    (integerPartial 0) (integerPartial i.succ) T.hypersurface T.projection_kernel T.normal_ne_zero p

/-- Pull back a residue primitive from `T.Field` into any field `E` equipped
with a dominant Weierstrass embedding and coordinate derivations. -/
theorem embed_residue_solution (T : Target) {E : Type*} [_root_.Field E] [CharZero E]
    (constantMap : ℂ →+* E) (passive : Fin 5 → E) (targetY : E)
    (D : Fin 5 → Derivation ℤ E E)
    (htargetY : targetY ≠ 0)
    (hinj : Function.Injective (MvPolynomial.eval₂Hom constantMap passive))
    (hroot : T.equation.eval₂ (MvPolynomial.eval₂Hom constantMap passive) targetY = 0)
    (hconst : ∀ j c, D j (constantMap c) = 0)
    (hpass : ∀ j k, D j (passive k) = if k = j then 1 else 0)
    (A : Ambient) (hA0 : MvPolynomial.pderiv 0 A = 0)
    (hsol : ∃ w : Fin 5 → T.Field,
      residueDivergence T.tangent (T.residueMap (MvPolynomial.pderiv 0 T.hypersurface)) w =
        -(T.residueMap (MvPolynomial.pderiv 0 A) /
            T.residueMap (MvPolynomial.pderiv 0 T.hypersurface) -
          T.residueMap A *
            T.residueMap (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 T.hypersurface)) /
            (T.residueMap (MvPolynomial.pderiv 0 T.hypersurface)) ^ 2)) :
    ∃ w : Fin 5 → E,
      residueDivergence D (2 * targetY) w =
        MvPolynomial.eval₂Hom constantMap (Fin.cons targetY passive) A / (2 * targetY ^ 2) := by
  let coeffMap : Coeff →+* E := MvPolynomial.eval₂Hom constantMap passive
  let ringMap : T.Ring →+* E := AdjoinRoot.lift (f := T.equation) coeffMap targetY hroot
  have hringInj : Function.Injective ringMap :=
    monic_root_embedding_injective T.equation T.equation_monic T.equation_irreducible
      coeffMap hinj targetY hroot
  let fieldMap : T.Field →+* E := IsFractionRing.lift hringInj
  let coords : Fin 6 → E := Fin.cons targetY passive
  let ev : Ambient →+* E := MvPolynomial.eval₂Hom constantMap coords
  have hfield_res : ∀ p : Ambient, fieldMap (T.residueMap p) = ev p := by
    have hm : fieldMap.comp T.residueMap = ev := by
      apply MvPolynomial.ringHom_ext
      · intro z
        change fieldMap (algebraMap T.Ring T.Field
          (AdjoinRoot.mk T.equation (MvPolynomial.finSuccEquiv ℂ 5 (MvPolynomial.C z)))) = _
        rw [IsFractionRing.lift_algebraMap hringInj, finSucc_C]
        simp only [ev, MvPolynomial.eval₂Hom_C]
        change AdjoinRoot.lift coeffMap targetY hroot (AdjoinRoot.of _ (MvPolynomial.C z)) =
          constantMap z
        rw [AdjoinRoot.lift_of]
        simp [coeffMap]
      · intro i
        change fieldMap (algebraMap T.Ring T.Field
          (AdjoinRoot.mk T.equation (MvPolynomial.finSuccEquiv ℂ 5 (MvPolynomial.X i)))) = _
        rw [IsFractionRing.lift_algebraMap hringInj]
        refine Fin.cases ?_ (fun j => ?_) i
        · rw [MvPolynomial.finSuccEquiv_X_zero]
          simp [ringMap, ev, coords]
        · rw [MvPolynomial.finSuccEquiv_X_succ]
          change AdjoinRoot.lift coeffMap targetY hroot (AdjoinRoot.of _ (MvPolynomial.X j)) = _
          rw [AdjoinRoot.lift_of]
          simp [coeffMap, ev, coords]
    exact fun p => RingHom.congr_fun hm p
  have hev_hyp : ev T.hypersurface = 0 := by
    rw [← hfield_res, (T.residueMap_kernel _).mpr (dvd_refl _), map_zero]
  have hev_norm : ev (MvPolynomial.pderiv 0 T.hypersurface) = 2 * targetY := by
    rw [T.normal_polynomial]
    simp [ev, coords]
  have hev_norm2 : ev (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 T.hypersurface)) = 2 := by
    rw [T.second_normal_polynomial]
    simp [ev]
  have hderiv_ev : ∀ (j : Fin 5) (p : Ambient),
      D j (ev p) = ev (MvPolynomial.pderiv 0 p) * D j targetY + ev (MvPolynomial.pderiv j.succ p) := by
    intro j p
    rw [show ev = MvPolynomial.eval₂Hom constantMap coords from rfl,
      derivation_eval₂_chain (D j) constantMap coords (hconst j)]
    simp [Fin.sum_univ_succ, coords, hpass, mul_ite]
  have hderiv_Y : ∀ j : Fin 5,
      D j targetY = -ev (MvPolynomial.pderiv j.succ T.hypersurface) / (2 * targetY) := by
    intro j
    have h := congrArg (D j) hev_hyp
    rw [map_zero, hderiv_ev, hev_norm] at h
    field_simp [htargetY]
    linear_combination h
  have hcompat : ∀ (j : Fin 5) (z : T.Field), D j (fieldMap z) = fieldMap (T.tangent j z) := by
    intro j z
    have hpoly (p : Ambient) :
        D j (fieldMap (T.residueMap p)) = fieldMap (T.tangent j (T.residueMap p)) := by
      rw [hfield_res, hderiv_ev, hderiv_Y, T.tangent_apply]
      simp only [map_sub, map_mul, map_div₀, hfield_res, hev_norm]
      ring
    exact derivation_intertwines_quotient_fraction T.projection T.projection_surjective fieldMap
      (T.tangent j) (D j) (fun c => hpoly (MvPolynomial.C c)) (fun i => hpoly (MvPolynomial.X i)) z
  obtain ⟨w, hw⟩ := hsol
  refine ⟨fun i => fieldMap (w i), ?_⟩
  have hmap := residueDivergence_map fieldMap T.tangent D hcompat
    (T.residueMap (MvPolynomial.pderiv 0 T.hypersurface)) w
  rw [hw] at hmap
  simp only [map_div₀, map_mul, map_pow, hfield_res, hev_norm, hev_norm2,
    hA0, map_zero, zero_div, zero_sub, neg_neg] at hmap
  rw [hmap]
  field_simp [htargetY]
  ring

end Target

/-! ## Generic Weierstrass-conic lift -/

/-- An integral 13-equation Weierstrass-conic incidence whose Jacobian-localized
ring is nontrivial (typically certified by a nonsingular finite-field seed). -/
structure ConicLift where
  genericEquations : Fin 13 → MvPolynomial (Fin 13) ParameterRing
  nontrivial : Nontrivial (SquareEtaleRing genericEquations)

/-- Construct a `ConicLift` from a nonsingular special-fiber solution over any
nontrivial commutative ring `S`. -/
def ConicLift.ofSeed {S : Type*} [CommRing S] [Nontrivial S]
    (genericEquations : Fin 13 → MvPolynomial (Fin 13) ParameterRing)
    (seedMap : ParameterRing →+* S) (seed : Fin 13 → S)
    (hseed : ∀ i, MvPolynomial.eval₂Hom seedMap seed (genericEquations i) = 0)
    (hjac : IsUnit (Matrix.det (fun i j : Fin 13 =>
      MvPolynomial.eval₂Hom seedMap seed (MvPolynomial.pderiv i (genericEquations j))))) :
    ConicLift :=
  letI : Algebra ParameterRing S := seedMap.toAlgebra
  ⟨genericEquations, square_system_jacobian_nontrivial genericEquations seed hseed hjac⟩

def complexParameterMap : ParameterRing →+* ComplexParameterField :=
  (algebraMap ComplexParameterRing ComplexParameterField).comp
    (MvPolynomial.map (Int.castRingHom ℂ))

lemma complexParameterMap_injective : Function.Injective complexParameterMap :=
  (IsFractionRing.injective ComplexParameterRing ComplexParameterField).comp
    (MvPolynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective)

namespace ConicLift

local instance (priority := 2000) complexParameterField_intAlgebra :
    Algebra ℤ ComplexParameterField :=
  Ring.toIntAlgebra _

instance complexParameterAlgebra : Algebra ParameterRing ComplexParameterField :=
  complexParameterMap.toAlgebra

instance (priority := 2000) complexParameterModule : Module ParameterRing ComplexParameterField :=
  Algebra.toModule

instance (priority := 2000) complexParameterSMul : SMul ParameterRing ComplexParameterField :=
  complexParameterModule.toSMul

theorem generic_factor_exists (L : ConicLift) :
    ∃ I : Ideal (SquareGenericAlgebra ComplexParameterField L.genericEquations),
      I.IsMaximal ∧ Module.Finite ComplexParameterField
        ((SquareGenericAlgebra ComplexParameterField L.genericEquations) ⧸ I) := by
  have : Nontrivial (SquareEtaleRing L.genericEquations) := L.nontrivial
  obtain ⟨I, hI, hfin, _, _, _⟩ :=
    squareGeneric_exists_fieldFactor (K := ComplexParameterField) L.genericEquations
      complexParameterMap_injective
  exact ⟨I, hI, hfin⟩

abbrev GenericIncidence (L : ConicLift) :=
  SquareGenericAlgebra ComplexParameterField L.genericEquations

instance (priority := 2000) genericIncidence_module (L : ConicLift) :
    Module ComplexParameterField L.GenericIncidence :=
  Algebra.toModule

instance (priority := 2000) genericIncidence_smul (L : ConicLift) :
    SMul ComplexParameterField L.GenericIncidence :=
  (genericIncidence_module L).toSMul

def coefficientFactor (L : ConicLift) : Ideal L.GenericIncidence :=
  Classical.choose L.generic_factor_exists

instance coefficientFactor_maximal (L : ConicLift) : L.coefficientFactor.IsMaximal :=
  (Classical.choose_spec L.generic_factor_exists).1

abbrev CoefficientField (L : ConicLift) := L.GenericIncidence ⧸ L.coefficientFactor

instance coefficientField_field (L : ConicLift) : Field L.CoefficientField :=
  Ideal.Quotient.field _

instance (priority := 2000) coefficientField_module (L : ConicLift) :
    Module ComplexParameterField L.CoefficientField :=
  Algebra.toModule

instance (priority := 2000) coefficientField_smul (L : ConicLift) :
    SMul ComplexParameterField L.CoefficientField :=
  (coefficientField_module L).toSMul

instance coefficientField_finite (L : ConicLift) :
    Module.Finite ComplexParameterField L.CoefficientField :=
  (Classical.choose_spec L.generic_factor_exists).2

instance coefficientField_charZero (L : ConicLift) : CharZero L.CoefficientField :=
  charZero_of_injective_ringHom (f := algebraMap ComplexParameterField L.CoefficientField)
    (algebraMap ComplexParameterField L.CoefficientField).injective

instance (priority := 2000) coefficientField_intAlgebra (L : ConicLift) :
    Algebra ℤ L.CoefficientField :=
  Ring.toIntAlgebra _

instance coefficientField_parameterAlgebra (L : ConicLift) :
    Algebra ParameterRing L.CoefficientField :=
  ((algebraMap ComplexParameterField L.CoefficientField).comp
    (algebraMap ParameterRing ComplexParameterField)).toAlgebra

instance (priority := 2000) coefficientField_parameterModule (L : ConicLift) :
    Module ParameterRing L.CoefficientField :=
  Algebra.toModule

instance (priority := 2000) coefficientField_parameterSMul (L : ConicLift) :
    SMul ParameterRing L.CoefficientField :=
  (coefficientField_parameterModule L).toSMul

instance coefficientField_parameterTower (L : ConicLift) :
    IsScalarTower ParameterRing ComplexParameterField L.CoefficientField :=
  IsScalarTower.of_algebraMap_eq (R := ParameterRing) (S := ComplexParameterField)
    (A := L.CoefficientField) (fun _ => rfl)

def coefficients (L : ConicLift) : Fin 13 → L.CoefficientField :=
  squareGenericCoordinates L.genericEquations L.coefficientFactor

lemma coefficients_solution (L : ConicLift) (i : Fin 13) :
    MvPolynomial.aeval L.coefficients (L.genericEquations i) = 0 :=
  squareGeneric_solution L.genericEquations L.coefficientFactor i

lemma poly_eq_zero_of_coeffs (L : ConicLift) (P : Polynomial L.CoefficientField)
    (hcoeff : ∀ i : Fin 13,
      P.coeff i.val = MvPolynomial.aeval L.coefficients (L.genericEquations i))
    (hdeg : P.natDegree ≤ 12) : P = 0 := by
  ext n
  rw [Polynomial.coeff_zero]
  by_cases hn : n < 13
  · rw [hcoeff ⟨n, hn⟩, L.coefficients_solution]
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega))

def scalarParameter (L : ConicLift) (i : Fin 4) : L.CoefficientField :=
  algebraMap ParameterRing L.CoefficientField (parameter i)

def conicCurve (L : ConicLift) : Fin 3 → Polynomial L.CoefficientField :=
  curveEval endpoints (algebraMap ParameterRing L.CoefficientField) L.coefficients

def parameterMap (L : ConicLift) : ComplexParameterRing →+* L.CoefficientField :=
  (algebraMap ComplexParameterField L.CoefficientField).comp
    (algebraMap ComplexParameterRing ComplexParameterField)

lemma parameterMap_injective (L : ConicLift) : Function.Injective L.parameterMap :=
  (algebraMap ComplexParameterField L.CoefficientField).injective.comp
    (IsFractionRing.injective ComplexParameterRing ComplexParameterField)

def constantMap (L : ConicLift) : ℂ →+* L.CoefficientField :=
  L.parameterMap.comp MvPolynomial.C

instance coefficientField_complexAlgebra (L : ConicLift) : Algebra ℂ L.CoefficientField :=
  L.constantMap.toAlgebra

instance (priority := 2000) coefficientField_complexModule (L : ConicLift) :
    Module ℂ L.CoefficientField :=
  Algebra.toModule

instance (priority := 2000) coefficientField_complexSMul (L : ConicLift) :
    SMul ℂ L.CoefficientField :=
  (coefficientField_complexModule L).toSMul

instance coefficientField_complexTower (L : ConicLift) :
    IsScalarTower ℂ ComplexParameterField L.CoefficientField :=
  IsScalarTower.of_algebraMap_eq (R := ℂ) (S := ComplexParameterField)
    (A := L.CoefficientField) (fun _ => rfl)

lemma parameterMap_X (L : ConicLift) (i : Fin 4) :
    L.parameterMap (MvPolynomial.X i) = L.scalarParameter i := by
  change algebraMap ComplexParameterField L.CoefficientField
      (algebraMap ComplexParameterRing ComplexParameterField (MvPolynomial.X i)) =
    algebraMap ComplexParameterField L.CoefficientField
      (algebraMap ComplexParameterRing ComplexParameterField
        (MvPolynomial.map (Int.castRingHom ℂ) (MvPolynomial.X i)))
  rw [MvPolynomial.map_X]

lemma conicCurve_endpoint_r (L : ConicLift) :
    (L.conicCurve 0).coeff 0 = L.scalarParameter 2 := by
  rw [conicCurve, curveEval_eq_valueCurve]
  simp [valueCurve, endpoints, scalarParameter]

lemma conicCurve_endpoint_x (L : ConicLift) :
    (L.conicCurve 1).coeff 0 = L.scalarParameter 3 := by
  rw [conicCurve, curveEval_eq_valueCurve]
  simp [valueCurve, endpoints, scalarParameter]

/-- Six ambient coordinates `(Y, T, c₁, c₂, R, X)` along the generic conic. -/
def fullCurve (L : ConicLift) : Fin 6 → Polynomial L.CoefficientField :=
  ![L.conicCurve 2, X, C (L.scalarParameter 0), C (L.scalarParameter 1),
    L.conicCurve 0, L.conicCurve 1]

lemma fullCurve_time (L : ConicLift) : L.fullCurve 1 = X := rfl

lemma fullCurve_endpoint (L : ConicLift) (i : Fin 4) :
    (L.fullCurve i.succ.succ).coeff 0 = L.scalarParameter i := by
  fin_cases i <;> simp [fullCurve, conicCurve_endpoint_r, conicCurve_endpoint_x]

def remainingCurveMap (L : ConicLift) : ComplexParameterRing →+* Polynomial L.CoefficientField :=
  MvPolynomial.eval₂Hom (C.comp L.constantMap)
    ![C (L.scalarParameter 0), C (L.scalarParameter 1), L.conicCurve 0, L.conicCurve 1]

lemma remainingCurveMap_constant (L : ConicLift) :
    constantCoeff.comp L.remainingCurveMap = L.parameterMap := by
  apply MvPolynomial.ringHom_ext
  · intro z
    simp [remainingCurveMap, constantMap]
  · intro i
    simp only [RingHom.comp_apply, remainingCurveMap, MvPolynomial.eval₂Hom_X',
      Polynomial.constantCoeff_apply, parameterMap_X]
    fin_cases i <;> simp [conicCurve_endpoint_r, conicCurve_endpoint_x]

def coefficientMap (L : ConicLift) : Coeff →+* Polynomial L.CoefficientField :=
  (Polynomial.eval₂RingHom L.remainingCurveMap X).comp (MvPolynomial.finSuccEquiv ℂ 4).toRingHom

lemma coefficientMap_injective (L : ConicLift) : Function.Injective L.coefficientMap := by
  have hconst : Function.Injective (constantCoeff.comp L.remainingCurveMap) := by
    rw [remainingCurveMap_constant]
    exact L.parameterMap_injective
  have h := polynomial_family_injective L.remainingCurveMap hconst 1 one_ne_zero
  simp only [Polynomial.C_1, one_mul] at h
  exact h.comp (MvPolynomial.finSuccEquiv ℂ 4).injective

@[simp] lemma coefficientMap_C (L : ConicLift) (z : ℂ) :
    L.coefficientMap (MvPolynomial.C z) = C (L.constantMap z) := by
  simp [coefficientMap, MvPolynomial.finSuccEquiv_apply, remainingCurveMap]

@[simp] lemma coefficientMap_X (L : ConicLift) (i : Fin 5) :
    L.coefficientMap (MvPolynomial.X i) = L.fullCurve i.succ := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [coefficientMap, MvPolynomial.finSuccEquiv_X_zero, fullCurve]
  · change (Polynomial.eval₂RingHom L.remainingCurveMap X)
      (MvPolynomial.finSuccEquiv ℂ 4 (MvPolynomial.X j.succ)) = _
    rw [MvPolynomial.finSuccEquiv_X_succ]
    change Polynomial.eval₂ L.remainingCurveMap X (C (MvPolynomial.X j)) = _
    rw [Polynomial.eval₂_C]
    simp only [remainingCurveMap, MvPolynomial.eval₂Hom_X']
    fin_cases j <;> rfl

def polynomialEval (L : ConicLift) : Ambient →+* Polynomial L.CoefficientField :=
  MvPolynomial.eval₂Hom (C.comp L.constantMap) L.fullCurve

@[simp] lemma polynomialEval_C (L : ConicLift) (z : ℂ) :
    L.polynomialEval (MvPolynomial.C z) = C (L.constantMap z) := by
  simp [polynomialEval]

@[simp] lemma polynomialEval_X (L : ConicLift) (i : Fin 6) :
    L.polynomialEval (MvPolynomial.X i) = L.fullCurve i := by
  simp [polynomialEval]

lemma polynomialEval_rename_succ (L : ConicLift) (p : Coeff) :
    L.polynomialEval (MvPolynomial.rename Fin.succ p) = L.coefficientMap p := by
  have hm : L.polynomialEval.comp (MvPolynomial.rename Fin.succ).toRingHom = L.coefficientMap := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp [polynomialEval_C, coefficientMap_C]
    · intro i
      simp [polynomialEval_X, coefficientMap_X]
  exact RingHom.congr_fun hm p

lemma eq_zero_of_nat_mul_eq_zero (L : ConicLift) (scale : ℕ) (hscale : (scale : ℂ) ≠ 0)
    {p : Polynomial L.CoefficientField}
    (h : (scale : Polynomial L.CoefficientField) * p = 0) : p = 0 := by
  have hs0 : scale ≠ 0 := by
    intro hz
    exact hscale (by simp [hz])
  have hs : (scale : Polynomial L.CoefficientField) ≠ 0 := Nat.cast_ne_zero.mpr hs0
  exact (mul_eq_zero.mp h).resolve_left hs

def parameterDerivation (i : Fin 4) :
    Derivation ℤ ComplexParameterField ComplexParameterField :=
  extendRingDerivation (P := ComplexParameterRing) (L := ComplexParameterField)
    (integerPartial (R := ℂ) i)

def coefficientDerivation (L : ConicLift) (i : Fin 4) :
    Derivation ℤ L.CoefficientField L.CoefficientField :=
  extendFiniteDerivation (L := L.CoefficientField) (parameterDerivation i)

lemma coefficientDerivation_parameterMap (L : ConicLift) (i : Fin 4) (p : ComplexParameterRing) :
    L.coefficientDerivation i (L.parameterMap p) = L.parameterMap (integerPartial i p) := by
  simp only [parameterMap, RingHom.comp_apply, coefficientDerivation,
    extendFiniteDerivation_apply, parameterDerivation]
  exact congrArg _ (extendRingDerivation_apply (L := ComplexParameterField)
    (integerPartial (R := ℂ) i) p)

lemma coefficientDerivation_parameter (L : ConicLift) (i j : Fin 4) :
    L.coefficientDerivation i (L.scalarParameter j) = if j = i then 1 else 0 := by
  rw [← parameterMap_X, coefficientDerivation_parameterMap]
  simp [integerPartial_apply, MvPolynomial.pderiv_X, Pi.single_apply, apply_ite]

lemma coefficientDerivation_constant (L : ConicLift) (i : Fin 4) (c : ℂ) :
    L.coefficientDerivation i (L.constantMap c) = 0 := by
  change L.coefficientDerivation i (L.parameterMap (MvPolynomial.C c)) = 0
  rw [coefficientDerivation_parameterMap]
  simp

lemma coefficientDerivations_commute (L : ConicLift) (i j : Fin 4) :
    Function.Commute (L.coefficientDerivation i) (L.coefficientDerivation j) :=
  extendFiniteDerivation_commute (L := L.CoefficientField) _ _
    (extendRingDerivation_commute (L := ComplexParameterField)
      (integerPartial (R := ℂ) i) (integerPartial (R := ℂ) j)
      (integerPartials_commute i j))

def polynomialDerivation (L : ConicLift) :
    Fin 5 → Derivation ℤ (Polynomial L.CoefficientField) (Polynomial L.CoefficientField) :=
  Fin.cases timePolynomialDerivation (fun j => coefficientPolynomialDerivation (L.coefficientDerivation j))

lemma polynomialDerivations_commute (L : ConicLift) (i j : Fin 5) :
    Function.Commute (L.polynomialDerivation i) (L.polynomialDerivation j) := by
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j
    · intro _; rfl
    · exact time_coefficientPolynomialDerivation_commute _
  · refine Fin.cases ?_ (fun j => ?_) j
    · exact (time_coefficientPolynomialDerivation_commute _).symm
    · exact coefficientPolynomialDerivation_commute _ _ (L.coefficientDerivations_commute i j)

end ConicLift

/-! ## Master residue-primitive theorem -/

private lemma conicNormal_basis_coeff_zero {K : Type*} [CommRing K]
    (u : Fin 13 → K) (i : Fin 3) (hi : i ≠ 2) (j : Fin 13) :
    (C (u j) * (Pi.single (slotCoordinate j) (X ^ slotDegree j) : Fin 3 → Polynomial K) i).coeff 0 = 0 := by
  fin_cases j <;> fin_cases i
  all_goals
    first
    | exact absurd rfl hi
    | simp [slotCoordinate, slotDegree, Polynomial.coeff_X_pow]

private theorem exists_normal_and_det (T : Target) (L : ConicLift)
    (scale : ℕ) (hscale : (scale : ℂ) ≠ 0)
    (hjac : ∀ i j : Fin 13,
      MvPolynomial.aeval L.coefficients (MvPolynomial.pderiv j (L.genericEquations i)) =
        ((scale : Polynomial L.CoefficientField) *
          L.polynomialEval (MvPolynomial.pderiv (selectedCoordinate (slotCoordinate j)) T.hypersurface) *
          X ^ slotDegree j).coeff i.val)
    (hdeg : ∀ j : Fin 13,
      ((scale : Polynomial L.CoefficientField) *
        L.polynomialEval (MvPolynomial.pderiv (selectedCoordinate (slotCoordinate j)) T.hypersurface) *
        X ^ slotDegree j).natDegree < 13) :
    ∃ normal : Fin 6 → Polynomial L.CoefficientField,
      (∑ i : Fin 6, L.polynomialEval (MvPolynomial.pderiv i T.hypersurface) * normal i) = 1 ∧
      (Matrix.of (fun i : Fin 6 =>
        Fin.cases (normal i) (fun j => L.polynomialDerivation j (L.fullCurve i)))).det ≠ 0 := by
  have : Nontrivial (SquareEtaleRing L.genericEquations) := L.nontrivial
  let conicGrad : Fin 3 → Polynomial L.CoefficientField := fun j =>
    (scale : Polynomial L.CoefficientField) *
      L.polynomialEval (MvPolynomial.pderiv (selectedCoordinate j) T.hypersurface)
  let conicJac : Matrix (Fin 13) (Fin 13) L.CoefficientField := fun i j =>
    (conicGrad (slotCoordinate j) * X ^ slotDegree j).coeff i.val
  have hjac_unit : IsUnit conicJac.det := by
    have hm : (fun i j : Fin 13 => MvPolynomial.aeval L.coefficients
        (MvPolynomial.pderiv i (L.genericEquations j))) = conicJac.transpose := by
      funext i j
      exact hjac j i
    have h := squareGeneric_jacobian L.genericEquations L.coefficientFactor
    change IsUnit (Matrix.det (fun i j => MvPolynomial.aeval L.coefficients
      (MvPolynomial.pderiv i (L.genericEquations j)))) at h
    rw [hm, Matrix.det_transpose] at h
    exact h
  obtain ⟨u, hu⟩ := full_polynomial_combination_one (by decide : 0 < 13)
    (fun j => conicGrad (slotCoordinate j) * X ^ slotDegree j) hdeg hjac_unit
  let basisV : Fin 13 → Fin 3 → Polynomial L.CoefficientField :=
    fun j => Pi.single (slotCoordinate j) (X ^ slotDegree j)
  let conicNormal : Fin 3 → Polynomial L.CoefficientField :=
    fun i => 0 + ∑ j, C (u j) * basisV j i
  have hconic_pair : polynomialPairing conicGrad conicNormal = 1 := by
    have hp (j : Fin 13) : polynomialPairing conicGrad (basisV j) =
        conicGrad (slotCoordinate j) * X ^ slotDegree j := by
      simp [basisV, polynomialPairing, Pi.single_apply]
    rw [polynomialPairing_affine]
    have hz : polynomialPairing conicGrad (fun _ : Fin 3 => 0) = 0 := by
      simp [polynomialPairing]
    rw [hz, zero_add]
    simpa only [hp] using hu
  have hconic_zero (i : Fin 3) (hi : i ≠ 2) : (conicNormal i).coeff 0 = 0 := by
    simp [conicNormal, basisV, conicNormal_basis_coeff_zero u i hi]
  have hconic_nz : (conicNormal 2).coeff 0 ≠ 0 := by
    have hp := congrArg (Polynomial.constantCoeff : Polynomial L.CoefficientField →+* L.CoefficientField)
      hconic_pair
    unfold polynomialPairing at hp
    rw [map_sum, map_one] at hp
    simp only [map_mul, Polynomial.constantCoeff_apply, Fin.sum_univ_three,
      hconic_zero 0 (by decide), hconic_zero 1 (by decide), mul_zero, zero_add] at hp
    intro h0
    rw [h0, mul_zero] at hp
    exact zero_ne_one hp
  let fullNormal : Fin 6 → Polynomial L.CoefficientField :=
    ![conicNormal 2, 0, 0, 0, conicNormal 0, conicNormal 1]
  have hfull_const (i : Fin 6) :
      (fullNormal i).coeff 0 = if i = 0 then (conicNormal 2).coeff 0 else 0 := by
    fin_cases i <;> simp [fullNormal, hconic_zero]
  refine ⟨fun i => (scale : Polynomial L.CoefficientField) * fullNormal i, ?_, ?_⟩
  · have hp := hconic_pair
    simp only [polynomialPairing, conicGrad, selectedCoordinate, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hp
    simp only [fullNormal, Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_zero, add_zero]
    linear_combination hp
  · let evalMat : Matrix (Fin 6) (Fin 6) (Polynomial L.CoefficientField) :=
      fun i => Fin.cases ((scale : Polynomial L.CoefficientField) * fullNormal i)
        (fun j => L.polynomialDerivation j (L.fullCurve i))
    have hconst : evalMat.det.coeff 0 = (scale : L.CoefficientField) * (conicNormal 2).coeff 0 := by
      calc
        _ = Matrix.det (fun i j => (evalMat i j).coeff 0) :=
          (constantCoeff : Polynomial L.CoefficientField →+* L.CoefficientField).map_det _
        _ = _ := by
          apply endpoint_det
          · intro i
            change ((scale : Polynomial L.CoefficientField) * fullNormal i).coeff 0 = _
            rw [← constantCoeff_apply, map_mul, map_natCast, constantCoeff_apply, hfull_const]
            split_ifs <;> simp
          · change (timePolynomialDerivation (L.fullCurve 1)).coeff 0 = 1
            rw [ConicLift.fullCurve_time, timePolynomialDerivation_apply]
            simp
          · intro j
            change (coefficientPolynomialDerivation (L.coefficientDerivation j)
              (L.fullCurve 1)).coeff 0 = 0
            rw [ConicLift.fullCurve_time, coefficientPolynomialDerivation_coeff]
            simp
          · intro i j
            change (coefficientPolynomialDerivation (L.coefficientDerivation j)
              (L.fullCurve i.succ.succ)).coeff 0 = if i = j then 1 else 0
            rw [coefficientPolynomialDerivation_coeff, L.fullCurve_endpoint,
              L.coefficientDerivation_parameter]
    intro h0
    change evalMat.det = 0 at h0
    rw [h0, Polynomial.coeff_zero] at hconst
    have hscale_ne : (scale : L.CoefficientField) ≠ 0 := by
      intro hs
      have h1 : L.constantMap (scale : ℂ) = 0 := by simpa using hs
      exact hscale (L.constantMap.injective (h1.trans (map_zero _).symm))
    exact (mul_ne_zero hscale_ne hconic_nz) hconst.symm

abbrev ConicFunctionField (L : ConicLift) := FractionRing (Polynomial L.CoefficientField)

local instance (priority := 2000) conicFunctionField_intAlgebra (L : ConicLift) :
    Algebra ℤ (ConicFunctionField L) :=
  Ring.toIntAlgebra _

private lemma parameterField_trdeg : Algebra.trdeg ℂ ComplexParameterField = 4 := by
  rw [fractionRing_trdeg, MvPolynomial.trdeg_of_isDomain]
  simp

private instance parameterField_essFiniteType : Algebra.EssFiniteType ℂ ComplexParameterField :=
  fractionRing_essFiniteType ℂ ComplexParameterRing

private lemma conicFunctionField_trdeg (L : ConicLift) :
    Algebra.trdeg ℂ (ConicFunctionField L) = 5 := by
  rw [polynomial_fractionRing_trdeg ℂ ComplexParameterField, parameterField_trdeg]
  norm_num

private instance conicFunctionField_essFiniteType (L : ConicLift) :
    Algebra.EssFiniteType ℂ (ConicFunctionField L) :=
  polynomial_fractionRing_essFiniteType ℂ ComplexParameterField L.CoefficientField

private lemma targetField_trdeg (T : Target) : Algebra.trdeg ℂ T.Field = 5 := by
  apply monic_hypersurface_field_trdeg T.equation T.equation_monic
  exact ne_of_gt (T.equation_monic.degree_pos_of_not_isUnit T.equation_irreducible.not_isUnit)

private def fieldCoord (L : ConicLift) (i : Fin 6) : ConicFunctionField L :=
  algebraMap (Polynomial L.CoefficientField) (ConicFunctionField L) (L.fullCurve i)

private def fieldCoeffMap (L : ConicLift) : Coeff →+* ConicFunctionField L :=
  (algebraMap (Polynomial L.CoefficientField) (ConicFunctionField L)).comp L.coefficientMap

private lemma fieldCoeffMap_injective (L : ConicLift) : Function.Injective (fieldCoeffMap L) :=
  (IsFractionRing.injective (Polynomial L.CoefficientField) (ConicFunctionField L)).comp
    L.coefficientMap_injective

private lemma conic_field_root (T : Target) (L : ConicLift)
    (hroot : L.polynomialEval T.hypersurface = 0) :
    T.equation.eval₂ (fieldCoeffMap L) (fieldCoord L 0) = 0 := by
  have hpoly : T.equation.eval₂ L.coefficientMap (L.fullCurve 0) = 0 := by
    rw [Target.equation, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C, ← L.polynomialEval_rename_succ]
    simpa [Target.hypersurface] using hroot
  have h := congrArg (algebraMap (Polynomial L.CoefficientField) (ConicFunctionField L)) hpoly
  rw [map_zero, Polynomial.hom_eval₂] at h
  exact h

private def targetRingMap (T : Target) (L : ConicLift)
    (hroot : L.polynomialEval T.hypersurface = 0) : T.Ring →+* ConicFunctionField L :=
  AdjoinRoot.lift (f := T.equation) (fieldCoeffMap L) (fieldCoord L 0) (conic_field_root T L hroot)

private lemma targetRingMap_injective (T : Target) (L : ConicLift)
    (hroot : L.polynomialEval T.hypersurface = 0) :
    Function.Injective (targetRingMap T L hroot) :=
  monic_root_embedding_injective T.equation T.equation_monic T.equation_irreducible
    (fieldCoeffMap L) (fieldCoeffMap_injective L) (fieldCoord L 0) (conic_field_root T L hroot)

private def targetFieldMap (T : Target) (L : ConicLift)
    (hroot : L.polynomialEval T.hypersurface = 0) : T.Field →+* ConicFunctionField L :=
  IsFractionRing.lift (targetRingMap_injective T L hroot)

private lemma targetFieldMap_ring (T : Target) (L : ConicLift)
    (hroot : L.polynomialEval T.hypersurface = 0) (r : T.Ring) :
    targetFieldMap T L hroot (algebraMap T.Ring T.Field r) = targetRingMap T L hroot r :=
  IsFractionRing.lift_algebraMap (targetRingMap_injective T L hroot) r

private lemma targetFieldMap_complex (T : Target) (L : ConicLift)
    (hroot : L.polynomialEval T.hypersurface = 0) (z : ℂ) :
    targetFieldMap T L hroot (algebraMap ℂ T.Field z) = algebraMap ℂ (ConicFunctionField L) z := by
  change targetFieldMap T L hroot (algebraMap T.Ring T.Field
    (AdjoinRoot.of T.equation (MvPolynomial.C z))) = _
  rw [targetFieldMap_ring]
  change AdjoinRoot.lift _ _ _ (AdjoinRoot.of T.equation (MvPolynomial.C z)) = _
  rw [AdjoinRoot.lift_of]
  simp only [fieldCoeffMap, RingHom.comp_apply, ConicLift.coefficientMap_C]
  rfl

private def fieldEval (L : ConicLift) : Ambient →+* ConicFunctionField L :=
  (algebraMap (Polynomial L.CoefficientField) (ConicFunctionField L)).comp L.polynomialEval

private lemma fieldEval_X (L : ConicLift) (i : Fin 6) :
    fieldEval L (MvPolynomial.X i) = fieldCoord L i := by
  simp [fieldEval, fieldCoord]

private lemma fieldEval_C (L : ConicLift) (z : ℂ) :
    fieldEval L (MvPolynomial.C z) =
      algebraMap L.CoefficientField (ConicFunctionField L) (L.constantMap z) := by
  simp only [fieldEval, RingHom.comp_apply, ConicLift.polynomialEval_C]
  rfl

private def sourceDeriv (L : ConicLift) (i : Fin 5) :
    Derivation ℤ (ConicFunctionField L) (ConicFunctionField L) :=
  extendRingDerivation (P := Polynomial L.CoefficientField) (L := ConicFunctionField L)
    (L.polynomialDerivation i)

private lemma sourceDeriv_polynomial (L : ConicLift) (i : Fin 5)
    (p : Polynomial L.CoefficientField) :
    sourceDeriv L i (algebraMap (Polynomial L.CoefficientField) (ConicFunctionField L) p) =
      algebraMap (Polynomial L.CoefficientField) (ConicFunctionField L)
        (L.polynomialDerivation i p) :=
  extendRingDerivation_apply _ p

private lemma sourceDeriv_commute (L : ConicLift) (i j : Fin 5) :
    Function.Commute (sourceDeriv L i) (sourceDeriv L j) :=
  extendRingDerivation_commute (L := ConicFunctionField L) _ _ (L.polynomialDerivations_commute i j)

private lemma sourceDeriv_base (L : ConicLift) (i : Fin 5) (z : ℂ) :
    sourceDeriv L i (algebraMap L.CoefficientField (ConicFunctionField L) (L.constantMap z)) = 0 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact curveTimeDerivation_coefficient _
  · change curveCoefficientDerivation (L.coefficientDerivation j)
      (algebraMap L.CoefficientField (ConicFunctionField L) (L.constantMap z)) = 0
    simp [L.coefficientDerivation_constant]

private lemma sourceDeriv_eval_range (L : ConicLift) (i : Fin 5) (x : ConicFunctionField L)
    (hx : x ∈ (Polynomial.eval₂RingHom (algebraMap L.CoefficientField (ConicFunctionField L))
      (curveTime (E := L.CoefficientField))).range) :
    sourceDeriv L i x ∈ (Polynomial.eval₂RingHom
      (algebraMap L.CoefficientField (ConicFunctionField L))
      (curveTime (E := L.CoefficientField))).range := by
  rw [curvePolynomial_eval₂] at hx ⊢
  exact extendRingDerivation_mem_range _ x hx

section ConicDescent
variable (T : Target) (L : ConicLift) [hr : Fact (L.polynomialEval T.hypersurface = 0)]

local instance conicTargetAlgebra : Algebra T.Field (ConicFunctionField L) :=
  (targetFieldMap T L hr.out).toAlgebra

local instance (priority := 2000) conicTargetModule : Module T.Field (ConicFunctionField L) :=
  Algebra.toModule

local instance (priority := 2000) conicTargetSMul : SMul T.Field (ConicFunctionField L) :=
  (conicTargetModule T L).toSMul

local instance conicTargetTower : IsScalarTower ℂ T.Field (ConicFunctionField L) :=
  IsScalarTower.of_algebraMap_eq (R := ℂ) (S := T.Field) (A := ConicFunctionField L)
    (fun z => (targetFieldMap_complex T L hr.out z).symm)

local instance conicTargetFinite : Module.Finite T.Field (ConicFunctionField L) := by
  apply finite_of_same_finite_trdeg (K := ℂ)
  · rw [targetField_trdeg T]
    exact Cardinal.natCast_lt_aleph0
  · rw [targetField_trdeg T, conicFunctionField_trdeg L]

private lemma finite_evaluation (p : Ambient) :
    finiteQuotientEvaluation (K := T.Field) (L := ConicFunctionField L) T.projection p =
      fieldEval L p := by
  have hm : finiteQuotientEvaluation (K := T.Field) (L := ConicFunctionField L) T.projection =
      fieldEval L := by
    apply MvPolynomial.ringHom_ext
    · intro z
      change targetFieldMap T L hr.out (T.residueMap (MvPolynomial.C z)) = _
      rw [Target.residueMap_C, targetFieldMap_complex]
      simp only [fieldEval, RingHom.comp_apply]
      rw [L.polynomialEval_C]
      rfl
    · intro i
      change targetFieldMap T L hr.out (algebraMap T.Ring T.Field (T.projection (MvPolynomial.X i))) = _
      rw [targetFieldMap_ring]
      refine Fin.cases ?_ (fun j => ?_) i
      · change AdjoinRoot.lift _ _ _
          (AdjoinRoot.mk _ (MvPolynomial.finSuccEquiv ℂ 5 (MvPolynomial.X 0))) = _
        rw [MvPolynomial.finSuccEquiv_X_zero]
        simp [fieldEval, fieldCoord]
      · change AdjoinRoot.lift _ _ _
          (AdjoinRoot.mk _ (MvPolynomial.finSuccEquiv ℂ 5 (MvPolynomial.X j.succ))) = _
        rw [MvPolynomial.finSuccEquiv_X_succ]
        change AdjoinRoot.lift _ _ _ (AdjoinRoot.of _ (MvPolynomial.X j)) = _
        rw [AdjoinRoot.lift_of]
        simp [fieldCoeffMap, fieldEval]
  exact RingHom.congr_fun hm p

private def targetDeriv (i : Fin 5) :
    Derivation ℤ (ConicFunctionField L) (ConicFunctionField L) :=
  extendFiniteDerivation (T.tangent i)

private lemma targetDeriv_apply (i : Fin 5) (x : T.Field) :
    targetDeriv T L i (algebraMap T.Field (ConicFunctionField L) x) =
      algebraMap T.Field (ConicFunctionField L) (T.tangent i x) :=
  extendFiniteDerivation_apply _ x

private theorem target_residue_solution_aux
    (normal : Fin 6 → Polynomial L.CoefficientField)
    (hnormal_pair :
      (∑ i : Fin 6, L.polynomialEval (MvPolynomial.pderiv i T.hypersurface) * normal i) = 1)
    (heval_det_nz :
      (Matrix.of (fun i : Fin 6 =>
        Fin.cases (normal i) (fun j => L.polynomialDerivation j (L.fullCurve i)))).det ≠ 0)
    (A : Ambient) :
    ∃ w : Fin 5 → T.Field,
      residueDivergence T.tangent (T.residueMap (MvPolynomial.pderiv 0 T.hypersurface)) w =
        -(T.residueMap (MvPolynomial.pderiv 0 A) /
            T.residueMap (MvPolynomial.pderiv 0 T.hypersurface) -
          T.residueMap A *
            T.residueMap (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 T.hypersurface)) /
            (T.residueMap (MvPolynomial.pderiv 0 T.hypersurface)) ^ 2) := by
  let evalMat : Matrix (Fin 6) (Fin 6) (Polynomial L.CoefficientField) :=
    fun i => Fin.cases (normal i) (fun j => L.polynomialDerivation j (L.fullCurve i))
  let matFF : Matrix (Fin 6) (Fin 6) (ConicFunctionField L) :=
    (algebraMap (Polynomial L.CoefficientField) (ConicFunctionField L)).mapMatrix evalMat
  have hmatFF_det : matFF.det ≠ 0 := by
    rw [show matFF = (algebraMap (Polynomial L.CoefficientField) (ConicFunctionField L)).mapMatrix
      evalMat from rfl, ← RingHom.map_det]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L.CoefficientField)
      (ConicFunctionField L))).mpr heval_det_nz
  let ρ := finiteQuotientEvaluation (K := T.Field) (L := ConicFunctionField L) T.projection
  let ψ : Fin 6 → ConicFunctionField L :=
    fun i => algebraMap (Polynomial L.CoefficientField) (ConicFunctionField L) (normal i)
  have hfam : ∃ w : Fin 5 → ConicFunctionField L,
      residueDivergence (targetDeriv T L) (ρ (MvPolynomial.pderiv 0 T.hypersurface)) w =
        -(ρ (MvPolynomial.pderiv 0 A) / ρ (MvPolynomial.pderiv 0 T.hypersurface) -
          ρ A * ρ (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 T.hypersurface)) /
            (ρ (MvPolynomial.pderiv 0 T.hypersurface)) ^ 2) := by
    apply residue_solution_from_polynomial_curve (K := T.Field)
      T.projection T.projection_surjective T.hypersurface A (sourceDeriv L) (targetDeriv T L)
      matFF ψ (algebraMap L.CoefficientField (ConicFunctionField L))
      (curveTime (E := L.CoefficientField)) 0
    · exact curveTimeDerivation_coefficient
    · exact curveTimeDerivation_time
    · change algebraMap T.Field (ConicFunctionField L) (T.residueMap T.hypersurface) = 0
      rw [(T.residueMap_kernel _).mpr (dvd_refl _), map_zero]
    · exact (map_ne_zero (algebraMap T.Field (ConicFunctionField L))).2 T.normal_ne_zero
    · exact hmatFF_det
    · intro _; rfl
    · intro k i
      rw [finite_evaluation T L]
      change (algebraMap (Polynomial L.CoefficientField) (ConicFunctionField L))
          (L.polynomialDerivation i (L.fullCurve k)) =
        sourceDeriv L i (fieldEval L (MvPolynomial.X k))
      simp only [fieldEval, RingHom.comp_apply, ConicLift.polynomialEval_X]
      exact (sourceDeriv_polynomial L i (L.fullCurve k)).symm
    · have h := congrArg (algebraMap (Polynomial L.CoefficientField) (ConicFunctionField L))
        hnormal_pair
      simp only [map_sum, map_mul, map_one] at h
      simpa only [ρ, ψ, finite_evaluation T L, fieldEval, RingHom.comp_apply] using h
    · intro i z
      rw [finite_evaluation T L, fieldEval_C]
      exact sourceDeriv_base L i z
    · exact sourceDeriv_commute L
    · intro i p
      change targetDeriv T L i (algebraMap T.Field (ConicFunctionField L) (T.residueMap p)) = _
      rw [targetDeriv_apply, T.tangent_apply]
      simp only [map_sub, map_div₀, map_mul]
      rfl
    · intro z
      rw [finite_evaluation T L, fieldEval_C, curvePolynomial_eval₂]
      exact ⟨C (L.constantMap z), rfl⟩
    · intro i
      rw [finite_evaluation T L, fieldEval_X, curvePolynomial_eval₂]
      exact ⟨L.fullCurve i, rfl⟩
    · intro i
      rw [curvePolynomial_eval₂]
      exact ⟨normal i, rfl⟩
    · exact sourceDeriv_eval_range L
  apply residue_solution_descends_finite T.tangent (targetDeriv T L) (targetDeriv_apply T L)
  obtain ⟨w, hw⟩ := hfam
  refine ⟨w, ?_⟩
  simp only [map_neg, map_sub, map_div₀, map_mul, map_pow]
  exact hw

end ConicDescent

/-- Every polynomial numerator on an irreducible Weierstrass hypersurface
admitting a nonsingular 13-parameter conic lift has a rational residue
primitive on its function field. -/
theorem target_residue_solution (T : Target) (L : ConicLift)
    (scale : ℕ) (hscale : (scale : ℂ) ≠ 0)
    (hroot : L.polynomialEval T.hypersurface = 0)
    (hjac : ∀ i j : Fin 13,
      MvPolynomial.aeval L.coefficients (MvPolynomial.pderiv j (L.genericEquations i)) =
        ((scale : Polynomial L.CoefficientField) *
          L.polynomialEval (MvPolynomial.pderiv (selectedCoordinate (slotCoordinate j)) T.hypersurface) *
          X ^ slotDegree j).coeff i.val)
    (hdeg : ∀ j : Fin 13,
      ((scale : Polynomial L.CoefficientField) *
        L.polynomialEval (MvPolynomial.pderiv (selectedCoordinate (slotCoordinate j)) T.hypersurface) *
        X ^ slotDegree j).natDegree < 13)
    (A : Ambient) :
    ∃ w : Fin 5 → T.Field,
      residueDivergence T.tangent (T.residueMap (MvPolynomial.pderiv 0 T.hypersurface)) w =
        -(T.residueMap (MvPolynomial.pderiv 0 A) /
            T.residueMap (MvPolynomial.pderiv 0 T.hypersurface) -
          T.residueMap A *
            T.residueMap (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 T.hypersurface)) /
            (T.residueMap (MvPolynomial.pderiv 0 T.hypersurface)) ^ 2) := by
  have : Fact (L.polynomialEval T.hypersurface = 0) := ⟨hroot⟩
  obtain ⟨normal, hnormal_pair, heval_det_nz⟩ := exists_normal_and_det T L scale hscale hjac hdeg
  exact target_residue_solution_aux T L normal hnormal_pair heval_det_nz A

end WeierstrassJacobian

import HodgeComputer.Constructions.FermatCover.ConicFamily
import HodgeComputer.Constructions.FermatCover.QuotientDerivatives
import HodgeComputer.Constructions.ResidueCalculus.AlgebraicFields
import HodgeComputer.Constructions.ResidueCalculus.PolynomialFieldMap

/-!
Dominance of the anchored moving-conic evaluation map and the resulting finite
embedding of the coupling-parameterized weighted quotient function field.

Adapted from `fqlx`'s accepted Fermat-cover construction (with OpenAI ChatGPT
assistance) and `DiamondJM`'s paired-coupling specialization (with Claude Code
assistance).
-/

noncomputable section

namespace FermatCover.Conic

open Polynomial ResidueCalculus FermatCover.Seed

section CoefficientEmbedding

attribute [local instance] fermatCurve_adjoinRoot_isDomain fermat_base_charZero
attribute [local instance] endpoint_adjoinRoot_isDomain endpoint_charZero

def endpointCoefficientEmbedding {c : Coupling} (p : ConicSeed c) :
    MvPolynomial (Fin 3) FermatBaseField →+* ConicCoefficientField p :=
  (algebraMap FermatEndpointField (ConicCoefficientField p)).comp
    ((algebraMap (EndpointRing FermatBaseField) FermatEndpointField).comp
      (AdjoinRoot.of (endpointPolynomial (R := FermatBaseField))))

theorem endpointCoefficientEmbedding_injective {c : Coupling} (p : ConicSeed c) :
    Function.Injective (endpointCoefficientEmbedding p) := by
  intro a b h
  apply endpoint_of_injective (R := FermatBaseField)
  apply IsFractionRing.injective (EndpointRing FermatBaseField) FermatEndpointField
  apply (algebraMap FermatEndpointField (ConicCoefficientField p)).injective
  exact h

def curveRemainingCoefficientMap {c : Coupling} (p : ConicSeed c) :
    MvPolynomial (Fin 3) FermatBaseField →+* Polynomial (ConicCoefficientField p) :=
  MvPolynomial.eval₂Hom
    (Polynomial.C.comp (algebraMap FermatBaseField (ConicCoefficientField p)))
    ![conicCurve p 2, conicCurve p 3, conicCurve p 4]

theorem curveRemainingCoefficientMap_constant {c : Coupling} (p : ConicSeed c) :
    Polynomial.constantCoeff.comp (curveRemainingCoefficientMap p) =
      endpointCoefficientEmbedding p := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, curveRemainingCoefficientMap,
      MvPolynomial.eval₂Hom_C, Polynomial.coeff_C_zero,
      Polynomial.constantCoeff_apply, endpointCoefficientEmbedding]
    rfl
  · intro i
    simp only [RingHom.comp_apply, curveRemainingCoefficientMap,
      MvPolynomial.eval₂Hom_X', Polynomial.constantCoeff_apply, endpointCoefficientEmbedding]
    change (![conicCurve p 2, conicCurve p 3, conicCurve p 4] i).coeff 0 =
      algebraMap FermatEndpointField (ConicCoefficientField p)
        (algebraMap (EndpointRing FermatBaseField) FermatEndpointField (endpointParameter i))
    have hindex : ![conicCurve p 2, conicCurve p 3, conicCurve p 4] i =
        conicCurve p i.succ.succ := by
      fin_cases i <;> rfl
    have hendpoint : conicEndpoint p i.succ.succ =
        conicSourceMap p (endpointParameter i) := by
      fin_cases i <;> rfl
    rw [hindex, conicCurve_constant, hendpoint, conicSourceMap_parameter]

def curveTargetCoefficientMap {c : Coupling} (p : ConicSeed c) :
    MvPolynomial (Fin 4) FermatBaseField →+* Polynomial (ConicCoefficientField p) :=
  (Polynomial.eval₂RingHom (curveRemainingCoefficientMap p)
    (Polynomial.C (conicK p) * Polynomial.X)).comp
      (MvPolynomial.finSuccEquiv FermatBaseField 3).toRingHom

theorem curveTargetCoefficientMap_injective {c : Coupling} (p : ConicSeed c) :
    Function.Injective (curveTargetCoefficientMap p) := by
  have hconst : Function.Injective
      (Polynomial.constantCoeff.comp (curveRemainingCoefficientMap p)) := by
    rw [curveRemainingCoefficientMap_constant]
    exact endpointCoefficientEmbedding_injective p
  exact (polynomial_family_injective (curveRemainingCoefficientMap p) hconst
    (conicK p) (conicK_ne_zero p)).comp
      (MvPolynomial.finSuccEquiv FermatBaseField 3).injective

@[simp] theorem curveTargetCoefficientMap_C {c : Coupling} (p : ConicSeed c)
    (r : FermatBaseField) :
    curveTargetCoefficientMap p (MvPolynomial.C r) =
      Polynomial.C (algebraMap FermatBaseField (ConicCoefficientField p) r) := by
  simp [curveTargetCoefficientMap, MvPolynomial.finSuccEquiv_apply,
    curveRemainingCoefficientMap]

theorem curveTargetCoefficientMap_X {c : Coupling} (p : ConicSeed c) (i : Fin 4) :
    curveTargetCoefficientMap p (MvPolynomial.X i) = conicCurve p i.succ := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [curveTargetCoefficientMap, MvPolynomial.finSuccEquiv_X_zero,
      conicCurve_middle]
  · change (Polynomial.eval₂RingHom (curveRemainingCoefficientMap p)
      (Polynomial.C (conicK p) * Polynomial.X))
      (MvPolynomial.finSuccEquiv FermatBaseField 3 (MvPolynomial.X j.succ)) = _
    rw [MvPolynomial.finSuccEquiv_X_succ]
    change Polynomial.eval₂ (curveRemainingCoefficientMap p)
      (Polynomial.C (conicK p) * Polynomial.X) (Polynomial.C (MvPolynomial.X j)) = _
    rw [Polynomial.eval₂_C]
    simp only [curveRemainingCoefficientMap, MvPolynomial.eval₂Hom_X']
    change ![conicCurve p 2, conicCurve p 3, conicCurve p 4] j = conicCurve p j.succ.succ
    fin_cases j <;> rfl

end CoefficientEmbedding

section TargetEmbedding

attribute [local instance] fermatCurve_adjoinRoot_isDomain fermat_base_charZero
attribute [local instance] endpoint_adjoinRoot_isDomain endpoint_charZero
attribute [local instance] quotient_adjoinRoot_isDomain quotient_charZero

def genericAlpha : FermatBaseField := algebraMap FermatCurveBase FermatBaseField baseAlpha
def genericCouplingSecond (c : Coupling) : FermatBaseField :=
  algebraMap FermatCurveBase FermatBaseField (baseSecond c)

abbrev ConicTargetRing (c : Coupling) := QuotientRing genericAlpha (genericCouplingSecond c)
abbrev ConicTargetField (c : Coupling) := QuotientField genericAlpha (genericCouplingSecond c)
abbrev ConicFunctionField {c : Coupling} (p : ConicSeed c) :=
  FractionRing (Polynomial (ConicCoefficientField p))

noncomputable instance conicTargetField_field (c : Coupling) :
    Field (ConicTargetField c) := inferInstance
instance conicTargetField_charZero (c : Coupling) :
    CharZero (ConicTargetField c) := inferInstance

def conicFieldCoordinate {c : Coupling} (p : ConicSeed c) (i : Fin 5) :
    ConicFunctionField p :=
  algebraMap (Polynomial (ConicCoefficientField p)) (ConicFunctionField p) (conicCurve p i)

def conicFieldEval {c : Coupling} (p : ConicSeed c) :
    MvPolynomial (Fin 5) FermatBaseField →+* ConicFunctionField p :=
  MvPolynomial.eval₂Hom (algebraMap FermatBaseField (ConicFunctionField p))
    (conicFieldCoordinate p)

def conicFieldCoefficientMap {c : Coupling} (p : ConicSeed c) :
    MvPolynomial (Fin 4) FermatBaseField →+* ConicFunctionField p :=
  (algebraMap (Polynomial (ConicCoefficientField p)) (ConicFunctionField p)).comp
    (curveTargetCoefficientMap p)

theorem conicFieldCoefficientMap_injective {c : Coupling} (p : ConicSeed c) :
    Function.Injective (conicFieldCoefficientMap p) :=
  (IsFractionRing.injective (Polynomial (ConicCoefficientField p)) (ConicFunctionField p)).comp
    (curveTargetCoefficientMap_injective p)

@[simp] theorem conicFieldCoefficientMap_C {c : Coupling} (p : ConicSeed c)
    (r : FermatBaseField) :
    conicFieldCoefficientMap p (MvPolynomial.C r) =
      algebraMap FermatBaseField (ConicFunctionField p) r := by
  rw [conicFieldCoefficientMap, RingHom.comp_apply, curveTargetCoefficientMap_C]
  rfl

@[simp] theorem conicFieldCoefficientMap_X {c : Coupling} (p : ConicSeed c) (i : Fin 4) :
    conicFieldCoefficientMap p (MvPolynomial.X i) = conicFieldCoordinate p i.succ := by
  rw [conicFieldCoefficientMap, RingHom.comp_apply, curveTargetCoefficientMap_X]
  rfl

theorem conicPolynomial_root {c : Coupling} (p : ConicSeed c) :
    (quotientPolynomial genericAlpha (genericCouplingSecond c)).eval₂
      (curveTargetCoefficientMap p) (conicCurve p 0) = 0 := by
  have h := conicCurve_equation p
  rw [conicAlpha_base, conicSecond_base] at h
  simp only [quotientPolynomial, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_ofNat,
    map_add, map_sub, map_mul, map_pow, map_ofNat,
    curveTargetCoefficientMap_C, curveTargetCoefficientMap_X, genericAlpha, genericCouplingSecond,
    show (0 : Fin 4).succ = (1 : Fin 5) by decide,
    show (1 : Fin 4).succ = (2 : Fin 5) by decide,
    show (2 : Fin 4).succ = (3 : Fin 5) by decide,
    show (3 : Fin 4).succ = (4 : Fin 5) by decide]
  unfold H at h
  linear_combination h

theorem conicField_root {c : Coupling} (p : ConicSeed c) :
    (quotientPolynomial genericAlpha (genericCouplingSecond c)).eval₂
      (conicFieldCoefficientMap p) (conicFieldCoordinate p 0) = 0 := by
  have h := congrArg
    (algebraMap (Polynomial (ConicCoefficientField p)) (ConicFunctionField p))
    (conicPolynomial_root p)
  rw [map_zero] at h
  rw [Polynomial.hom_eval₂] at h
  exact h

def conicTargetRingMap {c : Coupling} (p : ConicSeed c) :
    ConicTargetRing c →+* ConicFunctionField p :=
  AdjoinRoot.lift (f := quotientPolynomial genericAlpha (genericCouplingSecond c))
    (conicFieldCoefficientMap p) (conicFieldCoordinate p 0) (conicField_root p)

theorem conicTargetRingMap_injective {c : Coupling} (p : ConicSeed c) :
    Function.Injective (conicTargetRingMap p) :=
  monic_root_embedding_injective (quotientPolynomial genericAlpha (genericCouplingSecond c))
    (quotientPolynomial_monic genericAlpha (genericCouplingSecond c))
    (quotientPolynomial_irreducible genericAlpha (genericCouplingSecond c))
    (conicFieldCoefficientMap p) (conicFieldCoefficientMap_injective p)
    (conicFieldCoordinate p 0) (conicField_root p)

def conicTargetFieldMap {c : Coupling} (p : ConicSeed c) :
    ConicTargetField c →+* ConicFunctionField p :=
  IsFractionRing.lift (conicTargetRingMap_injective p)

@[simp] theorem conicTargetFieldMap_ring {c : Coupling} (p : ConicSeed c)
    (r : ConicTargetRing c) :
    conicTargetFieldMap p (algebraMap (ConicTargetRing c) (ConicTargetField c) r) =
      conicTargetRingMap p r :=
  IsFractionRing.lift_algebraMap (conicTargetRingMap_injective p) r

@[simp] theorem conicTargetFieldMap_base {c : Coupling} (p : ConicSeed c)
    (r : FermatBaseField) :
    conicTargetFieldMap p (algebraMap FermatBaseField (ConicTargetField c) r) =
      algebraMap FermatBaseField (ConicFunctionField p) r := by
  change conicTargetFieldMap p (algebraMap (ConicTargetRing c) (ConicTargetField c)
    (AdjoinRoot.of (quotientPolynomial genericAlpha (genericCouplingSecond c))
      (MvPolynomial.C r))) = _
  rw [conicTargetFieldMap_ring]
  change AdjoinRoot.lift _ _ _
    (AdjoinRoot.of (quotientPolynomial genericAlpha (genericCouplingSecond c))
      (MvPolynomial.C r)) = _
  rw [AdjoinRoot.lift_of, conicFieldCoefficientMap_C]

noncomputable instance conicFunctionField_targetAlgebra {c : Coupling} (p : ConicSeed c) :
    Algebra (ConicTargetField c) (ConicFunctionField p) := (conicTargetFieldMap p).toAlgebra

/-- Stated directly so typeclass search does not rediscover them through the tower. -/
instance conicFunctionField_targetSMul {c : Coupling} (p : ConicSeed c) :
    SMul (ConicTargetField c) (ConicFunctionField p) := Algebra.toSMul

noncomputable instance conicFunctionField_targetModule {c : Coupling} (p : ConicSeed c) :
    Module (ConicTargetField c) (ConicFunctionField p) := Algebra.toModule

instance conicFunctionField_baseTower {c : Coupling} (p : ConicSeed c) :
    IsScalarTower FermatBaseField (ConicTargetField c) (ConicFunctionField p) :=
  IsScalarTower.of_algebraMap_eq (R := FermatBaseField) (S := ConicTargetField c)
    (A := ConicFunctionField p) (fun r => (conicTargetFieldMap_base p r).symm)

theorem conicTargetFieldMap_coordinate {c : Coupling} (p : ConicSeed c) (i : Fin 5) :
    conicTargetFieldMap p
      (quotientResidueMap genericAlpha (genericCouplingSecond c) (MvPolynomial.X i)) =
        conicFieldCoordinate p i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [quotientResidueMap_X_zero, conicTargetFieldMap_ring]
    exact AdjoinRoot.lift_root (conicField_root p)
  · rw [quotientResidueMap_X_succ, conicTargetFieldMap_ring]
    change AdjoinRoot.lift _ _ _
      (AdjoinRoot.of (quotientPolynomial genericAlpha (genericCouplingSecond c))
        (MvPolynomial.X j)) = _
    rw [AdjoinRoot.lift_of, conicFieldCoefficientMap_X]

theorem conicTargetFieldMap_residue {c : Coupling} (p : ConicSeed c)
    (f : MvPolynomial (Fin 5) FermatBaseField) :
    conicTargetFieldMap p (quotientResidueMap genericAlpha (genericCouplingSecond c) f) =
      conicFieldEval p f := by
  have h : (conicTargetFieldMap p).comp
      (quotientResidueMap genericAlpha (genericCouplingSecond c)) = conicFieldEval p := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [conicFieldEval]
    · intro i
      simp only [RingHom.comp_apply, conicTargetFieldMap_coordinate,
        conicFieldEval, MvPolynomial.eval₂Hom_X']
  exact congrArg (fun φ : MvPolynomial (Fin 5) FermatBaseField →+* ConicFunctionField p => φ f) h

theorem conicTargetField_trdeg (c : Coupling) :
    Algebra.trdeg FermatBaseField (ConicTargetField c) = 4 := by
  apply monic_hypersurface_field_trdeg (quotientPolynomial genericAlpha (genericCouplingSecond c))
    (quotientPolynomial_monic genericAlpha (genericCouplingSecond c))
  exact ne_of_gt ((quotientPolynomial_monic genericAlpha (genericCouplingSecond c)).degree_pos_of_not_isUnit
    (quotientPolynomial_irreducible genericAlpha (genericCouplingSecond c)).not_isUnit)

instance conicFunctionField_finite {c : Coupling} (p : ConicSeed c) :
    Module.Finite (ConicTargetField c) (ConicFunctionField p) := by
  apply finite_of_same_finite_trdeg (K := FermatBaseField)
  · rw [conicTargetField_trdeg]
    exact Cardinal.natCast_lt_aleph0
  · rw [conicTargetField_trdeg, conic_function_field_trdeg]

end TargetEmbedding

end FermatCover.Conic
end

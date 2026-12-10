import Proposal.QcrCartierTraceEq

/-!
# Integral two-open representatives for the trace comparison

This module constructs common integral lifts and specializes their cocycles to
the reduced curve. Identifying their integral Laurent residue coefficients with
the concrete generic trace coefficients remains to be proved.
-/

set_option autoImplicit false

noncomputable section

namespace QcrCartierTraceEqFinal

open HodgeComputer.CechDeRham AlgebraicGeometry CategoryTheory TopologicalSpace
open QcrCartierTheorem QcrCartierSealed QcrCartierFinal QcrCartierCurveModP
open QcrCartierNonexact QcrCartierNonexactFinal QcrCartierNonexactSealed
open QcrTraceFormInstance QcrTraceForm QcrPfaffianSeed QcrPfaffianFamily
open QcrCurveIncidence QcrEtaleCharts QcrSeedTraceComplete
open QcrSymbols QcrMonomials QcrHodgeFrame
open scoped TensorProduct BigOperators

section IntegralLift

variable {K R : Type} [CommRing K] [CommRing R] [Algebra K R]
variable (t : Fin 42 → R) (F : MvPolynomial (Fin 6) K)
variable (hF : F.IsHomogeneous 6) (hs : SmoothWitness F)
variable (hcurve : MvPolynomial.map (algebraMap K R) F ∈ incidenceIdeal t)

/-- Affine descent constructs the representative before either specialization. -/
def integralTwoOpenLift (P : MvPolynomial (Fin 6) K) (hP : P.IsHomogeneous 6) :
    TwoOpenLift (curveStructure (K := K) t)
      (Family.chartOpen t 0) (Family.chartOpen t 1)
      (QcrCartierTheorem.curveJacobianCover t F hF hs hcurve).open_ 3
      (QcrCartierTheorem.pullbackGammaOf t F hF hs hcurve P) :=
  Classical.choice (exists_twoOpen_overlap_form (curveStructure (K := K) t)
    (Family.chartOpen_isAffine t 0) (Family.chartOpen_isAffine t 1)
    (QcrCartierTheorem.curveJacobianCover t F hF hs hcurve).open_
    (QcrCartierTheorem.curveJacobianCover t F hF hs hcurve).isAffine
    (QcrCartierTheorem.curveJacobianCover t F hF hs hcurve).covers 3
    (QcrCartierTheorem.pullbackGammaOf t F hF hs hcurve P)
    (QcrCartierTheorem.pullbackGammaOf_closed t F hF hs hcurve P hP))

end IntegralLift

section IntegralTopCoordinate

variable {K₀ K R S : Type} [CommRing K₀] [CommRing K] [CommRing R] [CommRing S]
variable [Algebra K₀ K] [Algebra K₀ R] [Algebra K R] [IsScalarTower K₀ K R]
variable [Algebra K₀ S] [Algebra K S] [Algebra R S]
variable [IsScalarTower K₀ K S] [IsScalarTower K₀ R S] [IsScalarTower K R S]
variable (b : Module.Basis (Set.powersetCard (Fin 3) 3) S (deRhamModule K₀ S 3))

/-- Changing the differential base preserves the single top-form generator. -/
theorem exists_top_coordinate (ω : deRhamModule K S 3) :
    ∃ x : S, ω = x •
      QcrSeedTraceSealed.differentialBaseProjection (R := K₀) (S := K) S 3
        (b polyTopIdx) := by
  obtain ⟨η, rfl⟩ := exteriorPower.map_surjective (n := 3)
    (KaehlerDifferential.map_surjective K₀ K S) ω
  refine ⟨b.repr η polyTopIdx, ?_⟩
  have hη := congrArg (exteriorPower.map 3 (KaehlerDifferential.map K₀ K S S))
    (b.sum_repr η)
  rw [Finset.sum_eq_single polyTopIdx] at hη
  · exact hη.symm.trans (map_smul _ _ _)
  · intro i _ hi
    exact (hi (polyTopIdx_eq i)).elim
  · simp

end IntegralTopCoordinate

section CommonUnits

/-- A finite list of nonzero rational coefficients becomes a list of units on
one principal refinement of the prescribed trace model. -/
theorem exists_common_spread_units {ι : Type} [Finite ι]
    (Δ : MvPolynomial (Fin 42) ℤ) (hΔ : Δ ≠ 0)
    (f : ι → RationalPfaffianField) (hf : ∀ i, f i ≠ 0) :
    ∃ (D : MvPolynomial (Fin 42) ℤ) (hD : D ≠ 0)
      (g : ι → SpreadTraceRing (Δ * D)),
      ∀ i, spreadTraceToRationalField (Δ * D) (mul_ne_zero hΔ hD) (g i) = f i ∧
        IsUnit (g i) := by
  obtain ⟨D, hD, g, hg⟩ := exists_common_rational_spread Δ hΔ
    (fun i : ι × Bool ↦ if i.2 then (f i.1)⁻¹ else f i.1)
  refine ⟨D, hD, fun i ↦ g (i, false), fun i ↦ ⟨by simpa using hg (i, false), ?_⟩⟩
  exact isUnit_iff_exists_inv.mpr ⟨g (i, true),
    spreadTraceToRationalField_injective (Δ * D) (mul_ne_zero hΔ hD)
      (by simp only [map_mul, hg, Bool.false_eq_true, ↓reduceIte, map_one,
        mul_inv_cancel₀ (hf i)])⟩

end CommonUnits

section SpreadDifferentials

variable (Δ : MvPolynomial (Fin 42) ℤ)

def spreadBaseHom : SpreadU ℤ →+* SpreadTraceRing Δ :=
  IsLocalization.Away.lift (jacDet40 ℤ)
    (g := algebraMap (MvPolynomial (Fin 42) ℤ) (SpreadTraceRing Δ))
    (IsLocalization.Away.isUnit_of_dvd (jacDet40 ℤ * Δ) (dvd_mul_right _ _))

instance spreadBaseAlgebra : Algebra (SpreadU ℤ) (SpreadTraceRing Δ) :=
  (spreadBaseHom Δ).toAlgebra

instance spreadBaseTower :
    IsScalarTower (MvPolynomial (Fin 42) ℤ) (SpreadU ℤ) (SpreadTraceRing Δ) :=
  IsScalarTower.of_algebraMap_eq fun P ↦
    (IsLocalization.Away.lift_eq (jacDet40 ℤ)
      (IsLocalization.Away.isUnit_of_dvd (jacDet40 ℤ * Δ) (dvd_mul_right _ _)) P).symm

instance spreadCoefficientAlgebra :
    Algebra (MvPolynomial (Fin 40) ℤ) (SpreadTraceRing Δ) :=
  ((algebraMap (SpreadU ℤ) (SpreadTraceRing Δ)).comp
    (algebraMap (MvPolynomial (Fin 40) ℤ) (SpreadU ℤ))).toAlgebra

instance spreadCoefficientTower :
    IsScalarTower (MvPolynomial (Fin 40) ℤ) (SpreadU ℤ) (SpreadTraceRing Δ) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

instance spreadBaseFormallyEtale : Algebra.FormallyEtale (SpreadU ℤ) (SpreadTraceRing Δ) := by
  let : Algebra.FormallyEtale (MvPolynomial (Fin 42) ℤ) (SpreadU ℤ) :=
    Algebra.FormallyEtale.of_isLocalization (.powers (jacDet40 ℤ))
  let : Algebra.FormallyEtale (MvPolynomial (Fin 42) ℤ) (SpreadTraceRing Δ) :=
    Algebra.FormallyEtale.of_isLocalization (.powers (jacDet40 ℤ * Δ))
  exact Algebra.FormallyEtale.of_restrictScalars (R := MvPolynomial (Fin 42) ℤ)

/-- The two horizontal directions persist over each integral refinement. -/
def integralParameterBasis : Module.Basis (Fin 2) (SpreadTraceRing Δ)
    (KaehlerDifferential (MvPolynomial (Fin 40) ℤ) (SpreadTraceRing Δ)) :=
  ((spreadKaehlerBasis ℤ).baseChange (SpreadTraceRing Δ)).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale
      (MvPolynomial (Fin 40) ℤ) (SpreadU ℤ) (SpreadTraceRing Δ))

theorem integralParameterBasis_apply (j : Fin 2) :
    integralParameterBasis Δ j =
      KaehlerDifferential.D (MvPolynomial (Fin 40) ℤ) (SpreadTraceRing Δ)
        (algebraMap (MvPolynomial (Fin 42) ℤ) (SpreadTraceRing Δ)
          (MvPolynomial.X (Fin.natAdd 40 j))) := by
  simp only [integralParameterBasis, Module.Basis.map_apply, Module.Basis.baseChange_apply,
    spreadKaehlerBasis_apply, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D,
    ← IsScalarTower.algebraMap_apply]

theorem spreadCoefficient_algebraMap (P : MvPolynomial (Fin 40) ℤ) :
    algebraMap (MvPolynomial (Fin 40) ℤ) (SpreadTraceRing Δ) P =
      algebraMap (MvPolynomial (Fin 42) ℤ) (SpreadTraceRing Δ) (PhiAlgHom ℤ P) := by
  change spreadBaseHom Δ
    (algebraMap (MvPolynomial (Fin 42) ℤ) (SpreadU ℤ) (PhiAlgHom ℤ P)) = _
  exact IsLocalization.Away.lift_eq (jacDet40 ℤ) _ _

end SpreadDifferentials

section IntegralSmoothDenominator

theorem integerPhiAlgHom_natural (S : Type) [CommRing S] :
    (MvPolynomial.map (Int.castRingHom S)).comp (PhiAlgHom ℤ).toRingHom =
      (PhiAlgHom S).toRingHom.comp (MvPolynomial.map (Int.castRingHom S)) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp
    · intro i
      change MvPolynomial.map (Int.castRingHom S) (PhiAlgHom ℤ (MvPolynomial.X i)) =
        PhiAlgHom S (MvPolynomial.map (Int.castRingHom S) (MvPolynomial.X i))
      simpa only [PhiAlgHom, MvPolynomial.aeval_X, MvPolynomial.map_X] using
        QcrSeedTraceSealed.integerPhi_map S i

theorem integerPhiAlgHom_injective : Function.Injective (PhiAlgHom ℤ) := by
  intro P Q h
  apply MvPolynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
  apply PhiAlgHom_injective ℂ
  have he := congrArg (MvPolynomial.map (Int.castRingHom ℂ)) h
  change ((MvPolynomial.map (Int.castRingHom ℂ)).comp (PhiAlgHom ℤ).toRingHom) P =
    ((MvPolynomial.map (Int.castRingHom ℂ)).comp (PhiAlgHom ℤ).toRingHom) Q at he
  rw [integerPhiAlgHom_natural ℂ] at he
  exact he

def smoothDenominator : MvPolynomial (Fin 42) ℤ :=
  PhiAlgHom ℤ (universalSmoothFrameFactor ℤ)

theorem smoothDenominator_ne_zero : smoothDenominator ≠ 0 := by
  have hs : universalSmoothFrameFactor ℤ ≠ 0 := by
    intro hz
    have he := congrArg (MvPolynomial.eval (fermatPoint ℤ)) hz
    rw [universalSmoothFrameFactor_fermat, map_zero] at he
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)) he
  exact fun hz ↦ hs (integerPhiAlgHom_injective (hz.trans (map_zero _).symm))

end IntegralSmoothDenominator

section CommonIntegralCurve

variable (M : ConcreteSpreadModel) (E : MvPolynomial (Fin 42) ℤ)

def curveDenominator : MvPolynomial (Fin 42) ℤ :=
  smoothDenominator * (MvPolynomial.X 0 * (projectionDiscriminantZ * E))

theorem curveDenominator_ne_zero (hE : E ≠ 0) : curveDenominator E ≠ 0 :=
  mul_ne_zero smoothDenominator_ne_zero
    (mul_ne_zero (MvPolynomial.X_ne_zero 0) (mul_ne_zero projectionDiscriminantZ_ne_zero hE))

abbrev CommonTraceRing := SpreadTraceRing (M.Δ * curveDenominator E)

def integralParameters : Fin 42 → CommonTraceRing M E :=
  fun j ↦ algebraMap (MvPolynomial (Fin 42) ℤ) (CommonTraceRing M E) (MvPolynomial.X j)

theorem integralParameters_zero_isUnit : IsUnit (integralParameters M E 0) :=
  IsLocalization.Away.isUnit_of_dvd (jacDet40 ℤ * (M.Δ * curveDenominator E))
    ⟨jacDet40 ℤ * M.Δ * smoothDenominator * (projectionDiscriminantZ * E), by
      dsimp [curveDenominator]
      ring⟩

theorem integralSmoothFactor_isUnit :
    IsUnit (algebraMap (MvPolynomial (Fin 40) ℤ) (CommonTraceRing M E)
      (universalSmoothFrameFactor ℤ)) := by
  rw [spreadCoefficient_algebraMap]
  exact IsLocalization.Away.isUnit_of_dvd (jacDet40 ℤ * (M.Δ * curveDenominator E))
    ⟨jacDet40 ℤ * M.Δ * (MvPolynomial.X 0 * (projectionDiscriminantZ * E)), by
      dsimp [curveDenominator, smoothDenominator]
      ring⟩

def smoothCoefficientHom : Rloc ℤ →+* CommonTraceRing M E :=
  IsLocalization.Away.lift (universalSmoothFrameFactor ℤ) (integralSmoothFactor_isUnit M E)

local instance smoothCoefficientAlgebra : Algebra (Rloc ℤ) (CommonTraceRing M E) :=
  (smoothCoefficientHom M E).toAlgebra

local instance smoothCoefficientTower :
    IsScalarTower (MvPolynomial (Fin 40) ℤ) (Rloc ℤ) (CommonTraceRing M E) :=
  IsScalarTower.of_algebraMap_eq fun P ↦
    (IsLocalization.Away.lift_eq (universalSmoothFrameFactor ℤ)
      (integralSmoothFactor_isUnit M E) P).symm

theorem integralEquation_map :
    MvPolynomial.map (algebraMap (Rloc ℤ) (CommonTraceRing M E)) (localizedF ℤ) =
      phiMap (integralParameters M E 0) (paramN (integralParameters M E))
        (paramR (integralParameters M E)) (integralParameters M E 41) := by
  have hm : (algebraMap (Rloc ℤ) (CommonTraceRing M E)).comp
      (algebraMap (MvPolynomial (Fin 40) ℤ) (Rloc ℤ)) =
      (algebraMap (MvPolynomial (Fin 42) ℤ) (CommonTraceRing M E)).comp
        (PhiAlgHom ℤ : MvPolynomial (Fin 40) ℤ →+* MvPolynomial (Fin 42) ℤ) := by
    apply RingHom.ext
    intro P
    exact (IsScalarTower.algebraMap_apply (MvPolynomial (Fin 40) ℤ)
      (Rloc ℤ) (CommonTraceRing M E) P).symm.trans
        (spreadCoefficient_algebraMap _ P)
  rw [localizedF, MvPolynomial.map_map, hm, ← MvPolynomial.map_map, map_universalF]
  exact map_family_sextic (algebraMap (MvPolynomial (Fin 42) ℤ) (CommonTraceRing M E))
    (MvPolynomial.X : Fin 42 → MvPolynomial (Fin 42) ℤ)

theorem integralEquation_mem :
    MvPolynomial.map (algebraMap (Rloc ℤ) (CommonTraceRing M E)) (localizedF ℤ) ∈
      incidenceIdeal (integralParameters M E) := by
  rw [integralEquation_map]
  exact sextic_mem_incidenceIdeal _ (integralParameters_zero_isUnit M E)

/-- All thirty-three cocycles have representatives on this common integral base. -/
def commonIntegralLift (a : Fin 33) :
    TwoOpenLift (curveStructure (K := Rloc ℤ) (integralParameters M E))
      (Family.chartOpen (integralParameters M E) 0)
      (Family.chartOpen (integralParameters M E) 1)
      (QcrCartierTheorem.curveJacobianCover (integralParameters M E) (localizedF ℤ)
        localizedF_homogeneous localizedF_smooth (integralEquation_mem M E)).open_ 3
      (QcrCartierTheorem.pullbackGammaOf (integralParameters M E) (localizedF ℤ)
        localizedF_homogeneous localizedF_smooth (integralEquation_mem M E)
        (orbitPoly (Rloc ℤ) (B6 a))) :=
  integralTwoOpenLift (integralParameters M E) (localizedF ℤ)
    localizedF_homogeneous localizedF_smooth (integralEquation_mem M E)
    (orbitPoly (Rloc ℤ) (B6 a))
    (numeratorSector_homogeneous _ (frameNumerator_sector a))

end CommonIntegralCurve

section IntegralSpecialization

variable (M : ConcreteSpreadModel) (E : MvPolynomial (Fin 42) ℤ)
variable {k L : Type} [Field k] [CommRing L] [Nontrivial L] [Algebra k L]
variable (f : CommonTraceRing M E →+* L)
variable (φ : MvPolynomial (Fin 40) ℤ →+* k)
variable (hφ : ∀ P, f (algebraMap (MvPolynomial (Fin 40) ℤ) (CommonTraceRing M E) P) =
  algebraMap k L (φ P))

/-- The smooth coefficient localization specializes whenever the chosen common
integral base specializes. Its units need no additional prime exclusions. -/
def coefficientSpecialization : Rloc ℤ →+* k :=
  IsLocalization.Away.lift (universalSmoothFrameFactor ℤ) (g := φ)
    (isUnit_iff_ne_zero.mpr fun hz ↦
      ((integralSmoothFactor_isUnit M E).map f).ne_zero
        ((hφ _).trans (by rw [hz, map_zero])))

theorem coefficientSpecialization_algebraMap (P : MvPolynomial (Fin 40) ℤ) :
    coefficientSpecialization M E f φ hφ
      (algebraMap (MvPolynomial (Fin 40) ℤ) (Rloc ℤ) P) = φ P :=
  IsLocalization.Away.lift_eq _ _ P

theorem coefficientSpecialization_compat (u : Rloc ℤ) :
    f (smoothCoefficientHom M E u) =
      algebraMap k L (coefficientSpecialization M E f φ hφ u) := by
  have he : f.comp (smoothCoefficientHom M E) =
      (algebraMap k L).comp (coefficientSpecialization M E f φ hφ) := by
    apply IsLocalization.ringHom_ext (.powers (universalSmoothFrameFactor ℤ))
    apply RingHom.ext
    intro P
    change f (smoothCoefficientHom M E
      (algebraMap (MvPolynomial (Fin 40) ℤ) (Rloc ℤ) P)) = _
    rw [smoothCoefficientHom, IsLocalization.Away.lift_eq]
    exact (hφ P).trans (congrArg (algebraMap k L)
      (coefficientSpecialization_algebraMap M E f φ hφ P).symm)
  exact RingHom.congr_fun he u

end IntegralSpecialization

section ModPSpecialization

variable (M : ConcreteSpreadModel) (E : MvPolynomial (Fin 42) ℤ)
variable (p : ℕ) [Fact p.Prime] [Fact (¬ (p : ℤ) ∣ dPhi_sub_Z.det)]
variable (hΔp : MvPolynomial.map (Int.castRingHom (ZMod p))
  (M.Δ * curveDenominator E) ≠ 0)

def integralCoefficientToModP : MvPolynomial (Fin 40) ℤ →+* GenericFieldModP p :=
  (algebraMap (MvPolynomial (Fin 40) (ZMod p)) (GenericFieldModP p)).comp
    (MvPolynomial.map (Int.castRingHom (ZMod p)))

theorem commonTraceToModP_coefficient (P : MvPolynomial (Fin 40) ℤ) :
    spreadTraceToModP (M.Δ * curveDenominator E) p Fact.out hΔp
        (algebraMap (MvPolynomial (Fin 40) ℤ) (CommonTraceRing M E) P) =
      algebraMap (GenericFieldModP p) (PfaffianFieldModP p) (integralCoefficientToModP p P) := by
  rw [spreadCoefficient_algebraMap, spreadTraceToModP, IsLocalization.Away.lift_eq]
  change algebraMap (MvPolynomial (Fin 42) (ZMod p)) (PfaffianFieldModP p)
      (MvPolynomial.map (Int.castRingHom (ZMod p)) (PhiAlgHom ℤ P)) =
    algebraMap (GenericFieldModP p) (PfaffianFieldModP p)
      (algebraMap (MvPolynomial (Fin 40) (ZMod p)) (GenericFieldModP p)
        (MvPolynomial.map (Int.castRingHom (ZMod p)) P))
  rw [← IsScalarTower.algebraMap_apply (MvPolynomial (Fin 40) (ZMod p))
    (GenericFieldModP p) (PfaffianFieldModP p)]
  exact congrArg (algebraMap (MvPolynomial (Fin 42) (ZMod p)) (PfaffianFieldModP p))
    (RingHom.congr_fun (integerPhiAlgHom_natural (ZMod p)) P)

def smoothCoefficientToModP : Rloc ℤ →+* GenericFieldModP p :=
  coefficientSpecialization M E
    (spreadTraceToModP (M.Δ * curveDenominator E) p Fact.out hΔp)
    (integralCoefficientToModP p) (commonTraceToModP_coefficient M E p hΔp)

theorem smoothCoefficientToModP_algebraMap (P : MvPolynomial (Fin 40) ℤ) :
    smoothCoefficientToModP M E p hΔp
      (algebraMap (MvPolynomial (Fin 40) ℤ) (Rloc ℤ) P) = integralCoefficientToModP p P :=
  coefficientSpecialization_algebraMap M E _ _ _ P

theorem smoothCoefficientToModP_localizedF :
    MvPolynomial.map (smoothCoefficientToModP M E p hΔp) (localizedF ℤ) = genericFModP p := by
  have hU : MvPolynomial.map (MvPolynomial.map (Int.castRingHom (ZMod p))) (universalF ℤ) =
      universalF (ZMod p) := by
    simp only [universalF, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
      orbitPoly_map]
  have he : (smoothCoefficientToModP M E p hΔp).comp
      (algebraMap (MvPolynomial (Fin 40) ℤ) (Rloc ℤ)) = integralCoefficientToModP p :=
    RingHom.ext (smoothCoefficientToModP_algebraMap M E p hΔp)
  rw [localizedF, MvPolynomial.map_map, he]
  change MvPolynomial.map
    ((algebraMap (MvPolynomial (Fin 40) (ZMod p)) (GenericFieldModP p)).comp
      (MvPolynomial.map (Int.castRingHom (ZMod p)))) (universalF ℤ) = _
  rw [← MvPolynomial.map_map, hU]
  rfl

theorem commonTraceToModP_parameter (j : Fin 42) :
    spreadTraceToModP (M.Δ * curveDenominator E) p Fact.out hΔp (integralParameters M E j) =
      parametersModP p j := by
  rw [integralParameters, spreadTraceToModP, IsLocalization.Away.lift_eq]
  exact congrArg (algebraMap (MvPolynomial (Fin 42) (ZMod p)) (PfaffianFieldModP p))
    (MvPolynomial.map_X (Int.castRingHom (ZMod p)) j)

local instance modPIntegralAlgebra : Algebra (Rloc ℤ) (CommonTraceRing M E) :=
  smoothCoefficientAlgebra M E

def commonCurveToIntegralModP : Family.curveScheme (parametersModP p) ⟶
    Family.curveScheme (integralParameters M E) :=
  familyCurveMapTo (integralParameters M E)
    (spreadTraceToModP (M.Δ * curveDenominator E) p Fact.out hΔp)
    (parametersModP p) (commonTraceToModP_parameter M E p hΔp)

theorem commonCurveToIntegralModP_structure :
    commonCurveToIntegralModP M E p hΔp ≫
        curveStructure (K := Rloc ℤ) (integralParameters M E) =
      curveToKModP p ≫ Spec.map (CommRingCat.ofHom (smoothCoefficientToModP M E p hΔp)) :=
  familyCurveMapTo_curveStructure (integralParameters M E)
    (spreadTraceToModP (M.Δ * curveDenominator E) p Fact.out hΔp)
    (parametersModP p) (commonTraceToModP_parameter M E p hΔp)
    (smoothCoefficientToModP M E p hΔp)
    (coefficientSpecialization_compat M E _ _ (commonTraceToModP_coefficient M E p hΔp))

theorem commonCurveToIntegralModP_chart (i : Fin 2) :
    Family.chartOpen (parametersModP p) i ≤
      (commonCurveToIntegralModP M E p hΔp) ⁻¹ᵁ Family.chartOpen (integralParameters M E) i :=
  familyCurveMapTo_chartOpen_le (integralParameters M E)
    (spreadTraceToModP (M.Δ * curveDenominator E) p Fact.out hΔp)
    (parametersModP p) (commonTraceToModP_parameter M E p hΔp) i

theorem commonCurveToIntegralModP_cover (h6 : (6 : ZMod p) ≠ 0) (j : Fin 60) :
    (curveJacobianCoverModP p h6).open_ j ≤
      (commonCurveToIntegralModP M E p hΔp) ⁻¹ᵁ
        (QcrCartierTheorem.curveJacobianCover (integralParameters M E) (localizedF ℤ)
          localizedF_homogeneous localizedF_smooth (integralEquation_mem M E)).open_ j := by
  change QcrCartierTheorem.curveJacobianOpen (parametersModP p) (genericFModP p)
    (curveCoverEquiv j).1 (curveCoverEquiv j).2 ≤ _
  rw [← smoothCoefficientToModP_localizedF M E p hΔp]
  exact familyCurveMapTo_jacobianOpen_le (integralParameters M E)
    (spreadTraceToModP (M.Δ * curveDenominator E) p Fact.out hΔp)
    (parametersModP p) (commonTraceToModP_parameter M E p hΔp)
    (smoothCoefficientToModP M E p hΔp)
    (coefficientSpecialization_compat M E _ _ (commonTraceToModP_coefficient M E p hΔp))
    (localizedF ℤ) _ _

theorem commonIntegralCocycle_baseChange (h6 : (6 : ZMod p) ≠ 0) (a : Fin 33) :
    cechBaseChange (smoothCoefficientToModP M E p hΔp)
      (commonCurveToIntegralModP_structure M E p hΔp)
      (commonCurveToIntegralModP_cover M E p hΔp h6) 3 1
      (QcrCartierTheorem.pullbackGammaOf (integralParameters M E) (localizedF ℤ)
        localizedF_homogeneous localizedF_smooth (integralEquation_mem M E)
        (orbitPoly (Rloc ℤ) (B6 a))) = pullbackGammaModP p h6 a := by
  have hgen (F' : MvPolynomial (Fin 6) (GenericFieldModP p))
      (hF' : F'.IsHomogeneous 6) (hs' : SmoothWitness F')
      (hc' : MvPolynomial.map (algebraMap (GenericFieldModP p) (PfaffianFieldModP p)) F' ∈
        incidenceIdeal (parametersModP p))
      (P' : MvPolynomial (Fin 6) (GenericFieldModP p))
      (hFF' : MvPolynomial.map (smoothCoefficientToModP M E p hΔp) (localizedF ℤ) = F')
      (hPP' : MvPolynomial.map (smoothCoefficientToModP M E p hΔp)
        (orbitPoly (Rloc ℤ) (B6 a)) = P')
      (hVW : ∀ j : Fin 60,
        (QcrCartierTheorem.curveJacobianCover (parametersModP p) F' hF' hs' hc').open_ j ≤
          (commonCurveToIntegralModP M E p hΔp) ⁻¹ᵁ
            (QcrCartierTheorem.curveJacobianCover (integralParameters M E) (localizedF ℤ)
              localizedF_homogeneous localizedF_smooth (integralEquation_mem M E)).open_ j) :
      cechBaseChange (smoothCoefficientToModP M E p hΔp)
        (commonCurveToIntegralModP_structure M E p hΔp) hVW 3 1
        (QcrCartierTheorem.pullbackGammaOf (integralParameters M E) (localizedF ℤ)
          localizedF_homogeneous localizedF_smooth (integralEquation_mem M E)
          (orbitPoly (Rloc ℤ) (B6 a))) =
        QcrCartierTheorem.pullbackGammaOf (parametersModP p) F' hF' hs' hc' P' := by
    subst F'
    subst P'
    exact cechBaseChange_pullbackGammaOf (integralParameters M E)
      (spreadTraceToModP (M.Δ * curveDenominator E) p Fact.out hΔp)
      (parametersModP p) (commonTraceToModP_parameter M E p hΔp)
      (smoothCoefficientToModP M E p hΔp)
      (coefficientSpecialization_compat M E _ _ (commonTraceToModP_coefficient M E p hΔp))
      (localizedF ℤ) (orbitPoly (Rloc ℤ) (B6 a)) localizedF_homogeneous localizedF_smooth
      (integralEquation_mem M E) hF' hs' hc'
  exact hgen (genericFModP p) (genericFModP_homogeneous p) (genericFModP_smooth p h6)
    (genericFModP_mem_incidence p) (orbitPoly (GenericFieldModP p) (B6 a))
    (smoothCoefficientToModP_localizedF M E p hΔp) (by rw [orbitPoly_map])
    (commonCurveToIntegralModP_cover M E p hΔp h6)

variable [Algebra.Etale (RatFunc (PfaffianFieldModP p)) (CurveFiberModP p)]

/-- The concrete common integral lift computes the actual geometric trace after
reduction, without any comparison of the choices of affine primitives. -/
theorem geometricTraceModP_eq_commonIntegral_residue
    (h6 : (6 : ZMod p) ≠ 0) (hres : ¬ (p : ℤ) ∣ ordinaryResidueBadInteger) (a : Fin 33) :
    geometricTraceModP p h6 hres a =
      overlapResidueModP p
        (deRhamSecBaseChange (smoothCoefficientToModP M E p hΔp)
          (commonCurveToIntegralModP_structure M E p hΔp)
          (inf_le_inf (commonCurveToIntegralModP_chart M E p hΔp 0)
            (commonCurveToIntegralModP_chart M E p hΔp 1)) 3
          (commonIntegralLift M E a).θ₀inf) :=
  QcrCartierTraceEq.geometricTraceModP_eq_specialized_residue p h6 hres
    (smoothCoefficientToModP M E p hΔp) (commonCurveToIntegralModP_structure M E p hΔp)
    (commonCurveToIntegralModP_chart M E p hΔp 0)
    (commonCurveToIntegralModP_chart M E p hΔp 1)
    (commonCurveToIntegralModP_cover M E p hΔp h6) (commonIntegralLift M E a) a
    (commonIntegralCocycle_baseChange M E p hΔp h6 a)

end ModPSpecialization

section LocalizedProjection

variable {R : Type} [CommRing R] (t : Fin 42 → R) (h : Polynomial R)

abbrev ProjectionLine := Localization.Away (Polynomial.X * h)
abbrev ProjectionAlgebra := ProjectionLine h ⊗[Polynomial R] Family.AffineRing t 0

local instance projectionAlgebraCommRing : CommRing (ProjectionAlgebra t h) :=
  Algebra.TensorProduct.instCommRing

local instance overlapCommRing : CommRing (Family.OverlapRing t 0) :=
  inferInstanceAs (CommRing (Localization.Away (Family.coordinate t 0)))

def projectionAffineHom : Family.AffineRing t 0 →ₐ[R] ProjectionAlgebra t h :=
  (Algebra.TensorProduct.includeRight : Family.AffineRing t 0 →ₐ[Polynomial R]
    ProjectionAlgebra t h).restrictScalars R

theorem projectionAffineHom_coordinate_isUnit :
    IsUnit (projectionAffineHom t h (Family.coordinate t 0)) := by
  have hc : Family.coordinate t 0 =
      algebraMap (Polynomial R) (Family.AffineRing t 0) Polynomial.X :=
    (Polynomial.aeval_X _).symm
  rw [hc]
  change IsUnit ((Algebra.TensorProduct.includeRight :
    Family.AffineRing t 0 →ₐ[Polynomial R] ProjectionAlgebra t h)
    (algebraMap (Polynomial R) (Family.AffineRing t 0) Polynomial.X))
  rw [AlgHom.commutes]
  rw [IsScalarTower.algebraMap_apply (Polynomial R) (ProjectionLine h) (ProjectionAlgebra t h)]
  have hu : IsUnit (algebraMap (Polynomial R) (ProjectionLine h) Polynomial.X) :=
    IsLocalization.Away.isUnit_of_dvd (Polynomial.X * h) (dvd_mul_right _ _)
  exact hu.map (algebraMap (ProjectionLine h) (ProjectionAlgebra t h))

/-- The integral overlap enters the same localized projection algebra on all fibers. -/
def projectionOverlapHom : Family.OverlapRing t 0 →+* ProjectionAlgebra t h :=
  IsLocalization.Away.lift (S := Family.OverlapRing t 0) (Family.coordinate t 0)
    (g := (projectionAffineHom t h).toRingHom)
    (projectionAffineHom_coordinate_isUnit t h)

theorem projectionOverlapHom_localize (a : Family.AffineRing t 0) :
    projectionOverlapHom t h (Family.localize t 0 a) = projectionAffineHom t h a :=
  IsLocalization.Away.lift_eq (Family.coordinate t 0)
    (g := (projectionAffineHom t h).toRingHom)
    (S := Family.OverlapRing t 0)
    (projectionAffineHom_coordinate_isUnit t h) a

def projectionOverlapAlgHom : Family.OverlapRing t 0 →ₐ[R] ProjectionAlgebra t h where
  __ := projectionOverlapHom t h
  commutes' r := by
    rw [IsScalarTower.algebraMap_apply R (Family.AffineRing t 0) (Family.OverlapRing t 0)]
    exact (projectionOverlapHom_localize t h _).trans ((projectionAffineHom t h).commutes r)

local instance projectionLineFormallyEtale :
    Algebra.FormallyEtale (Polynomial R) (ProjectionLine h) :=
  Algebra.FormallyEtale.of_isLocalization (.powers (Polynomial.X * h))

variable {K : Type} [CommRing K] [Algebra K R]

/-- The projection line has an integral top coordinate on the localized chart. -/
def projectionTopBasis (b : Module.Basis (Fin 2) R (KaehlerDifferential K R)) :
    Module.Basis (Set.powersetCard (Fin 3) 3) (ProjectionLine h)
      (deRhamModule K (ProjectionLine h) 3) :=
  (((projectionKaehlerBasis K R b).exteriorPower 3).baseChange (ProjectionLine h)).map
    (deRhamModuleBaseChange K (Polynomial R) (ProjectionLine h) 3)

theorem projectionTopBasis_top (b : Module.Basis (Fin 2) R (KaehlerDifferential K R)) :
    projectionTopBasis h b polyTopIdx =
      deRhamMap (IsScalarTower.toAlgHom K (Polynomial R) (ProjectionLine h)) 3
        ((projectionKaehlerBasis K R b).exteriorPower 3 polyTopIdx) := by
  simp only [projectionTopBasis, Module.Basis.map_apply, Module.Basis.baseChange_apply,
    deRhamModuleBaseChange_tmul, one_smul]

end LocalizedProjection

end QcrCartierTraceEqFinal

import Proposal.GeometricIncidenceFamilyContainment
import Proposal.GenericNativeAmbientDefinitions
import Proposal.GenericMonicGradientCertificate
import Proposal.GeometricLiteralIncidenceTimeFamily

/-!
# The projections of the moving curve correspondence

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## Coefficient specialization of the weighted sextic hypersurface

An exact identity between the two sextic equations defines a morphism of
their weighted projective hypersurfaces over the specified coefficient
map. The homogeneous ring map fixes each of the five geometric variables.
-/

noncomputable section
namespace CycleQ2ThreefoldCoefficientMap

open CategoryTheory AlgebraicGeometry MvPolynomial CycleQ2GeometricIncidenceProj
  CycleQ2IncidenceNormalForm CycleQ2IncidenceUniversalChart CycleQ2IncidenceImageLine
  CycleQ2IncidenceFamilyContainment

variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →+* S) (y : ParameterIndex → R) (u : ParameterIndex → S)
    (hF : map φ (pointEquationF y) = pointEquationF u)

def graded : sexticGrade y →+*ᵍ sexticGrade u where
  toRingHom := Ideal.Quotient.lift (sexticIdeal y)
    ((Ideal.Quotient.mk _).comp (map φ)) <| by
      change Ideal.span {pointEquationF y} ≤ RingHom.ker _
      apply (Ideal.span_singleton_le_iff_mem _).mpr
      change Ideal.Quotient.mk (sexticIdeal u) (map φ (pointEquationF y)) = 0
      rw [hF, weightedThreefold_equation_zero]
  map_mem := by
    intro n q hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact ⟨map φ p, (polynomialCoefficientMap φ).map_mem hp, rfl⟩

theorem irrelevant_le :
    HomogeneousIdeal.irrelevant (sexticGrade u) ≤
      (HomogeneousIdeal.irrelevant (sexticGrade y)).map (graded φ y u hF) := by
  let J := ((HomogeneousIdeal.irrelevant (sexticGrade y)).map (graded φ y u hF)).toIdeal
  have hvars : Ideal.span (Set.range (X : Fin 5 → MvPolynomial (Fin 5) S)) ≤
      Ideal.comap (Ideal.Quotient.mk (sexticIdeal u)) J := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    have hx := HomogeneousIdeal.mem_irrelevant_of_mem (sexticGrade y) (geometricWeight_pos j)
      (show Ideal.Quotient.mk (sexticIdeal y) (X j) ∈ sexticGrade y (geometricWeight j) from
        ⟨X j, isWeightedHomogeneous_X R geometricWeight j, rfl⟩)
    have hc := Ideal.mem_map_of_mem (graded φ y u hF) hx
    change Ideal.Quotient.mk (sexticIdeal u) (map φ (X j)) ∈ J at hc
    change Ideal.Quotient.mk (sexticIdeal u) (X j) ∈ J
    simpa only [map_X] using hc
  apply toIdeal_le_toIdeal_iff.mp
  apply (HomogeneousIdeal.toIdeal_irrelevant_le (sexticGrade u)).mpr
  intro n hn z hz
  obtain ⟨p, hp, rfl⟩ := hz
  exact hvars (homogeneous_mem_variableIdeal hn hp)

def morphism : weightedThreefold u ⟶ weightedThreefold y :=
  Proj.map (graded φ y u hF) (irrelevant_le φ y u hF)

theorem morphism_overBase :
    morphism φ y u hF ≫ weightedThreefoldToBase y =
      weightedThreefoldToBase u ≫ Spec.map (CommRingCat.ofHom φ) := by
  unfold morphism weightedThreefoldToBase
  rw [← Category.assoc, projectiveMap_toSpecZero, Category.assoc, ← Spec.map_comp,
    Category.assoc, ← Spec.map_comp]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  apply Subtype.ext
  change Ideal.Quotient.mk (sexticIdeal u) (map φ (C c)) = Ideal.Quotient.mk _ (C (φ c))
  rw [map_C]

end CycleQ2ThreefoldCoefficientMap
end

/-!
## The two maps of the moving curve correspondence

The moving projective family over the pointed complex parameter curve maps
to the fixed coefficient fibre of the universal invariant sextic. The map
comes from the coordinates of the original embedded section and the exact
identity of its defining sextic along the fixed-sextic slice.
-/

noncomputable section
namespace CycleQ2LiteralIncidenceCylinderMap

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
  CycleQ2IncidenceNormalForm CycleQ2IncidenceUniversalChart CycleQ2IncidenceImageLine
  CycleQ2IncidenceGenericPointSemantics CycleQ2GeometricIncidenceProj
  CycleQ2IncidenceFamilyContainment CycleQ2IncidenceTimeCurve CycleQ2IncidenceEtaleParameter
  CycleQ2RelativeConstantCurve CycleQ2LiteralIncidenceTimeCurve CycleQ2LiteralIncidenceTimeFamily

attribute [local instance] CycleQ2IncidenceTimeCurve.timeParameterCommRing

theorem universal_to_incidence :
    map sexticToParameter (pointEquationF universalPoint) = pointEquationF incidencePoint := by
  simp only [pointEquationF, pointMap_familyF, map_fullInvariantPolynomial]
  apply congrArg (fullInvariantPolynomial 6)
  funext j
  change sexticToParameter (X j) = incidencePoint (Sum.inr (Sum.inl j))
  rw [sexticToParameter_X, incidence_sextic_fixed]

/-- The fixed complex fibre with all independent sextic coefficients at
their literal seed values. -/
abbrev FixedThreefold := pullback seedSextic universalAmbientToBase

def originalToAmbient (t : Fin 3 → ℂ) :
    relativeCurve incidencePoint t ⟶ weightedThreefold universalPoint :=
  relativeCurveToSurface incidencePoint t ≫ surfaceToThreefold incidencePoint ≫
    CycleQ2ThreefoldCoefficientMap.morphism sexticToParameter universalPoint incidencePoint
      universal_to_incidence

theorem original_over_coefficients (t : Fin 3 → ℂ) :
    originalToAmbient t ≫ universalAmbientToBase =
      relativeCurveToBase incidencePoint t ≫ parameterToSextics := by
  simp only [originalToAmbient, universalAmbientToBase, relativeCurveToBase,
    Category.assoc, CycleQ2ThreefoldCoefficientMap.morphism_overBase]
  rw [← Category.assoc (surfaceToThreefold incidencePoint), surfaceToThreefold_toBase]
  rfl

/-- The second correspondence projection. The first is the actual proper
section family projection `toCurve t`. -/
def toFixedThreefold (t : Fin 3 → ℂ) : Family t ⟶ FixedThreefold :=
  pullback.lift (toCurve t ≫ toComplex) (toOriginal t ≫ originalToAmbient t) <| by
    rw [Category.assoc, Category.assoc, original_over_coefficients]
    change toCurve t ≫ (pullback.fst seedSextic parameterToSextics ≫ seedSextic) = _
    rw [pullback.condition, ← Category.assoc, ← Category.assoc]
    exact congrArg (fun f => f ≫ parameterToSextics)
      (pullback.condition (f := toIncidence) (g := relativeCurveToBase incidencePoint t))

@[reassoc, simp] theorem toFixedThreefold_overComplex (t : Fin 3 → ℂ) :
    toFixedThreefold t ≫ pullback.fst seedSextic universalAmbientToBase = toCurve t ≫ toComplex :=
  pullback.lift_fst _ _ _

@[reassoc, simp] theorem toFixedThreefold_original (t : Fin 3 → ℂ) :
    toFixedThreefold t ≫ pullback.snd seedSextic universalAmbientToBase =
      toOriginal t ≫ originalToAmbient t := pullback.lift_snd _ _ _

end CycleQ2LiteralIncidenceCylinderMap
end

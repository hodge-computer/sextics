import Proposal.GenericIncidenceParameterDefinitions
import Proposal.GeometricHodgeThreefold

/-! The original incidence sextic and projective ambient definitions, separated
from the moving-curve constructions. Public names and defining expressions are
retained; the polynomial type alias is expanded in `familyF`.
Prepared with OpenAI ChatGPT assistance. -/
set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceUniversalChart
open MvPolynomial
abbrev ParameterPolynomial (R : Type*) [CommRing R] := MvPolynomial ParameterIndex R

end CycleQ2IncidenceUniversalChart

namespace CycleQ2IncidenceBasepointOpen
open MvPolynomial CycleQ2IncidenceNormalForm CycleQ2IncidenceUniversalChart
abbrev Coeff := ParameterPolynomial ℂ
def rawSexticCoefficient (e : FullInvariantIndex 6) : Coeff := X (Sum.inr (Sum.inl e))
def familyF : MvPolynomial (Fin 5) Coeff := fullInvariantPolynomial 6 rawSexticCoefficient
end CycleQ2IncidenceBasepointOpen

namespace CycleQ2IncidenceImageLine
open MvPolynomial CycleQ2IncidenceNormalForm CycleQ2IncidenceUniversalChart CycleQ2IncidenceBasepointOpen CycleQ2IncidenceGenericPointSemantics
variable {S : Type} [CommRing S] [Algebra ℂ S]
def pointMap (y : ParameterIndex → S) : Coeff →+* S := (aeval y).toRingHom
theorem pointMap_familyF (y : ParameterIndex → S) :
    map (pointMap y) familyF=fullInvariantPolynomial 6 (pointSextic y) := by
  rw [familyF,map_fullInvariantPolynomial]
  congr 1
  funext j
  simp only [Function.comp_apply,pointMap,rawSexticCoefficient,AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe,aeval_X,pointSextic]
end CycleQ2IncidenceImageLine

namespace CycleQ2GeometricIncidenceProj
open MvPolynomial CycleQ2IncidenceNormalForm CycleQ2IncidenceUniversalChart CycleQ2IncidenceImageLine CycleQ2IncidenceGenericPointSemantics
variable {S : Type} [CommRing S] [Algebra ℂ S]
def pointEquationF (y : ParameterIndex → S) : MvPolynomial (Fin 5) S :=
  map (pointMap y) CycleQ2IncidenceBasepointOpen.familyF
theorem pointEquationF_homogeneous (y : ParameterIndex → S) :
    pointEquationF y ∈ PolynomialGrade S 6 := by
  rw [pointEquationF, pointMap_familyF]
  exact homogeneous_of_character (fullInvariantPolynomial_homogeneous 6 (pointSextic y))
end CycleQ2GeometricIncidenceProj

namespace CycleQ2IncidenceFamilyContainment
open CategoryTheory AlgebraicGeometry MvPolynomial CycleQ2IncidenceUniversalChart CycleQ2GeometricIncidenceProj
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {S : Type} [CommRing S] [Algebra ℂ S]
def sexticIdeal (y : ParameterIndex → S) : Ideal (MvPolynomial (Fin 5) S) :=
  Ideal.span {pointEquationF y}

theorem sexticIdeal_homogeneous (y : ParameterIndex → S) :
    (sexticIdeal y).IsHomogeneous (PolynomialGrade S) := by
  apply Ideal.homogeneous_span
  intro p hp
  obtain rfl := Set.mem_singleton_iff.mp hp
  exact ⟨6, pointEquationF_homogeneous y⟩

abbrev SexticRing (y : ParameterIndex → S) :=
  MvPolynomial (Fin 5) S ⧸ sexticIdeal y

abbrev sexticGrade (y : ParameterIndex → S) (n : ℕ) : Submodule S (SexticRing y) :=
  CycleQ2GeometricProjectiveCurve.HomogeneousQuotient.grade
    (PolynomialGrade S) (sexticIdeal y) n

instance sexticGradedRing (y : ParameterIndex → S) : GradedRing (sexticGrade y) :=
  CycleQ2GeometricProjectiveCurve.HomogeneousQuotient.gradedRing
    (PolynomialGrade S) (sexticIdeal y) (sexticIdeal_homogeneous y)

/-- The literal weighted F=0 projective scheme. No dimension or
smoothness property is included in this definition. -/
def weightedThreefold (y : ParameterIndex → S) : Scheme := Proj (sexticGrade y)

def weightedThreefoldToBase (y : ParameterIndex → S) :
    weightedThreefold y ⟶ Spec (CommRingCat.of S) :=
  Proj.toSpecZero (sexticGrade y) ≫
    Spec.map (CommRingCat.ofHom (algebraMap S (sexticGrade y 0)))
end CycleQ2IncidenceFamilyContainment
end
#print axioms CycleQ2IncidenceFamilyContainment.sexticIdeal_homogeneous

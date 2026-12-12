import Proposal.GeometricLiteralAmbientProjFiberPolynomial
import Proposal.GeometricGradedAwaySpecialization
import Proposal.GenericProjectiveCoefficientNaturality
import Proposal.GeometricHodgeThreefold

/-! Original declarations extracted for the actual generic fixed-space
comparison. Public names and mathematical definitions are retained.
Prepared with OpenAI ChatGPT assistance. -/

set_option autoImplicit false
noncomputable section

namespace CycleQ2HodgeTwistCoefficientChange
open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricIncidenceProj (geometricWeight PolynomialGrade)
open CycleQ2GeometricHodgeThreefold
open CycleQ2GradedAwaySpecialization (awayMapOfEq)
variable {R S : Type} [CommRing R] [CommRing S]
  (φ : CoeffRing →+* R) (ρ : R →+* S)

theorem equation_map : MvPolynomial.map ρ (equation φ) = equation (ρ.comp φ) := by
  rw [equation, equation, MvPolynomial.map_map]

private theorem equation_ideal_map :
    (Ideal.span {equation φ}).map (MvPolynomial.map ρ) =
      Ideal.span {equation (ρ.comp φ)} := by
  rw [Ideal.map_span, Set.image_singleton, equation_map]

/-- Coefficient change on the unchanged weighted homogeneous quotient. -/
def gradedMap : grade φ →+*ᵍ grade (ρ.comp φ) :=
  CycleQ2LiteralAmbientProjFiberPolynomial.graded ρ
    (Ideal.span {equation φ}) (Ideal.span {equation (ρ.comp φ)})
    (equation_ideal_map φ ρ)

@[simp] theorem gradedMap_quotient (p : MvPolynomial (Fin 5) R) :
    gradedMap φ ρ (quotient φ p) = quotient (ρ.comp φ) (MvPolynomial.map ρ p) := rfl

@[simp] theorem gradedMap_coord (i : Fin 5) :
    gradedMap φ ρ (coord φ i) = coord (ρ.comp φ) i := by
  change quotient (ρ.comp φ) (MvPolynomial.map ρ (X i)) = quotient (ρ.comp φ) (X i)
  rw [MvPolynomial.map_X]

theorem gradedMap_irrelevant : HomogeneousIdeal.irrelevant (grade (ρ.comp φ)) ≤
    (HomogeneousIdeal.irrelevant (grade φ)).map (gradedMap φ ρ) := by
  apply toIdeal_le_toIdeal_iff.mp
  apply (HomogeneousIdeal.toIdeal_irrelevant_le (grade (ρ.comp φ))).mpr
  rintro n hn _ ⟨p,hp,rfl⟩
  let J := ((HomogeneousIdeal.irrelevant (grade φ)).map (gradedMap φ ρ)).toIdeal
  have hvars : Ideal.span (Set.range (X : Fin 5 → MvPolynomial (Fin 5) S)) ≤
      J.comap (quotient (ρ.comp φ)) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change coord (ρ.comp φ) i ∈ J
    rw [← gradedMap_coord φ ρ i]
    exact Ideal.mem_map_of_mem (gradedMap φ ρ)
      (HomogeneousIdeal.mem_irrelevant_of_mem (grade φ)
        (CycleQ2IncidenceFamilyContainment.geometricWeight_pos i) (coord_mem_grade φ i))
  exact hvars (CycleQ2IncidenceFamilyContainment.homogeneous_mem_variableIdeal hn hp)

/-- The actual projective morphism induced by the given coefficient map. -/
def morphism : threefold (ρ.comp φ) ⟶ threefold φ :=
  Proj.map (gradedMap φ ρ) (gradedMap_irrelevant φ ρ)

@[simp] theorem morphism_preimage_coordinate (i : Fin 4) :
    morphism φ ρ ⁻¹ᵁ coordinateOpen φ i = coordinateOpen (ρ.comp φ) i := by
  change Proj.map (gradedMap φ ρ) (gradedMap_irrelevant φ ρ) ⁻¹ᵁ
      Proj.basicOpen (grade φ) (coord φ i.castSucc) = _
  rw [Proj.map_preimage_basicOpen, gradedMap_coord]
  rfl
def chartMap (i : Fin 4) : ChartRing φ i →+* ChartRing (ρ.comp φ) i :=
  awayMapOfEq (gradedMap φ ρ) (coord φ i.castSucc) (coord (ρ.comp φ) i.castSucc)
    (gradedMap_coord φ ρ i.castSucc)
end CycleQ2HodgeTwistCoefficientChange

end

import Proposal.DeformedConic
import HodgeComputer.Constructions.PolynomialCurves.ComplexPoint

noncomputable section
namespace DeformedConic
open ResidueCalculus
local instance complexConic_local_1 : Fact (Nat.Prime 5) := ⟨by decide⟩

def integerParameters : Fin 3 → ℤ := ![4,4,4]
lemma integerParameters_cast : (fun j => (Int.castRingHom K) (integerParameters j))=parameters := by
  funext j
  fin_cases j <;> norm_num [integerParameters,parameters]
def integerEquations : Fin 13 → MvPolynomial (Fin 13) ℤ :=
  equations 1 0 integerParameters

lemma integer_seed_eval (P : MvPolynomial (Fin 13) ℤ) :
    MvPolynomial.aeval seed P =
      MvPolynomial.eval₂Hom (RingHom.id K) seed (MvPolynomial.map (Int.castRingHom K) P) := by
  rw [MvPolynomial.eval₂Hom_map_hom]
  rfl
lemma integer_seed_equations (i : Fin 13) :
    MvPolynomial.aeval seed (integerEquations i)=0 := by
  rw [integer_seed_eval,integerEquations,equations_map]
  simpa only [map_one,map_zero,integerParameters_cast] using seed_equations i
lemma integer_seed_jacobian : IsUnit (Matrix.det (fun i j =>
    MvPolynomial.aeval seed (MvPolynomial.pderiv i (integerEquations j)))) := by
  have hm : (fun i j : Fin 13 => MvPolynomial.aeval seed
      (MvPolynomial.pderiv i (integerEquations j)))=seedJacobian.transpose := by
    funext i j
    rw [integer_seed_eval,integerEquations,equations_pderiv_map]
    simp only [map_one,map_zero,integerParameters_cast,seedJacobian,Matrix.transpose_apply]
  rw [hm,Matrix.det_transpose]
  exact seed_jacobian_unit

instance integer_incidence_nontrivial : Nontrivial (SquareEtaleRing integerEquations) :=
  square_system_jacobian_nontrivial integerEquations seed
    integer_seed_equations integer_seed_jacobian

theorem exists_complex_conic_coefficients :
    ∃ v : Fin 13 → ℂ, (∀ i, MvPolynomial.aeval v (integerEquations i)=0) ∧
      IsUnit (Matrix.det (fun i j => MvPolynomial.aeval v
        (MvPolynomial.pderiv i (integerEquations j)))) :=
  complex_point_of_etale_nontrivial integerEquations

#print axioms exists_complex_conic_coefficients
end DeformedConic

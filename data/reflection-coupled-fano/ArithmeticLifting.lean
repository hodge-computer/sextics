import Proposal.ArithmeticEndpoint
import HodgeComputer.Constructions.PolynomialCurves.OpenIncidence
import Proposal.ConicSeedIncidence

/-!
Arithmetic lifting of the exact free conic to the generic complex endpoint.
The characteristic-eleven special fiber makes the doubly localized incidence
nontrivial; étaleness, flatness, and the injective endpoint map then give a
finite separable generic field factor. All 12 equations, the normal Jacobian,
and the transverse coefficient survive in that field factor.
-/

noncomputable section

namespace ReflectionCoupledFano.Arithmetic

open ResidueCalculus

instance genericAlgebra : Algebra EndpointBase GenericEndpoint := genericMap.toAlgebra

def integralEquations : Index → MvPolynomial Index EndpointBase :=
  equations (algebraMap Base EndpointBase coupling) (Endpoint.point coupling)

abbrev GenericIncidence := OpenSquareGeneric GenericEndpoint integralEquations (1, 0)

section SpecialFiber

theorem integralEquations_specialize (i : Index) :
    MvPolynomial.map specialEndpointMap (integralEquations i) =
      equations seedCoupling modEndpoint i := by
  rw [integralEquations, equations_map]
  simp only [specialEndpointMap_coefficient, specialMap_coupling,
    specialEndpointMap_point, seedCoupling, modEndpoint]

theorem integralDerivatives_specialize (i k : Index) :
    MvPolynomial.map specialEndpointMap
      (MvPolynomial.pderiv k (integralEquations i)) =
      MvPolynomial.pderiv k (equations seedCoupling modEndpoint i) := by
  rw [← MvPolynomial.pderiv_map, integralEquations_specialize]

theorem integralSeed_solution (i : Index) :
    MvPolynomial.eval₂Hom specialEndpointMap modCoefficients
      (integralEquations i) = 0 := by
  have h := modEquations_zero i
  rw [← integralEquations_specialize i, MvPolynomial.eval₂Hom_map_hom] at h
  simpa only [RingHom.id_comp] using h

theorem integralSeed_jacobian
    (hunit : IsUnit (Matrix.det (fun i k : Index =>
      MvPolynomial.eval₂Hom (RingHom.id SeedField) modCoefficients
        (MvPolynomial.pderiv k (equations seedCoupling modEndpoint i))))) :
    IsUnit (Matrix.det (fun i k : Index =>
      MvPolynomial.eval₂Hom specialEndpointMap modCoefficients
        (MvPolynomial.pderiv i (integralEquations k)))) := by
  have he (i k : Index) :
      MvPolynomial.eval₂Hom specialEndpointMap modCoefficients
        (MvPolynomial.pderiv k (integralEquations i)) =
      MvPolynomial.eval₂Hom (RingHom.id SeedField) modCoefficients
        (MvPolynomial.pderiv k (equations seedCoupling modEndpoint i)) := by
    rw [← integralDerivatives_specialize i k,
      MvPolynomial.eval₂Hom_map_hom, RingHom.id_comp]
  have hM : (fun i k : Index =>
      MvPolynomial.eval₂Hom specialEndpointMap modCoefficients
        (MvPolynomial.pderiv i (integralEquations k))) =
      Matrix.transpose (fun i k : Index =>
        MvPolynomial.eval₂Hom (RingHom.id SeedField) modCoefficients
          (MvPolynomial.pderiv k (equations seedCoupling modEndpoint i))) := by
    funext i k
    exact he k i
  rw [hM]
  exact (congrArg IsUnit (Matrix.det_transpose _)).mpr hunit

theorem exists_generic_field_of_seed
    (hunit : IsUnit (Matrix.det (fun i k : Index =>
      MvPolynomial.eval₂Hom (RingHom.id SeedField) modCoefficients
        (MvPolynomial.pderiv k (equations seedCoupling modEndpoint i))))) :
    ∃ I : Ideal GenericIncidence, I.IsMaximal ∧
      Module.Finite GenericEndpoint (GenericIncidence ⧸ I) ∧
      Algebra.IsSeparable GenericEndpoint (GenericIncidence ⧸ I) ∧
      (∀ i, MvPolynomial.aeval
        (openGenericCoordinates integralEquations (1, 0) I) (integralEquations i) = 0) ∧
      IsUnit (Matrix.det (fun i k => MvPolynomial.aeval
        (openGenericCoordinates integralEquations (1, 0) I)
          (MvPolynomial.pderiv i (integralEquations k)))) ∧
      IsUnit (openGenericCoordinates integralEquations (1, 0) I (1, 0)) := by
  let _ : Algebra EndpointBase SeedField := specialEndpointMap.toAlgebra
  apply openSquare_exists_fieldFactor integralEquations modCoefficients
    integralSeed_solution (integralSeed_jacobian hunit) (1, 0)
    (isUnit_iff_ne_zero.mpr modCoefficient_linear_ne_zero)
  exact genericMap_injective

end SpecialFiber

end ReflectionCoupledFano.Arithmetic

#print axioms ReflectionCoupledFano.Arithmetic.exists_generic_field_of_seed

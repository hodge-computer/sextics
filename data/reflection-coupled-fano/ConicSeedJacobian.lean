import Proposal.ConicSeedIncidence

noncomputable section

namespace ReflectionCoupledFano

open Polynomial

def modJacobian : Matrix Index Index SeedField := fun i k =>
  MvPolynomial.eval₂Hom (RingHom.id SeedField) modCoefficients
    (MvPolynomial.pderiv k (equations seedCoupling modEndpoint i))

lemma modJacobian_eq : modJacobian = seedMatrix := by
  ext i k
  rw [modJacobian, equations_pderiv_eval₂]
  simp only [RingHom.id_apply, modCurve_value, seedCurve_gradient,
    coeff_mul_X_pow', seedGradient_coeff]
  rfl

lemma modJacobian_det_isUnit : IsUnit modJacobian.det := by
  rw [modJacobian_eq]
  exact seedMatrix_det_isUnit

lemma modJacobian_polynomial_det_isUnit :
    IsUnit (MvPolynomial.eval₂Hom (RingHom.id SeedField) modCoefficients
      (Matrix.det (fun i k : Index => MvPolynomial.pderiv k
        (equations seedCoupling modEndpoint i)))) := by
  exact (congrArg IsUnit (RingHom.map_det _ _)).mpr modJacobian_det_isUnit

end ReflectionCoupledFano

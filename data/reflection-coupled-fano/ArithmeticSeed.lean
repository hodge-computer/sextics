import Proposal.ArithmeticLifting
import Proposal.ConicSeedJacobian

/-!
Closed seed instantiation of the arithmetic lifting theorem. The explicit
weighted conic over `ZMod 11` and its kernel-checked twelve-by-twelve Jacobian
inverse produce the generic characteristic-zero field factor directly over the
prime field, without a field extension or finite-precision lifting calculation.
-/

noncomputable section

namespace ReflectionCoupledFano.Arithmetic

open ResidueCalculus

theorem exists_generic_field :
    ∃ I : Ideal GenericIncidence, I.IsMaximal ∧
      Module.Finite GenericEndpoint (GenericIncidence ⧸ I) ∧
      Algebra.IsSeparable GenericEndpoint (GenericIncidence ⧸ I) ∧
      (∀ i, MvPolynomial.aeval
        (openGenericCoordinates integralEquations (1, 0) I) (integralEquations i) = 0) ∧
      IsUnit (Matrix.det (fun i k => MvPolynomial.aeval
        (openGenericCoordinates integralEquations (1, 0) I)
          (MvPolynomial.pderiv i (integralEquations k)))) ∧
      IsUnit (openGenericCoordinates integralEquations (1, 0) I (1, 0)) :=
  exists_generic_field_of_seed modJacobian_det_isUnit

end ReflectionCoupledFano.Arithmetic

#print axioms ReflectionCoupledFano.Arithmetic.exists_generic_field

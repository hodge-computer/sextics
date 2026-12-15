import Proposal.ArithmeticBase
import Proposal.EndpointDomain
import Proposal.ConicSeed

/-!
The same endpoint section over `ℤ[1/7]`, over `ℂ`, and at the prime-field
conic over `ZMod 11`. The ring maps keep the coupling `5/7` fixed throughout
specialization and passage to the generic complex endpoint.
-/

noncomputable section

namespace ReflectionCoupledFano.Arithmetic

open Polynomial

abbrev EndpointBase := Endpoint.Ring coupling
abbrev ComplexEndpoint := Endpoint.Ring (complexMap coupling)
abbrev GenericEndpoint := Endpoint.Field (complexMap coupling)

def endpointMap : EndpointBase →+* ComplexEndpoint := Endpoint.map complexMap coupling

def genericMap : EndpointBase →+* GenericEndpoint :=
  (algebraMap ComplexEndpoint GenericEndpoint).comp endpointMap

theorem endpointMap_injective : Function.Injective endpointMap := by
  exact Endpoint.map_injective complexMap complexMap_injective coupling

theorem genericMap_injective : Function.Injective genericMap := by
  intro a b h
  apply endpointMap_injective
  apply IsFractionRing.injective ComplexEndpoint GenericEndpoint
  exact h

@[simp] theorem genericMap_point (i : Fin 6) :
    genericMap (Endpoint.point coupling i) =
      algebraMap ComplexEndpoint GenericEndpoint (Endpoint.point (complexMap coupling) i) := by
  fin_cases i <;> simp [genericMap, endpointMap, Endpoint.point]

@[simp] theorem genericMap_coefficient (r : Base) :
    genericMap (algebraMap Base EndpointBase r) =
      algebraMap ℂ GenericEndpoint (complexMap r) := by
  simp only [genericMap, RingHom.comp_apply, endpointMap, Endpoint.map_coefficient]
  exact (IsScalarTower.algebraMap_apply ℂ ComplexEndpoint GenericEndpoint (complexMap r)).symm

section SpecialFiber

def specialCoefficientMap : MvPolynomial (Fin 4) Base →+* SeedField :=
  MvPolynomial.eval₂Hom specialMap ![5, 0, 3, -4]

theorem specialEndpoint_relation :
    (Endpoint.polynomial coupling).eval₂ specialCoefficientMap (1 : SeedField) = 0 := by
  simp only [Endpoint.polynomial, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
  simp only [specialCoefficientMap, map_add, map_mul, map_pow, map_ofNat,
    MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', specialMap_coupling,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  decide

def specialEndpointMap : EndpointBase →+* SeedField :=
  AdjoinRoot.lift specialCoefficientMap (1 : SeedField) specialEndpoint_relation

@[simp] theorem specialEndpointMap_coefficient (r : Base) :
    specialEndpointMap (algebraMap Base EndpointBase r) = specialMap r := by
  change specialEndpointMap (AdjoinRoot.of _ (MvPolynomial.C r)) = _
  simp [specialEndpointMap, specialCoefficientMap]

theorem specialEndpointMap_point :
    (fun i => specialEndpointMap (Endpoint.point coupling i)) = ![1, 0, 5, 0, 3, -4] := by
  funext i
  fin_cases i <;>
    simp [specialEndpointMap, specialCoefficientMap, Endpoint.point,
      Endpoint.root, Endpoint.parameter]

end SpecialFiber

end ReflectionCoupledFano.Arithmetic

#print axioms ReflectionCoupledFano.Arithmetic.genericMap_injective
#print axioms ReflectionCoupledFano.Arithmetic.specialEndpointMap_point

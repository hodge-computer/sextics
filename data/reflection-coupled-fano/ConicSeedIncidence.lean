import Proposal.ConicSeed

noncomputable section

namespace ReflectionCoupledFano

open Polynomial

def modEndpoint : Fin 6 → SeedField := ![1, 0, 5, 0, 3, -4]

def modCoefficients : Index → SeedField := fun i =>
  ![![0, -3], ![1, 0], ![0, 4], ![0, 0], ![-3, 2], ![4, -2]] i.1 i.2

lemma modCurve_value : valueCurve modEndpoint modCoefficients = seedCurve := by
  funext i
  rw [valueCurve_explicit]
  fin_cases i <;>
    simp [modEndpoint, modCoefficients, seedCurve, Fin.sum_univ_succ,
      Matrix.cons_val, map_ofNat] <;> ring

lemma modEquations_zero (i : Index) :
    MvPolynomial.eval₂Hom (RingHom.id SeedField) modCoefficients
      (equations seedCoupling modEndpoint i) = 0 := by
  rw [equations_eval₂]
  simp only [RingHom.id_apply, modCurve_value, seedCurve_equation, coeff_zero]

lemma modCoefficient_linear_ne_zero : modCoefficients (1, 0) ≠ 0 := by
  simp [modCoefficients]

end ReflectionCoupledFano

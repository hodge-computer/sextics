import Proposal.GenericInvariantPolynomial

/-!
# Weighted evaluation on the original five coordinates

Exact generic declarations extracted from pinned aa6b96f sources.
Original public names and mathematical definitions are retained.
Extraction provenance is recorded in continuation-evidence/foundations.
Prepared with OpenAI ChatGPT assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceDehomogenizedChart
open MvPolynomial CycleQ2GeometricIncidenceProj
variable {S : Type} [CommRing S]

@[simp] theorem weight_castSucc (i : Fin 4) : geometricWeight i.castSucc = 1 := by
  fin_cases i <;> rfl

@[simp] theorem weight_last : geometricWeight (Fin.last 4) = 2 := rfl

theorem weighted_homogeneous_eval_scale {T : Type*} [CommRing T] (f : S →+* T)
    (x : Fin 5 → T) (c : T) (p : MvPolynomial (Fin 5) S) (n : ℕ)
    (hp : p.IsWeightedHomogeneous geometricWeight n) :
    eval₂Hom f (fun j => c ^ geometricWeight j * x j) p = c ^ n * eval₂Hom f x p := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q hp hq ihp ihq => simp only [map_add, ihp, ihq, mul_add]
  | monomial d a hd =>
      have hdegree : (∑ j ∈ d.support, geometricWeight j * d j) = n := by
        simpa [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Nat.mul_comm] using hd
      simp only [eval₂Hom_monomial, Finsupp.prod, mul_pow, ← pow_mul,
        Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegree]
      ring

end CycleQ2IncidenceDehomogenizedChart
end
#print axioms CycleQ2IncidenceDehomogenizedChart.weighted_homogeneous_eval_scale

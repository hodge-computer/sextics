import Proposal.Physical
import Proposal.TargetBasics
import HodgeComputer.Constructions.DoubleOctic.Legal

/-! Identify the six-coordinate calculation with the protected input. -/
noncomputable section
namespace CycleJet
open HodgeSubmission ResidueCalculus DoubleOctic.Legal

abbrev Ambient := FractionRing R

theorem protected_divergence :
    ∃ V : Fin 6 → Ambient, fieldDivergence (dz Ambient) V =
      algebraMap R Ambient A / algebraMap R Ambient F ^ 3 := by
  let ρ := algebraMap R Ambient
  let c (i : Fin 6) := ρ (MvPolynomial.X i)
  have hc (i j : Fin 6) : dz Ambient i (c j) = if j = i then 1 else 0 := by
    simp only [c, ρ, dz_map, MvPolynomial.pderiv_X, Pi.single_apply]
    split <;> simp
  have he : ρ F = equation c := by
    have hhalf : ρ (MvPolynomial.C (1/2 : ℂ)) = 1/2 := by
      have h : (ρ.comp MvPolynomial.C) (1/2 : ℂ) = 1/2 := by rw [map_div₀,map_one,map_ofNat]
      exact h
    rw [F_eq]
    simp only [map_add, map_pow, map_mul, hhalf]
    rfl
  have ha : ρ A = numerator c := by
    rw [A_eq]
    simp only [map_pow,map_mul]
    rfl
  have hf : equation c ≠ 0 :=
    he ▸ (map_ne_zero_iff _ (IsFractionRing.injective R Ambient)).mpr F_prime.ne_zero
  change ∃ V : Fin 6 → Ambient, fieldDivergence (dz Ambient) V = ρ A / ρ F ^ 3
  rw [he,ha]
  exact physical_primitive _ c (mixed Ambient) hc hf

end CycleJet

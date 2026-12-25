import Proposal.PfLocalFamily
import Proposal.PfChartPrimitive

/-!
# The projector on individual monomials

Use the four exchanges with multiplicity, including stabilizers. In
particular the marked monomial in degree eighteen is fixed, so its
coefficient does not change at all.

Prepared with OpenAI Codex assistance.
-/

set_option autoImplicit false

namespace PfaffianCurrent
open MvPolynomial
noncomputable section

namespace Sector

variable {K : Type*} [Field K]

theorem oddPairs_monomial (e : Fin 6 →₀ ℕ) (u : K) :
    oddPairs (monomial e u) = if selected e then monomial e u else 0 := by
  ext a
  rw [coeff_oddPairs]
  by_cases h : e = a
  · subst e
    split <;> rfl
  · split_ifs <;> simp [coeff_monomial, h]

theorem project_monomial (e : Fin 6 →₀ ℕ) (u : K) :
    project (monomial e u) = if selected e then C (4 : K)⁻¹ *
      (monomial e u + monomial (Finsupp.mapDomain perm0 e) u +
        monomial (Finsupp.mapDomain perm1 e) u +
        monomial (Finsupp.mapDomain (perm1 ∘ perm0) e) u) else 0 := by
  rw [project, LinearMap.comp_apply, LinearMap.comp_apply, oddPairs_monomial]
  split
  · have h : (4 : K)⁻¹ = (2 : K)⁻¹ * (2 : K)⁻¹ := by
      rw [show (4 : K) = 2 * 2 by norm_num, mul_inv]
    simp only [average_apply, map_mul, map_add, rename_C, rename_monomial, h,
      Finsupp.mapDomain_comp]
    ring
  · simp

theorem coeff_project_fixed [CharZero K] (p : Poly K) (e : Fin 6 →₀ ℕ) (he : selected e)
    (h0 : Finsupp.mapDomain perm0 e = e) (h1 : Finsupp.mapDomain perm1 e = e) :
    (project p).coeff e = p.coeff e := by
  have h (τ : Equiv.Perm (Fin 6)) (hτ : Finsupp.mapDomain τ e = e) (p : Poly K) :
      (average τ p).coeff e = p.coeff e := by
    have hr := coeff_rename_mapDomain τ τ.injective p e
    rw [hτ] at hr
    rw [average_apply, coeff_C_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hr]
    ring
  rw [project, LinearMap.comp_apply, LinearMap.comp_apply, h _ h1, h _ h0,
    coeff_oddPairs, ite_eq_left he]

end Sector

namespace Separation.Presentation

theorem mark_grade : Finsupp.weight Sector.weight mark = Sector.grade 18 1 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp only [mark, Finsupp.equivFunOnFinite_symm_apply_apply]
  decide

theorem mark_perm0 : Finsupp.mapDomain Sector.perm0 mark = mark := by
  ext i
  rw [Finsupp.mapDomain_equiv_apply]
  simp only [mark, Finsupp.equivFunOnFinite_symm_apply_apply]
  revert i
  decide

theorem mark_perm1 : Finsupp.mapDomain Sector.perm1 mark = mark := by
  ext i
  rw [Finsupp.mapDomain_equiv_apply]
  simp only [mark, Finsupp.equivFunOnFinite_symm_apply_apply]
  revert i
  decide

theorem coeff_project_mark {K : Type*} [Field K] [CharZero K] (p : Poly K) :
    (Sector.project p).coeff mark = p.coeff mark := by
  apply Sector.coeff_project_fixed _ _ _ mark_perm0 mark_perm1
  rw [Sector.selected, mark_grade]
  rfl

end Separation.Presentation
end
end PfaffianCurrent

/-!
## Detected relation on the forty-parameter family

The coefficient row is applied only after the paired-exchange projector.
-/

namespace PfaffianCurrent.Separation.Presentation

open Power.Place DoubleOctic.Differential MvPolynomial
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
noncomputable section

variable (L : Type) [Field L] [CharZero L] [Algebra (MvPolynomial Parameters ℚ) L]
  [IsFractionRing (MvPolynomial Parameters ℚ) L]

variable (K : Type) [Field K] [Algebra (MvPolynomial (Fin 40) ℚ) K]
  [IsFractionRing (MvPolynomial (Fin 40) ℚ) K] [Algebra K L]

variable (he : ∀ p, algebraMap K L (algebraMap (MvPolynomial (Fin 40) ℚ) K p) =
  MvPolynomial.aeval (ground (coord L)) p)

attribute [local instance 2000] Ring.toIntAlgebra

theorem signal_degree : (signal L).IsHomogeneous 18 :=
  degree_theta _ _ (degree_Y _ _) (degree_q _) (degree_Q _)

include he in
theorem detected_projected [CharZero K]
    (ρ : Poly K →ₗ[K] K) (hρ : ∀ p ∈ gradient (generic K), ρ p = 0)
    (β : localAt Parameters L)
    (hβ : liftRow (ρ.comp Sector.project) (signal L) = β.val)
    (hrec : Recurs (expansion (chart L) β)) (h0 : π Parameters L β ≠ 0) :
    ∃ g : Poly K, ρ g = 1 ∧ Relation (generic K) g := by
  have hf := family_grade ((variableAt K : Fin 40 → K))
  have hs := family_perm0 ((variableAt K : Fin 40 → K))
  have ht := family_perm1 ((variableAt K : Fin 40 → K))
  have hrow : ∀ p ∈ gradient (generic K), (ρ.comp Sector.project) p = 0 :=
    fun _ hp => hρ _ (Sector.project_jacobian hp hf hs ht)
  obtain ⟨g, hg, _, hg', hw⟩ := detected L K he (ρ.comp Sector.project) hrow β hβ hrec h0
  refine ⟨Sector.project g, hg, ?_, Sector.project_grade (degree_of_support (signal_degree L) hg'),
    Sector.project_perm0 g, Sector.project_perm1 g, Sector.project_exact hw hf hs ht⟩
  exact fun hp => one_ne_zero (hg.symm.trans (hρ _ hp))

end
end PfaffianCurrent.Separation.Presentation

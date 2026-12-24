import Proposal.PfCartSchur
import Proposal.PfLocalFamily

/-!
# Degree of the polynomial Schur determinant

The eight rows have total degree eighty before differentiation. Only
the six spatial derivatives lower degree. Dividing by the prescribed
monomial of degree forty-eight therefore leaves degree twenty-six.

Prepared with OpenAI Codex assistance.
-/

set_option autoImplicit false

namespace PfaffianCurrent.Pivot
open MvPolynomial DoubleOctic.Homotopy PfaffianCurrent.Separation.Presentation
noncomputable section

variable {K : Type*} [CommRing K]

def rowDegree : Fin 8 → ℕ := ![4,16,4,16,4,16,2,18]

theorem entries_degree (w : Input K) (t : K) (i : Fin 8) :
    (entries w t i).IsHomogeneous (rowDegree i) := by
  have h := degree_Y w t
  have hm (a b : Fin 6) : (minor (Y w t) a b).IsHomogeneous 4 :=
    (((h 0 2).mul (h a b)).sub ((h 0 a).mul (h 2 b))).add ((h 0 b).mul (h 2 a))
  have hp : (pivot K).IsHomogeneous 2 :=
    (isHomogeneous_X _ (1 : Fin 6)).mul (isHomogeneous_X _ 4)
  have hs := (hp.pow 6).C_mul t
  fin_cases i
  · exact hm 1 3
  · exact hs.mul (hm 4 5)
  · exact hm 1 4
  · exact (hs.mul (hm 3 5)).neg
  · exact hm 1 5
  · exact hs.mul (hm 3 4)
  · exact degree_q w
  · exact (hp.pow 7).mul (degree_Q w)

private def dropDegree (i : Fin 8) : ℕ := if i.val < 6 then 1 else 0

theorem schur_degree (w : Input K) (t : K) (d e : Diff K) :
    (jac (eight d e) (entries w t)).det.IsHomogeneous 74 := by
  rw [Matrix.det_apply']
  apply IsHomogeneous.sum
  intro σ _
  have h (i : Fin 8) (_ : i ∈ Finset.univ) :
      (jac (eight d e) (entries w t) (σ i) i).IsHomogeneous (rowDegree (σ i) - dropDegree i) :=
    degree_eight d e (entries_degree w t (σ i)) i
  have hprod := IsHomogeneous.prod _ _ _ h
  have hle (i : Fin 8) (_ : i ∈ Finset.univ) : dropDegree i ≤ rowDegree (σ i) :=
    (show ∀ j k, dropDegree j ≤ rowDegree k by decide) i (σ i)
  rw [Finset.sum_tsub_distrib _ hle, Equiv.sum_comp σ rowDegree,
    show (∑ i, rowDegree i) = 80 by decide, show (∑ i, dropDegree i) = 6 by decide] at hprod
  simpa only [map_intCast] using (hprod.C_mul (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : K))

theorem quotient_degree (w : Input K) (t : K) (d e : Diff K) (H : Poly K)
    (h : (jac (eight d e) (entries w t)).det = pivot K ^ 24 * H) :
    H.IsHomogeneous 26 := by
  have hd := schur_degree w t d e
  rw [h, pivot_power] at hd
  intro a ha
  have he : Finsupp.weight (1 : Fin 6 → ℕ) ((24 : ℕ) • extra + a) = 74 :=
    hd (by rw [coeff_monomial_mul, one_mul]; exact ha)
  have hw : Finsupp.weight (1 : Fin 6 → ℕ) extra = 2 := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp only [extra, Finsupp.equivFunOnFinite_symm_apply_apply]
    decide
  rw [map_add, map_nsmul, hw, smul_eq_mul] at he
  omega

end
end PfaffianCurrent.Pivot

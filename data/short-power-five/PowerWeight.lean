import Proposal.PowerPresentation
import HodgeComputer.Constructions.ResidueCalculus.HomogeneousField

/-!
# The degree of the Jacobian numerator

The four complementary pairs have total degree twenty-four. In every
term of the determinant six derivatives act on the spatial variables
and two act on the coefficients. The resulting degree is eighteen.
-/

namespace Power.Contact

open MvPolynomial Power.Eight DoubleOctic.Directions DoubleOctic.Homotopy ResidueCalculus
noncomputable section

private def entryDegree : Fin 8 → ℕ := ![1, 5, 2, 4, 3, 3, 1, 5]
private def dropDegree : Fin 8 → ℕ := Fin.lastCases 0 (Fin.lastCases 0 (fun _ ↦ 1))

variable {L : Type*} [CommRing L] {p q : Ambient L} {m n k : ℕ}

private theorem mul_degree (hp : p.IsHomogeneous m) (hq : q.IsHomogeneous n)
    (h : m+n = k) : (p*q).IsHomogeneous k := h ▸ hp.mul hq

private theorem pow_degree (hp : p.IsHomogeneous m) (h : m*n = k) :
    (p^n).IsHomogeneous k := h ▸ hp.pow n

private theorem thirty : (30 : Ambient L).IsHomogeneous 0 := by
  simpa only [map_ofNat] using isHomogeneous_C (Fin 6) (30 : L)

private theorem entries_weight (v : Params L) (i : Fin 8) :
    (presentation v i).IsHomogeneous (entryDegree i) := by
  fin_cases i <;> simp [entryDegree, presentation, entries, lastEntry, fifth, ell,
    line, psi, quad, evenPart, low, mid, cubic, other]
  all_goals
    with_reducible
      repeat' first
        | apply IsHomogeneous.add
        | apply IsHomogeneous.sub
        | apply mul_degree
        | apply pow_degree
        | exact isHomogeneous_C _ _
        | exact isHomogeneous_X _ _
        | exact thirty
        | rfl

private theorem vertical_weight (d : Derivation ℤ L L) (hp : p.IsHomogeneous n) :
    (vertical d p).IsHomogeneous n := by
  intro m hm
  apply hp
  intro hz
  exact hm (by rw [← vertical_coeff, hz, map_zero])

private theorem deriv_weight (d e : Derivation ℤ L L) (j : Fin 8) (hn : 0 < n)
    (hp : p.IsHomogeneous n) : (eight d e j p).IsHomogeneous (n - dropDegree j) := by
  cases j using Fin.lastCases
  · rw [eight_second, dropDegree, Fin.lastCases_last, Nat.sub_zero]
    exact vertical_weight _ hp
  rename_i j
  cases j using Fin.lastCases
  · rw [eight_first, dropDegree, Fin.lastCases_castSucc, Fin.lastCases_last, Nat.sub_zero]
    exact vertical_weight _ hp
  rename_i i
  rw [eight_spatial, dropDegree, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
  exact pderiv_isHomogeneous (n := n - 1) (by rwa [Nat.sub_add_cancel hn]) i

private theorem sign_weight (c : ℤˣ) (hp : p.IsHomogeneous n) :
    (c • p).IsHomogeneous n := by
  intro m hm
  apply hp
  intro hz
  exact hm (by rw [coeff_smul, hz, smul_zero])

private theorem total_weight (σ : Equiv.Perm (Fin 8)) :
    ∑ i, (entryDegree (σ i) - dropDegree i) = 18 := by
  have h : ∀ i j, dropDegree j ≤ entryDegree i := by decide +kernel
  rw [Finset.sum_tsub_distrib _ (fun i _ ↦ h (σ i) i), Equiv.sum_comp σ entryDegree]
  simp only [Fin.sum_univ_succ, Fintype.sum_empty]
  decide

private theorem jac_weight (d e : Derivation ℤ L L) (Y : Fin 8 → Ambient L)
    (hy : ∀ i, (Y i).IsHomogeneous (entryDegree i)) :
    (jac (eight d e) Y).det.IsHomogeneous 18 := by
  rw [Matrix.det_apply]
  apply IsHomogeneous.sum
  intro σ _
  apply sign_weight
  rw [← total_weight σ]
  have h : ∀ i, 0 < entryDegree i := by decide
  apply IsHomogeneous.prod
  intro i _
  exact deriv_weight d e i (h _) (hy (σ i))

/-- Six spatial derivatives and two coefficient derivatives of the four pairs. -/
theorem weight (v : Params L) (d e : Derivation ℤ L L) :
    (jac (eight d e) (presentation v)).det.IsHomogeneous 18 :=
  jac_weight d e _ (entries_weight v)

end
end Power.Contact

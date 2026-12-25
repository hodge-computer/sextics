import Proposal.PfLocalPrimitive
import Proposal.PfChartBlock

/-!
# Degrees and exchanges in the explicit parameterization

The four square coordinates are even, and each pair product is odd
in the last three coordinates. Both kinds of quadratic coordinate are
fixed by each of the two exchanges. The input matrix needs ordinary
homogeneity only.

Prepared with OpenAI Codex assistance.
-/

set_option autoImplicit false

namespace PfaffianCurrent.Separation.Presentation
open MvPolynomial Sector
noncomputable section

variable {K : Type*} [CommRing K]

private theorem sq_grade (i : Fin 6) :
    ((X i : Poly K) ^ 2).IsWeightedHomogeneous weight (grade 2 0) := by
  rw [show grade 2 0 = 2 • weight i by revert i; decide]
  exact (isWeightedHomogeneous_X K weight i).pow 2

private theorem z_grade (i : Fin 4) :
    (z i : Poly K).IsWeightedHomogeneous weight (grade 2 0) := by
  fin_cases i
  · exact (sq_grade 0).add (sq_grade 3)
  · exact (sq_grade 1).add (sq_grade 4)
  · exact sq_grade 2
  · exact sq_grade 5

private theorem pair_grade (i : Fin 3) :
    (pairs i : Poly K).IsWeightedHomogeneous weight (grade 2 1) := by
  rw [show grade 2 1 = weight (i.castAdd 3) + weight (i.natAdd 3) by revert i; decide]
  exact (isWeightedHomogeneous_X K weight _).mul (isWeightedHomogeneous_X K weight _)

private theorem form_grade (v : Form K) :
    (atForm z (C ∘ v)).IsWeightedHomogeneous weight (grade 2 0) :=
  ((((z_grade 0).C_mul (v 0)).add ((z_grade 1).C_mul (v 1))).add
    ((z_grade 2).C_mul (v 2))).add ((z_grade 3).C_mul (v 3))

theorem family_grade (s : Fin 40 → K) :
    (family s).IsWeightedHomogeneous weight (grade 6 0) := by
  unfold family atForty
  apply IsWeightedHomogeneous.add
  · apply IsWeightedHomogeneous.sum
    intro i _
    let v := triples i
    have h := (((z_grade (K := K) v.1).mul (z_grade v.2.1)).mul
      (z_grade v.2.2)).C_mul (s (i.castAdd 20))
    rw [show grade 2 0 + grade 2 0 + grade 2 0 = grade 6 0 by decide] at h
    exact h
  · let m (i : Fin 5) (j : Fin 4) := s ((⟨4*i.val + j.val, by omega⟩ : Fin 20).natAdd 20)
    have h (i j k) := ((form_grade (m i)).mul (pair_grade j)).mul (pair_grade k)
    simp only [show grade 2 0 + grade 2 1 + grade 2 1 = grade 6 0 by decide] at h
    simp only [atMixed, sq, ← mul_assoc]
    exact ((((h 0 0 0).add (h 1 0 1)).add (h 2 0 2)).add (h 3 1 1)).add (h 4 1 2)

private theorem family_fixed (τ : Equiv.Perm (Fin 6)) (s : Fin 40 → K)
    (hz : ∀ i, rename τ (z i : Poly K) = z i)
    (hp : ∀ i, rename τ (pairs i : Poly K) = pairs i) :
    rename τ (family s) = family s := by
  simp only [family, atForty, atCubic, atMixed, atForm, map_add, map_sum, map_mul,
    map_pow, hz, hp, Function.comp_apply, rename_C]

theorem family_perm0 (s : Fin 40 → K) : rename perm0 (family s) = family s := by
  apply family_fixed
  · intro i
    fin_cases i <;> simp [perm0, z, Equiv.swap_apply_def, add_comm]
  · intro i
    fin_cases i <;> simp [perm0, pairs, Equiv.swap_apply_def, mul_comm]

theorem family_perm1 (s : Fin 40 → K) : rename perm1 (family s) = family s := by
  apply family_fixed
  · intro i
    fin_cases i <;> simp [perm1, z, Equiv.swap_apply_def, add_comm]
  · intro i
    fin_cases i <;> simp [perm1, pairs, Equiv.swap_apply_def, mul_comm]

theorem degree_q (w : Input K) : (q w).IsHomogeneous 2 :=
  degree_of_grade (((sq_grade 0).sub (sq_grade 3)).add
    (((sq_grade 1).sub (sq_grade 4)).C_mul (w 41)))

theorem degree_Q (w : Input K) : (Q w).IsHomogeneous 4 :=
  (degree_of_grade (n := 2) (((sq_grade 0).sub (sq_grade 3)).sub
    (((sq_grade 1).sub (sq_grade 4)).C_mul (w 41)))).mul
      (degree_of_grade (n := 2) (form_grade (r w)))

theorem degree_Y (w : Input K) (t : K) (i j : Fin 6) : (Y w t i j).IsHomogeneous 2 := by
  let M := atN z (C ∘ w)
  let U := last (C t) pairs M
  have hM (i j) : (M i j).IsHomogeneous 2 := degree_of_grade (form_grade (n w i j))
  have hU (k) : (U k).IsHomogeneous 2 := by
    have hp (l : Fin 3) : (pairs l : Poly K).IsHomogeneous 2 := degree_of_grade (pair_grade l)
    fin_cases k
    · exact ((isHomogeneous_C _ t).neg.mul (hM 0 2))
    · exact ((isHomogeneous_C _ t).neg.mul (hM 1 2))
    · exact ((isHomogeneous_C _ t).neg.mul (hM 2 2))
    · exact (((isHomogeneous_C _ t).pow 2).neg.mul (hp 1))
    · exact (((isHomogeneous_C _ t).pow 2).mul (hp 0))
  have hp (l : Fin 3) : (pairs l : Poly K).IsHomogeneous 2 := degree_of_grade (pair_grade l)
  have zero := isHomogeneous_zero (Fin 6) K 2
  apply degree_skew
  intro k l
  fin_cases k <;> fin_cases l
  · exact zero
  · exact (hp 2).C_mul (w 0)
  · exact ((hp 1).C_mul (w 0)).neg
  · exact (hM 0 0).C_mul (w 0)
  · exact (hM 0 1).C_mul (w 0)
  · exact hU 0
  · exact zero
  · exact zero
  · exact (hp 0).C_mul (w 0)
  · exact (hM 1 0).C_mul (w 0)
  · exact (hM 1 1).C_mul (w 0)
  · exact hU 1
  · exact zero
  · exact zero
  · exact zero
  · exact (hM 2 0).C_mul (w 0)
  · exact (hM 2 1).C_mul (w 0)
  · exact hU 2
  · exact zero
  · exact zero
  · exact zero
  · exact zero
  · exact (hp 2).neg
  · exact hU 3
  · exact zero
  · exact zero
  · exact zero
  · exact zero
  · exact zero
  · exact hU 4
  all_goals exact zero

end
end PfaffianCurrent.Separation.Presentation

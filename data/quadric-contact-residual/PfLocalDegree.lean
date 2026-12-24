import Proposal.ChartPrimitive
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# The degree of the Pfaffian numerator

Six spatial letters lower total degree by one each. Two coefficient
letters preserve total degree. The two trace words have the same
degree, independently of the ordering of the eight letters.

Prepared with OpenAI Codex assistance.
-/

set_option autoImplicit false

namespace PfaffianCurrent
open MvPolynomial DoubleOctic.Directions DoubleOctic.Projection
noncomputable section

universe u

section
variable {L : Type u} [CommRing L] {m n : ℕ}

/-- The dummy letter and the final two coefficient letters have weight zero. -/
private def loss (i : I) : ℕ := if i.val ∈ Set.Icc 1 6 then 1 else 0

private theorem loss_le (i : I) : loss i ≤ 1 := by unfold loss; split <;> decide

private theorem loss_sum (σ : Perm9) (hσ : σ 0 = 0) :
    loss (σ 1) + loss (σ 2) + loss (σ 3) + loss (σ 4) +
    loss (σ 5) + loss (σ 6) + loss (σ 7) + loss (σ 8) = 6 := by
  have h : ∑ i, loss (σ i) = 6 := (Equiv.sum_comp σ loss).trans (by decide)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← add_assoc] at h
  change loss (σ 0) + loss (σ 1) + loss (σ 2) + loss (σ 3) + loss (σ 4) +
    loss (σ 5) + loss (σ 6) + loss (σ 7) + loss (σ 8) = 6 at h
  rw [hσ, show loss 0 = 0 by decide, zero_add] at h
  exact h

private theorem degree_vertical (d : Diff L) {p : Poly L} (hp : p.IsHomogeneous n) :
    (vertical d p).IsHomogeneous n := by
  rw [p.as_sum, map_sum]
  apply IsHomogeneous.sum
  intro a ha
  -- The coefficient formula of DoubleOctic.Projection also works over a ring.
  have h : vertical d (monomial a (1 : L)) = 0 := by
    have hm := vertical_map_zero (K := ℤ) d (fun n => d.map_algebraMap n) (monomial a 1)
    rwa [map_monomial, map_one] at hm
  rw [show monomial a (p.coeff a) = C (p.coeff a) * monomial a 1 by
      rw [C_mul_monomial, mul_one], Derivation.leibniz, vertical_C, h, smul_zero, zero_add,
      smul_eq_mul, mul_comm, C_mul_monomial, mul_one]
  apply isHomogeneous_monomial
  rw [Finsupp.degree_eq_weight_one]
  exact hp (mem_support_iff.mp ha)

private theorem degree_letter (d e : Diff L) {p : Poly L} (hp : p.IsHomogeneous n) (i : I) :
    (((Fin.cons 0 (eight d e) : I → Diff (Poly L)) i) p).IsHomogeneous (n - loss i) := by
  cases i using Fin.cases with
  | zero => exact isHomogeneous_zero _ _ _
  | succ i =>
    change (eight d e i p).IsHomogeneous (n - loss i.succ)
    cases i using Fin.lastCases with
    | last => rw [eight_second]; exact degree_vertical e hp
    | cast i =>
      cases i using Fin.lastCases with
      | last => rw [eight_first]; exact degree_vertical d hp
      | cast i =>
        have h : loss i.castSucc.castSucc.succ = 1 := by
          simp [loss, Set.mem_Icc, i.isLt]
        rw [eight_spatial, h]
        exact hp.pderiv

theorem degree_eight (d e : Diff L) {p : Poly L} (hp : p.IsHomogeneous n) (i : Fin 8) :
    (eight d e i p).IsHomogeneous (n - if i.val < 6 then 1 else 0) := by
  have h : loss i.succ = if i.val < 6 then 1 else 0 := by
    simp [loss, Set.mem_Icc]
  rw [← h]
  exact degree_letter d e hp i.succ

private def MatrixDegree (M : Six (Poly L)) (n : ℕ) : Prop :=
  ∀ i j, (M i j).IsHomogeneous n

private theorem MatrixDegree.mul {M P : Six (Poly L)}
    (hM : MatrixDegree M m) (hP : MatrixDegree P n) : MatrixDegree (M * P) (m + n) := by
  intro i j
  rw [Matrix.mul_apply]
  exact IsHomogeneous.sum _ _ _ (fun k _ => (hM i k).mul (hP k j))

private theorem MatrixDegree.trace {M : Six (Poly L)} (hM : MatrixDegree M m) :
    M.trace.IsHomogeneous m :=
  IsHomogeneous.sum _ _ _ (fun i _ => hM i i)

private theorem MatrixDegree.letter {M : Six (Poly L)} (hM : MatrixDegree M m)
    (d e : Diff L) (i : I) :
    MatrixDegree (dm ((Fin.cons 0 (eight d e) : I → Diff (Poly L)) i) M) (m - loss i) :=
  fun j k => degree_letter d e (hM j k) i

private theorem degree_word (d e : Diff L) {M P : Six (Poly L)} {q r : Poly L}
    (hM : MatrixDegree M m) (hP : MatrixDegree P n) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmn : m + n = 6) (hq : q.IsHomogeneous 2) (hr : r.IsHomogeneous 4)
    (σ : Perm9) (hσ : σ 0 = 0) :
    (word (Fin.cons 0 (eight d e)) M P q r σ).IsHomogeneous 18 := by
  have U := hM.letter d e
  have V := hP.letter d e
  have T := (((((U (σ 1)).mul (V (σ 2))).mul (U (σ 3))).mul
    (V (σ 4))).mul (U (σ 5))).mul (V (σ 6))
  have ht := (T.trace.mul (degree_letter d e hq (σ 7))).mul (degree_letter d e hr (σ 8))
  convert ht using 1
  · rfl
  have := loss_sum σ hσ
  have h1 := Nat.sub_add_cancel ((loss_le (σ 1)).trans hm)
  have h2 := Nat.sub_add_cancel ((loss_le (σ 2)).trans hn)
  have h3 := Nat.sub_add_cancel ((loss_le (σ 3)).trans hm)
  have h4 := Nat.sub_add_cancel ((loss_le (σ 4)).trans hn)
  have h5 := Nat.sub_add_cancel ((loss_le (σ 5)).trans hm)
  have h6 := Nat.sub_add_cancel ((loss_le (σ 6)).trans hn)
  have h7 := Nat.sub_add_cancel ((loss_le (σ 7)).trans (by decide : 1 ≤ 2))
  have h8 := Nat.sub_add_cancel ((loss_le (σ 8)).trans (by decide : 1 ≤ 4))
  omega

private theorem MatrixDegree.skew {M : Six (Poly L)} (hM : MatrixDegree M m) :
    MatrixDegree (skew M) m := by
  intro i j
  simp only [PfaffianCurrent.skew, Matrix.of_apply]
  split_ifs
  · exact hM _ _
  · exact (hM _ _).neg
  · exact isHomogeneous_zero _ _ _

private theorem MatrixDegree.padj {M : Six (Poly L)} (hM : MatrixDegree M 2) :
    MatrixDegree (padj M) 4 := by
  have h (i j k l) : (pf4 M i j k l).IsHomogeneous 4 :=
    (((hM i j).mul (hM k l)).sub ((hM i k).mul (hM j l))).add ((hM i l).mul (hM j k))
  apply MatrixDegree.skew
  intro i j
  fin_cases i <;> fin_cases j <;> simp [cof] <;>
    first | exact isHomogeneous_zero _ _ _ | exact h _ _ _ _ | exact (h _ _ _ _).neg

/-- The numerator at pole four has the correct degree for the sextic residue. -/
theorem degree_theta (d e : Diff L) {M : Six (Poly L)} {q r : Poly L}
    (hM : ∀ i j, (M i j).IsHomogeneous 2) (hq : q.IsHomogeneous 2) (hr : r.IsHomogeneous 4) :
    (theta (eight d e) M (padj M) q r).IsHomogeneous 18 := by
  unfold theta flux
  apply IsHomogeneous.sum
  intro σ _
  split
  · rename_i hσ
    have hP := MatrixDegree.padj hM
    have hu := degree_word d e hM hP (by decide) (by decide) rfl hq hr σ hσ
    have hv := degree_word d e hP hM (by decide) (by decide) rfl hq hr σ hσ
    simpa only [map_intCast, sgn] using
      (hu.sub hv).C_mul ((Equiv.Perm.sign σ : ℤˣ) : ℤ)
  · exact isHomogeneous_zero _ _ _

theorem degree_skew {M : Six (Poly L)} (hM : ∀ i j, (M i j).IsHomogeneous n)
    (i j : Fin 6) : (skew M i j).IsHomogeneous n :=
  MatrixDegree.skew hM i j

end

variable {L : Type u} [Field L] {n : ℕ}

set_option maxHeartbeats 550000 in
theorem degree_block {B : Type u} [Field B] [Algebra B L]
    (c a b : L) {N : Fin 3 → Fin 2 → Poly B} {u : Fin 5 → Poly L}
    (hN : ∀ i j, (N i j).IsHomogeneous 2) (hu : ∀ i, (u i).IsHomogeneous 2)
    (i j : Fin 6) : (block c a b N u i j).IsHomogeneous 2 := by
  suffices h : MatrixDegree (block c a b N u) 2 from h i j
  apply MatrixDegree.skew
  intro k l
  have hp (x y : Fin 6) : ((X x : Poly L) * X y).IsHomogeneous 2 :=
    (isHomogeneous_X _ _).mul (isHomogeneous_X _ _)
  have hv (x y) := (hN x y).map (algebraMap B L)
  have hz (t : L) : ((C t : Poly L) * X 2 ^ 2).IsHomogeneous 2 :=
    ((isHomogeneous_X L (2 : Fin 6)).pow 2).C_mul _
  have zero := isHomogeneous_zero (Fin 6) L 2
  have pair (x : Fin 3) := hp (x.castAdd 3) (x.natAdd 3)
  fin_cases k <;> fin_cases l
  · exact zero
  · exact (pair 2).C_mul c
  · exact ((pair 1).C_mul c).neg
  · exact (hv 0 0).C_mul c
  · exact (hv 0 1).C_mul c
  · exact hu 0
  · exact zero
  · exact zero
  · exact (pair 0).C_mul c
  · exact (hv 1 0).C_mul c
  · exact (hv 1 1).C_mul c
  · exact hu 1
  · exact zero
  · exact zero
  · exact zero
  · exact ((hv 2 0).add (hz a)).C_mul c
  · exact ((hv 2 1).add (hz b)).C_mul c
  · exact hu 2
  · exact zero
  · exact zero
  · exact zero
  · exact zero
  · exact (pair 2).neg
  · exact hu 3
  · exact zero
  · exact zero
  · exact zero
  · exact zero
  · exact zero
  · exact hu 4
  all_goals exact zero

theorem degree_of_support {K : Type*} [Field K] {p : Poly L} {g : Poly K}
    (hp : p.IsHomogeneous n) (hg : g.support ⊆ p.support) : g.IsHomogeneous n :=
  fun _ ha => hp (mem_support_iff.mp (hg (mem_support_iff.mpr ha)))

end
end PfaffianCurrent

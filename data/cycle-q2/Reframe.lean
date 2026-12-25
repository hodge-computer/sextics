import Proposal.Pullback

/-! Coordinate derivations in an existing differential field. -/
noncomputable section
namespace CycleJet
open ResidueCalculus
variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem comm_formula (D E : ι → Derivation ℤ K K) (N : Matrix ι ι K)
    (hD : ∀ i j, Function.Commute (D i) (D j))
    (hE : ∀ i x, E i x = ∑ j, N j i * D j x)
    (i j : ι) (x : K) :
    E i (E j x) - E j (E i x) =
      ∑ a, (E i (N a j) - E j (N a i)) * D a x := by
  have pair (u v : ι) : E u (E v x) =
      (∑ a, E u (N a v)*D a x) + ∑ a, ∑ b, N a v*(N b u*D b (D a x)) := by
    rw [hE v x, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hE u (D a x), Finset.mul_sum,
      add_comm, mul_comm (D a x)]
  have hs : (∑ a, ∑ b, N a j*(N b i*D b (D a x))) =
      ∑ a, ∑ b, N a i*(N b j*D b (D a x)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    rw [hD b a x, mul_left_comm]
  rw [pair i j, pair j i, hs, add_sub_add_right_eq_sub]
  simp only [sub_mul, Finset.sum_sub_distrib]

theorem reframe (D : ι → Derivation ℤ K K) (y : ι → K)
    (hD : ∀ i j, Function.Commute (D i) (D j))
    (J : Matrix ι ι K) (hj : ∀ i j, J i j = D j (y i)) (hn : J.det ≠ 0)
    (a : K)
    (solve : ∀ E : ι → Derivation ℤ K K,
      (∀ i j, Function.Commute (E i) (E j)) →
      (∀ i j, E i (y j) = if j = i then 1 else 0) →
      ∃ V : ι → K, fieldDivergence E V = a) :
    ∃ V : ι → K, fieldDivergence D V = J.det * a := by
  let E (i : ι) := derivationLinearCombination D (fun j => J⁻¹ j i)
  have hM := Matrix.mul_nonsing_inv J (isUnit_iff_ne_zero.mpr hn)
  have hN := Matrix.nonsing_inv_mul J (isUnit_iff_ne_zero.mpr hn)
  have hE (i : ι) (t : K) : E i t = ∑ j, J⁻¹ j i * D j t :=
    derivationLinearCombination_apply _ _ _
  have hX (i j : ι) : E i (y j) = if j = i then 1 else 0 := by
    have h := congrArg (fun U : Matrix ι ι K => U j i) hM
    simp only [Matrix.mul_apply, Matrix.one_apply] at h
    rw [hE, ← h]
    exact Finset.sum_congr rfl fun l _ => by rw [hj, mul_comm]
  have hm (i j : ι) : Function.Commute (E i) (E j) := by
    intro x
    let c := fun a => E i (J⁻¹ a j) - E j (J⁻¹ a i)
    have hz (b : ι) : ∑ a, c a * J b a = 0 := by
      simp only [c, hj, ← comm_formula D E J⁻¹ hD hE, hX]
      split <;> split <;> simp
    apply sub_eq_zero.mp
    rw [comm_formula D E J⁻¹ hD hE]
    change ∑ a, c a * D a x = 0
    calc
      _ = ∑ a, c a * ∑ b, J b a * E b x := by
        exact Finset.sum_congr rfl fun a _ =>
          congrArg (c a * ·) (column_directional D E J J⁻¹ hN hE a x).symm
      _ = 0 := by
        simp_rw [Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul, hz, zero_mul, Finset.sum_const_zero]
  obtain ⟨v,hv⟩ := solve E hm hX
  let w := fun l => J.det * ∑ r, J⁻¹ l r * v r
  have hw : (fun j => ∑ l, w l / J.det * J j l) = v := by
    funext j
    simp only [w, mul_div_cancel_left₀ _ hn, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      _ = ∑ r, (J*J⁻¹) j r * v r := by
        simp only [Matrix.mul_apply, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro r _
        exact Finset.sum_congr rfl fun l _ => by ring
      _ = _ := by simp [hM, Matrix.one_apply]
  have mix (i j l) : D l (J j i) = D i (J j l) := by rw [hj, hj, hD l i _]
  have hp := piola_divergence D E J J⁻¹ hM hN hn hE mix w
  rw [hw,hv] at hp
  exact ⟨w, (div_eq_iff hn).mp hp.symm |>.trans (mul_comm _ _)⟩

end CycleJet

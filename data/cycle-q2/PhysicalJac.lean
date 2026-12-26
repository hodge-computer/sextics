import HodgeComputer.Constructions.ResidueCalculus.Piola

/-! Jacobian for the six physical coordinates. The only contributing
permutation exchanges columns zero and three. Prepared with OpenAI Codex. -/

noncomputable section
namespace CycleJet

variable {K : Type} [Field K]

def coords (c : Fin 6 → K) : Fin 6 → K :=
  ![c 2 * c 3 / c 0, c 2 * c 1 / c 4, (c 2)^3,
    (c 0)^2 / (c 2)^4, (c 4)^2 / (c 2)^4, c 5 / c 2]

private theorem expand_column {n : ℕ} (J : Matrix (Fin (n+1)) (Fin (n+1)) K)
    (i j : Fin (n+1)) (h : ∀ k, k ≠ i → J k j = 0) :
    J.det = (-1) ^ ((i : ℕ) + (j : ℕ)) * J i j * (J.submatrix i.succAbove j.succAbove).det := by
  rw [Matrix.det_succ_column J j, Finset.sum_eq_single_of_mem i (Finset.mem_univ _) ?_]
  intro k _ hk
  rw [h k hk, mul_zero, zero_mul]

private theorem sparse_jac (J : Matrix (Fin 6) (Fin 6) K)
    (h3 : ∀ i, i ≠ 0 → J i 3 = 0)
    (h0 : ∀ i, i ≠ 0 → i ≠ 3 → J i 0 = 0)
    (h1 : ∀ i, i ≠ 1 → J i 1 = 0)
    (h2 : ∀ j, j ≠ 2 → J 2 j = 0)
    (h4 : J 4 5 = 0) :
    J.det = -(J 0 3 * J 3 0 * J 1 1 * J 2 2 * J 4 4 * J 5 5) := by
  rw [expand_column J 0 3 h3, expand_column _ 2 0 ?_, expand_column _ 0 0 ?_,
    Matrix.det_fin_three]
  · change (-1 : K) ^ 3 * J 0 3 * ((-1) ^ 2 * J 3 0 * ((-1) ^ 0 * J 1 1 *
      (J 2 2 * J 4 4 * J 5 5 - J 2 2 * J 4 5 * J 5 4 -
       J 2 4 * J 4 2 * J 5 5 + J 2 4 * J 4 5 * J 5 2 +
       J 2 5 * J 4 2 * J 5 4 - J 2 5 * J 4 4 * J 5 2))) = _
    rw [h2 4 (by decide), h2 5 (by decide), h4]
    ring
  · intro k hk
    fin_cases k <;> first | exact (hk rfl).elim | exact h1 _ (by decide)
  · intro k hk
    fin_cases k <;> first | exact (hk rfl).elim | exact h0 _ (by decide) (by decide)

theorem physical_jac [CharZero K] (D : Fin 6 → Derivation ℤ K K) (c : Fin 6 → K)
    (hc : ∀ i j, D i (c j) = if j = i then 1 else 0) (hn : ∀ j, c j ≠ 0) :
    (Matrix.of (fun (i j : Fin 6) => D j (coords c i))).det = -12 / (c 2)^5 := by
  rw [sparse_jac _ ?_ ?_ ?_ ?_ ?_]
  · simp [coords, Derivation.leibniz_div, Derivation.leibniz, Derivation.leibniz_pow,
      smul_eq_mul, nsmul_eq_mul, hc]
    field_simp [hn]
    ring
  · intro i hi
    fin_cases i <;> simp_all [coords, Derivation.leibniz_div, Derivation.leibniz,
      Derivation.leibniz_pow, smul_eq_mul]
  · intro i hi hj
    fin_cases i <;> simp_all [coords, Derivation.leibniz_div, Derivation.leibniz,
      Derivation.leibniz_pow, smul_eq_mul]
  · intro i hi
    fin_cases i <;> simp_all [coords, Derivation.leibniz_div, Derivation.leibniz,
      Derivation.leibniz_pow, smul_eq_mul]
  · intro j hj
    simp [coords, Derivation.leibniz_pow, hc, Ne.symm hj]
  · simp [coords, Derivation.leibniz_div, Derivation.leibniz_pow, hc]

end CycleJet
end

import HodgeComputer.Constructions.DoubleOctic.Lift

/-!
# Denominators along the prime sextic

In the subalgebra of fractions regular at (F), a function vanishes
when it is F times a regular fraction. Every regular fraction outside
this ideal has regular inverse. A tangential derivation preserves the
ideal, so every relation on the hypersurface can be differentiated.
Prepared with OpenAI Codex.
-/

namespace DoubleOctic.LocalVanish

open DoubleOctic.Legal DoubleOctic.Pullback MvPolynomial

noncomputable section

variable {F : R} {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  (hf : Prime F)

def Vanish (x : K) : Prop :=
  ∃ y ∈ localRing K hf, x = algebraMap R K F * y

theorem vanish_zero : Vanish hf (0 : K) := ⟨0, (localRing K hf).zero_mem, by simp⟩

theorem not_one : ¬Vanish hf (1 : K) := by
  rintro ⟨y, ⟨a, d, hd, rfl⟩, h⟩
  have hn : algebraMap R K d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp (good hf hd))
  refine (away_iff hf _ |>.mp hd) ⟨a, IsFractionRing.injective R K ?_⟩
  rw [← mul_assoc, eq_mul_inv_iff_mul_eq₀ hn, one_mul, ← map_mul] at h
  exact h

variable {hf} {x y : K}

theorem Vanish.mul (hx : Vanish hf x) (hy : y ∈ localRing K hf) : Vanish hf (x*y) := by
  obtain ⟨z, hz, rfl⟩ := hx
  exact ⟨z*y, (localRing K hf).mul_mem hz hy, mul_assoc _ _ _⟩

theorem unit_outside (hn : x ≠ 0) (hi : x⁻¹ ∈ localRing K hf) : ¬Vanish hf x := by
  intro h
  exact not_one (K := K) hf ((mul_inv_cancel₀ hn) ▸ h.mul hi)

theorem inverse (hx : x ∈ localRing K hf) (hn : ¬Vanish hf x) :
    x⁻¹ ∈ localRing K hf := by
  obtain ⟨a, d, hd, rfl⟩ := hx
  have ha : a ∈ away hf := by
    rw [away_iff]
    rintro ⟨b, rfl⟩
    exact hn ⟨algebraMap R K b * (algebraMap R K d)⁻¹, ⟨b, d, hd, rfl⟩,
      by rw [map_mul, mul_assoc]⟩
  exact ⟨d, a, ha, by rw [_root_.mul_inv_rev, inv_inv]⟩

theorem Vanish.deriv (hx : Vanish hf x) {D : Derivation ℤ K K}
    (hF : D (algebraMap R K F) = 0)
    (hr : ∀ z ∈ localRing K hf, D z ∈ localRing K hf) : Vanish hf (D x) := by
  obtain ⟨z, hz, rfl⟩ := hx
  exact ⟨D z, hr z hz, by rw [Derivation.leibniz, hF, smul_zero, add_zero, smul_eq_mul]⟩

variable {k ι : Type*} [Field k] (φ : k →+* K) (u : ι → K)

theorem eval_mem (hφ : ∀ a, φ a ∈ localRing K hf) (hu : ∀ i, u i ∈ localRing K hf)
    (p : MvPolynomial ι k) : eval₂Hom φ u p ∈ localRing K hf := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hφ a
  | add p q hp hq => rw [map_add]; exact (localRing K hf).add_mem hp hq
  | mul_X p i hp => rw [map_mul, eval₂Hom_X']; exact (localRing K hf).mul_mem hp (hu i)

theorem scalar (hφ : ∀ a, φ a ∈ localRing K hf) (a : k) (ha : Vanish hf (φ a)) :
    a = 0 := by
  by_contra h
  have hne := (map_ne_zero_iff φ φ.injective).mpr h
  exact unit_outside hne (by rw [← map_inv₀]; exact hφ _) ha

variable [Fintype ι] [DecidableEq ι]

/-- Independence on the hypersurface follows by total-degree induction.
The coefficient field may already contain other coordinates of the chart. -/
theorem outside [CharZero k] (hφ : ∀ a, φ a ∈ localRing K hf)
    (D : ι → Derivation ℤ K K)
    (hF : ∀ j, D j (algebraMap R K F) = 0)
    (hr : ∀ j z, z ∈ localRing K hf → D j z ∈ localRing K hf)
    (hc : ∀ j a, D j (φ a) = 0) (hx : ∀ j i, D j (u i) = if i = j then 1 else 0)
    (p : MvPolynomial ι k) (h : Vanish hf (eval₂Hom φ u p)) : p = 0 := by
  suffices hs : ∀ n (q : MvPolynomial ι k), q.totalDegree ≤ n →
      Vanish hf (eval₂Hom φ u q) → q = 0 from hs _ p le_rfl h
  have finish (q : MvPolynomial ι k) (he : Vanish hf (eval₂Hom φ u q))
      (hq : q = C (q.coeff 0)) : q = 0 := by
    rw [hq, eval₂Hom_C] at he
    rw [hq, scalar φ hφ _ he, map_zero]
  intro n
  induction n with
  | zero =>
    intro q hq he
    exact finish q he (totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hq))
  | succ n ih =>
    intro q hq he
    apply finish q he
    apply DoubleOctic.Differential.constant
    intro j
    apply ih _ (DoubleOctic.Differential.drop hq j)
    have h' := he.deriv (hF j) (hr j)
    rw [ResidueCalculus.derivation_eval₂_chain _ _ _ (hc j)] at h'
    simpa [hx] using h'

end
end DoubleOctic.LocalVanish

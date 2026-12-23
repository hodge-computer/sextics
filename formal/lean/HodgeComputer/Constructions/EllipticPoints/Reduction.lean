import HodgeComputer.Constructions.EllipticPoints.Basic
import HodgeComputer.Constructions.EllipticPoints.PartialFractions

/-!
# Reduction of the even part modulo the elliptic derivative

This is the existence half of Lemma 4 of Diamond and Burns, projected to the
even part under y ↦ -y.  At a branch point the coefficient of the highest
possible pole vanishes, but the next coefficient is always invertible.  Thus
even the *simple* pole is eliminated there.
-/

noncomputable section
namespace EllipticPoints
open RatFunc
variable {K : Type} [Field K] [CharZero K]
variable (dx : Derivation ℚ (RatFunc K) (RatFunc K))
  (hX : dx X = 1) (hC : ∀ a : K, dx (C a) = 0)

omit [CharZero K] in
open scoped Classical in
private theorem extend_sum {s t : Finset K} (c : K → K) (hst : s ⊆ t) :
    ∑ u ∈ t, C (if u ∈ s then c u else 0) / (X - C u) =
      ∑ u ∈ s, C (c u) / (X - C u) := by
  rw [← Finset.sum_subset hst (f := fun u => C (if u ∈ s then c u else 0) / (X - C u))
    (by intros u _ hu; simp [hu])]
  exact Finset.sum_congr rfl fun u hu => by simp [hu]

/-- Functions admitting the desired normal form constitute a subspace over the
coefficient field, for any fixed set of permitted poles. -/
private def reducibles (hC : ∀ a : K, dx (C a) = 0) (S : K → Prop) : Submodule K (RatFunc K) where
  carrier := {g | ∃ (h : RatFunc K) (a b : K) (s : Finset K) (c : K → K),
    (∀ t ∈ s, t ^ 3 + 1 ≠ 0 ∧ S t) ∧
    g = op dx h + C a + C b * X + ∑ t ∈ s, C (c t) / (X - C t)}
  zero_mem' := by
    exact ⟨0, 0, 0, ∅, fun _ => 0, by simp, by simp [op]⟩
  add_mem' := by
    classical
    rintro _ _ ⟨h, a, b, s, c, hs, rfl⟩ ⟨k, u, v, t, d, ht, rfl⟩
    refine ⟨h + k, a + u, b + v, s ∪ t,
      fun z => (if z ∈ s then c z else 0) + (if z ∈ t then d z else 0), ?_, ?_⟩
    · intro z hz
      exact (Finset.mem_union.mp hz).elim (hs z) (ht z)
    · simp only [op, map_add, add_div, Finset.sum_add_distrib]
      rw [extend_sum c Finset.subset_union_left, extend_sum d Finset.subset_union_right]
      ring
  smul_mem' := by
    rintro m _ ⟨h, a, b, s, c, hs, rfl⟩
    refine ⟨C m * h, m * a, m * b, s, fun t => m * c t, hs, ?_⟩
    simp only [smul_eq_C_mul, op, map_mul, dx.leibniz, hC, smul_eq_mul,
      mul_add, Finset.mul_sum, mul_div_assoc]
    ring

omit [CharZero K] in
private theorem cmul_mem {S : Submodule K (RatFunc K)} (a : K)
    {g : RatFunc K} (hg : g ∈ S) : C a * g ∈ S := by
  rw [← smul_eq_C_mul]
  exact S.smul_mem _ hg

omit [CharZero K] in
private theorem solve_mem {S : Submodule K (RatFunc K)} {a : K} {g r : RatFunc K}
    (ha : a ≠ 0) (hr : r ∈ S) (he : C a * g + r ∈ S) : g ∈ S := by
  have h := cmul_mem a⁻¹ (S.sub_mem he hr)
  simpa [← mul_assoc, ← map_mul, ha] using h

section
variable (S : K → Prop)
include hC

private theorem op_mem (h : RatFunc K) : op dx h ∈ reducibles dx hC S :=
  ⟨h, 0, 0, ∅, fun _ => 0, by simp, by simp⟩

private theorem const_mem : 1 ∈ reducibles dx hC S :=
  ⟨0, 1, 0, ∅, fun _ => 0, by simp, by simp [op]⟩

private theorem x_mem : X ∈ reducibles dx hC S :=
  ⟨0, 0, 1, ∅, fun _ => 0, by simp, by simp [op]⟩

include hX

/-- The leading coefficient in `D(y x^j)` is `2j+3`. -/
private theorem poly_mem (k : ℕ) : X ^ k ∈ reducibles dx hC S := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simpa using const_mem dx hC S
    | 1 => simpa using x_mem dx hC S
    | 2 =>
      have h := op_mem dx hC S 1
      apply solve_mem (a := 3) (r := 0) (by norm_num) (Submodule.zero_mem _)
      simpa [op, map_ofNat] using h
    | n + 3 =>
      have e : op dx (X ^ (n + 1)) =
          C (2 * ((n : K) + 1) + 3) * X ^ (n + 3) + C (2 * ((n : K) + 1)) * X ^ n := by
        rw [op, dx.leibniz_pow, Nat.succ_sub_one, hX, nsmul_eq_mul, smul_eq_mul]
        simp only [map_add, map_mul, map_ofNat, map_natCast, Nat.cast_add, Nat.cast_one, map_one]
        ring
      have h := op_mem dx hC S (X ^ (n + 1))
      rw [e] at h
      exact solve_mem (by exact_mod_cast (show 2 * (n + 1) + 3 ≠ 0 by omega))
        (cmul_mem _ (ih n (by omega))) h

private theorem inv_at (t : K) : (X - C t) * (X - C t)⁻¹ = 1 := by
  apply mul_inv_cancel₀
  intro he
  have e := congrArg dx (sub_eq_zero.mp he)
  rw [hX, hC] at e
  exact one_ne_zero e

/-- Laurent recurrence with `u = 1 / (x-t)`. Writing the regular remainder
as an affine function times `u^n` also covers `n = 0`. -/
private theorem pole_step (t : K) (n : ℕ) :
    let u := (X - C t)⁻¹
    let m := (n : K) + 1
    op dx (u ^ (n+1)) =
      C (-2 * m * (t^3 + 1)) * u ^ (n+2) +
      C ((3 - 6 * m) * t^2) * u ^ (n+1) +
      (C (3 - 2 * m) * (X * u^n) + C ((3 - 4 * m) * t) * u^n) := by
  dsimp only
  rw [op, dx.leibniz_pow, Nat.succ_sub_one, dx.leibniz_inv, map_sub, hX, hC,
    nsmul_eq_mul, smul_eq_mul, smul_eq_mul]
  simp only [map_mul, map_add, map_sub, map_pow, map_neg, map_natCast, map_ofNat,
    Nat.cast_add, Nat.cast_one, map_one, pow_succ _ (n+1), pow_succ _ n]
  have hu := inv_at dx hX hC t
  generalize (X - C t)⁻¹ = u at *
  linear_combination (u ^ n * (3 * (X+C t) - 2 * ((n : RatFunc K)+1) *
    ((X^2 + X*C t + C t^2) * u + X + 2*C t))) * hu

private theorem xu_mem (t : K) (n : ℕ)
    (ih : ∀ j ≤ n, (X - C t)⁻¹ ^ j ∈ reducibles dx hC S) :
    X * (X - C t)⁻¹ ^ n ∈ reducibles dx hC S := by
  cases n with
  | zero => simpa using x_mem dx hC S
  | succ n =>
    have e : X * (X - C t)⁻¹ ^ (n + 1) =
        (X - C t)⁻¹ ^ n + C t * (X - C t)⁻¹ ^ (n + 1) := by
      rw [pow_succ]
      linear_combination (X - C t)⁻¹ ^ n * inv_at dx hX hC t
    rw [e]
    exact Submodule.add_mem _ (ih n (by omega)) (cmul_mem t (ih _ le_rfl))

private theorem pole_mem (t : K) (hS : S t) (k : ℕ) : (X - C t)⁻¹ ^ k ∈ reducibles dx hC S := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simpa using const_mem dx hC S
    | n + 1 =>
      have step (j : ℕ) := op_mem dx hC S ((X - C t)⁻¹ ^ (j+1))
      by_cases ht : t^3 + 1 = 0
      · -- At branch points use the coefficient of the pole of order n+1.
        have hj := step n
        rw [pole_step dx hX hC t n] at hj
        simp only [ht, mul_zero, map_zero, zero_mul, zero_add] at hj
        have ht0 : t ≠ 0 := by intro e; simp [e] at ht
        have hc : (3 : K) - 6 * ((n : K) + 1) ≠ 0 := by
          apply sub_ne_zero.mpr
          exact_mod_cast (show 3 ≠ 6 * (n + 1) by omega)
        refine solve_mem (mul_ne_zero hc (pow_ne_zero _ ht0)) ?_ hj
        exact Submodule.add_mem _ (cmul_mem _ (xu_mem dx hX hC S t n (fun j hj => ih j (by omega))))
          (cmul_mem _ (ih n (by omega)))
      · match n with
        | 0 =>
          -- Away from branch points leave the simple pole in the normal form.
          exact ⟨0, 0, 0, {t}, fun _ => 1, by simp [ht, hS], by simp [op]⟩
        | j + 1 =>
          have hj := step j
          rw [pole_step dx hX hC t j, add_assoc] at hj
          have hs : (j : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
          refine solve_mem (mul_ne_zero (mul_ne_zero (by norm_num) hs) ht) ?_ hj
          exact Submodule.add_mem _ (cmul_mem _ (ih (j+1) (by omega)))
            (Submodule.add_mem _ (cmul_mem _ (xu_mem dx hX hC S t j (fun i hi => ih i (by omega))))
              (cmul_mem _ (ih j (by omega))))

end

include hC hX

/-- Even elliptic Hermite reduction. The poles in the remainder are simple,
occur only at poles of the input, and avoid the branch polynomial. -/
theorem reduce_supported [IsAlgClosed K] (g : RatFunc K) :
    ∃ (h : RatFunc K) (a b : K) (s : Finset K) (c : K → K),
      (∀ t ∈ s, t ^ 3 + 1 ≠ 0 ∧ g.denom.eval t = 0) ∧
      g = op dx h + C a + C b * X + ∑ t ∈ s, C (c t) / (X - C t) :=
  pf_induction_at g (fun v => v ∈ reducibles dx hC (fun t => g.denom.eval t = 0))
    (fun _ _ => Submodule.add_mem _) (fun a _ => cmul_mem a)
    (poly_mem dx hX hC _) (fun t ht n => pole_mem dx hX hC _ t ht (n+1))

/-- Even elliptic Hermite reduction. The poles in the remainder are simple,
and none lie over a root of the branch polynomial. -/
theorem reduce [IsAlgClosed K] (g : RatFunc K) :
    ∃ (h : RatFunc K) (a b : K) (s : Finset K) (c : K → K),
      (∀ t ∈ s, t ^ 3 + 1 ≠ 0) ∧
      g = op dx h + C a + C b * X + ∑ t ∈ s, C (c t) / (X - C t) := by
  obtain ⟨h, a, b, s, c, hs, he⟩ := reduce_supported dx hX hC g
  exact ⟨h, a, b, s, c, fun t ht => (hs t ht).1, he⟩

end EllipticPoints

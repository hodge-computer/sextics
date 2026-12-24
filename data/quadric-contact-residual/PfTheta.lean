import HodgeComputer.Constructions.DoubleOctic.Homotopy

/-!
# The current of a moving matrix factorization

Given `M P = P M = f I`, use the antisymmetrized trace of three
alternating pairs of differentials, followed by `dq` and `dr`.
There is no rank assumption. The nine derivatives include the
deformation parameter, in position zero.
-/

set_option autoImplicit false

namespace PfaffianCurrent
open Matrix Equiv DoubleOctic.Homotopy
noncomputable section

abbrev I := Fin 9
abbrev Perm9 := Equiv.Perm I
abbrev Diff (R : Type*) [CommRing R] := Derivation ℤ R R

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]

def sgn (σ : Perm9) : R := ((Perm.sign σ : ℤˣ) : ℤ)

private theorem swap_sign {i j : I} (h : i ≠ j) (σ : Perm9) :
    sgn (R := R) (σ * swap i j) = -sgn σ := by
  simp [sgn, Perm.sign_mul, Perm.sign_swap h]

private theorem cancel {i j : I} (h : i ≠ j) (B : Perm9 → R)
    (hB : ∀ σ, B (σ * swap i j) = B σ) :
    (∑ σ : Perm9, sgn σ * B σ) = 0 := by
  refine Finset.sum_involution (fun σ _ => σ * swap i j) ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
  · intro σ _
    rw [swap_sign h, hB, neg_mul, add_neg_cancel]
  · intro σ _ _ he
    have z := congrArg (fun p : Perm9 => p i) he
    simp only [Perm.mul_apply, swap_apply_left] at z
    exact h (σ.injective z.symm)
  · simp [mul_assoc]

def dm (d : Diff R) (A : Matrix ι ι R) : Matrix ι ι R := A.map d

omit [Fintype ι] in
private theorem dm_commute {d e : Diff R} (h : Function.Commute d e) (A : Matrix ι ι R) :
    dm d (dm e A) = dm e (dm d A) := by
  ext i j
  exact h (A i j)

private theorem dm_mul (d : Diff R) (A B : Matrix ι ι R) :
    dm d (A * B) = dm d A * B + A * dm d B := by
  ext i j
  simp only [dm, map_apply, Matrix.mul_apply, map_sum, Derivation.leibniz,
    smul_eq_mul, Finset.sum_add_distrib]
  rw [add_comm]
  exact congrArg (· + _) (Finset.sum_congr rfl (fun _ _ => mul_comm _ _))

private theorem dm_trace (d : Diff R) (A : Matrix ι ι R) :
    d (trace A) = trace (dm d A) := by
  simp [trace, dm]

def word (D : I → Diff R) (M P : Matrix ι ι R) (q r : R) (σ : Perm9) : R :=
  trace (dm (D (σ 1)) M * dm (D (σ 2)) P * dm (D (σ 3)) M *
    dm (D (σ 4)) P * dm (D (σ 5)) M * dm (D (σ 6)) P) * D (σ 7) q * D (σ 8) r

private theorem zero_add_zero {a b : R} (ha : a = 0) (hb : b = 0) : a + b = 0 := by
  rw [ha, hb, add_zero]

variable (D : I → Diff R) (M P : Matrix ι ι R) (q r : R)

set_option maxHeartbeats 1500000 in
theorem closed (hc : ∀ i j, Function.Commute (D i) (D j)) :
    (∑ σ : Perm9, sgn σ * D (σ 0) (word D M P q r σ)) = 0 := by
  simp only [word, Derivation.leibniz, smul_eq_mul, dm_trace, dm_mul,
    trace_add, mul_add, add_mul, Finset.sum_add_distrib]
  refine zero_add_zero ?_ (zero_add_zero ?_ (zero_add_zero (zero_add_zero
    (zero_add_zero (zero_add_zero (zero_add_zero ?_ ?_) ?_) ?_) ?_) ?_))
  · refine cancel (i := 0) (j := 8) (by decide) _ ?_
    intro σ
    simp (disch := decide) only [Perm.mul_apply, swap_apply_def, ite_eq_left, ite_eq_right]
    rw [hc (σ 8) (σ 0)]
  · refine cancel (i := 0) (j := 7) (by decide) _ ?_
    intro σ
    simp (disch := decide) only [Perm.mul_apply, swap_apply_def, ite_eq_left, ite_eq_right]
    rw [hc (σ 7) (σ 0)]
  · refine cancel (i := 0) (j := 1) (by decide) _ ?_
    intro σ
    simp (disch := decide) only [Perm.mul_apply, swap_apply_def, ite_eq_left, ite_eq_right]
    rw [dm_commute (hc (σ 1) (σ 0))]
  · refine cancel (i := 0) (j := 2) (by decide) _ ?_
    intro σ
    simp (disch := decide) only [Perm.mul_apply, swap_apply_def, ite_eq_left, ite_eq_right]
    rw [dm_commute (hc (σ 2) (σ 0))]
  · refine cancel (i := 0) (j := 3) (by decide) _ ?_
    intro σ
    simp (disch := decide) only [Perm.mul_apply, swap_apply_def, ite_eq_left, ite_eq_right]
    rw [dm_commute (hc (σ 3) (σ 0))]
  · refine cancel (i := 0) (j := 4) (by decide) _ ?_
    intro σ
    simp (disch := decide) only [Perm.mul_apply, swap_apply_def, ite_eq_left, ite_eq_right]
    rw [dm_commute (hc (σ 4) (σ 0))]
  · refine cancel (i := 0) (j := 5) (by decide) _ ?_
    intro σ
    simp (disch := decide) only [Perm.mul_apply, swap_apply_def, ite_eq_left, ite_eq_right]
    rw [dm_commute (hc (σ 5) (σ 0))]
  · refine cancel (i := 0) (j := 6) (by decide) _ ?_
    intro σ
    simp (disch := decide) only [Perm.mul_apply, swap_apply_def, ite_eq_left, ite_eq_right]
    rw [dm_commute (hc (σ 6) (σ 0))]

private def cycle : Perm9 :=
  swap 0 1 * swap 1 2 * swap 2 3 * swap 3 4 * swap 4 5 * swap 5 6

private theorem cycle_sign : Perm.sign cycle = 1 := by
  simp only [cycle, Perm.sign_mul, Perm.sign_swap (show (0 : I) ≠ 1 by decide),
    Perm.sign_swap (show (1 : I) ≠ 2 by decide), Perm.sign_swap (show (2 : I) ≠ 3 by decide),
    Perm.sign_swap (show (3 : I) ≠ 4 by decide), Perm.sign_swap (show (4 : I) ≠ 5 by decide),
    Perm.sign_swap (show (5 : I) ≠ 6 by decide)]
  simp

private def tailWord (σ : Perm9) :=
  trace (M * dm (D (σ 0)) P * dm (D (σ 1)) M * dm (D (σ 2)) P * dm (D (σ 3)) M *
    dm (D (σ 4)) P * dm (D (σ 5)) M * dm (D (σ 6)) P) * D (σ 7) q * D (σ 8) r

private theorem factor [DecidableEq ι] (f : R) (h : M * P = f • (1 : Matrix ι ι R))
    (σ : Perm9) :
    D (σ 0) f * word D M P q r σ =
      tailWord D P M q r (σ * cycle) + tailWord D M P q r σ := by
  let A := dm (D (σ 0)) M
  let B := dm (D (σ 0)) P
  have e : D (σ 0) f • (1 : Matrix ι ι R) = A * P + M * B := by
    rw [show A = dm _ M from rfl, show B = dm _ P from rfl, ← dm_mul, h]
    ext i j
    by_cases hij : i = j
    · simp [hij, dm]
    · simp [hij, dm]
  let W := dm (D (σ 1)) M * dm (D (σ 2)) P * dm (D (σ 3)) M *
    dm (D (σ 4)) P * dm (D (σ 5)) M * dm (D (σ 6)) P
  have E : D (σ 0) f * trace W = trace (P * W * A) + trace (M * B * W) := by
    rw [← smul_eq_mul, ← trace_smul, ← Matrix.one_mul W, ← smul_mul_assoc, e,
      Matrix.one_mul, add_mul, trace_add]
    rw [← trace_mul_cycle P W A]
  rw [word, ← mul_assoc, ← mul_assoc, E]
  simp only [tailWord, A, B, W, Perm.mul_apply, show cycle 0 = 1 by decide,
    show cycle 1 = 2 by decide, show cycle 2 = 3 by decide, show cycle 3 = 4 by decide,
    show cycle 4 = 5 by decide, show cycle 5 = 6 by decide, show cycle 6 = 0 by decide,
    show cycle 7 = 7 by decide, show cycle 8 = 8 by decide, add_mul, mul_assoc]

private theorem tail_sum :
    (∑ σ : Perm9, sgn σ * tailWord D M P q r (σ * cycle)) =
      ∑ σ : Perm9, sgn σ * tailWord D M P q r σ := by
  apply Fintype.sum_equiv (Equiv.mulRight cycle)
  intro σ
  simp [sgn, Perm.sign_mul, cycle_sign]

private theorem paired [DecidableEq ι] (f : R) (h : M * P = f • (1 : Matrix ι ι R)) :
    (∑ σ : Perm9, sgn σ * (D (σ 0) (f + q*r) * word D M P q r σ)) =
      (∑ σ : Perm9, sgn σ * tailWord D P M q r σ) +
      ∑ σ : Perm9, sgn σ * tailWord D M P q r σ := by
  simp only [map_add, Derivation.leibniz, smul_eq_mul, add_mul, factor D M P q r f h,
    mul_add, Finset.sum_add_distrib, tail_sum]
  suffices z :
      (∑ σ : Perm9, sgn σ * (q * D (σ 0) r * word D M P q r σ)) +
      (∑ σ : Perm9, sgn σ * (r * D (σ 0) q * word D M P q r σ)) = 0 by rw [z, add_zero]
  refine zero_add_zero ?_ ?_
  · refine cancel (i := 0) (j := 8) (by decide) _ ?_
    intro σ
    simp (disch := decide) only [word, Perm.mul_apply, swap_apply_def, ite_eq_left, ite_eq_right]
    ac_rfl
  · refine cancel (i := 0) (j := 7) (by decide) _ ?_
    intro σ
    simp (disch := decide) only [word, Perm.mul_apply, swap_apply_def, ite_eq_left, ite_eq_right]
    ac_rfl

/-- The signed coefficients of the alternating eight-form in nine directions. -/
def flux (i : I) :=
  ∑ σ : Perm9, if σ 0 = i then
    sgn σ * (word D M P q r σ - word D P M q r σ) else 0

private theorem flux_sum (g : I → R →+ R) :
    ∑ i, g i (flux D M P q r i) =
      ∑ σ : Perm9, g (σ 0) (sgn σ * (word D M P q r σ - word D P M q r σ)) := by
  simp only [flux, map_sum, apply_ite (g _), map_zero]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun σ _ => by simp

theorem flux_closed (hc : ∀ i j, Function.Commute (D i) (D j)) :
    ∑ i, D i (flux D M P q r i) = 0 := by
  have h (σ : Perm9) : D (σ 0) (sgn σ : R) = 0 := by
    exact (D (σ 0)).map_intCast _
  rw [show (∑ i, D i (flux D M P q r i)) = _ from
      flux_sum D M P q r (fun j => (D j).toLinearMap.toAddMonoidHom)]
  simp only [LinearMap.toAddMonoidHom_coe, Derivation.coeFn_coe, Derivation.leibniz, h,
    smul_eq_mul, mul_zero, add_zero, map_sub, mul_sub, Finset.sum_sub_distrib,
    closed D M P q r hc, closed D P M q r hc, sub_self]

theorem flux_tangent [DecidableEq ι] (f : R)
    (h : M * P = f • (1 : Matrix ι ι R)) (k : P * M = f • (1 : Matrix ι ι R)) :
    (∑ i, D i (f + q*r) * flux D M P q r i) = 0 := by
  rw [show (∑ i, D i (f + q*r) * flux D M P q r i) = _ from
      flux_sum D M P q r (fun j => AddMonoidHom.mulLeft (D j (f + q*r)))]
  have hmul (a b c : R) : AddMonoidHom.mulLeft a (b * c) = b * (a * c) := mul_left_comm a b c
  simp only [hmul]
  simp only [
    mul_sub, Finset.sum_sub_distrib, paired D M P q r f h, paired D P M q r f k]
  rw [add_comm, sub_self]

/-- The original eight-form coefficient. Position zero is never used. -/
def theta (E : Fin 8 → Diff R) (M P : Matrix ι ι R) (q r : R) : R :=
  flux (Fin.cons 0 E) M P q r 0

variable {S : Type*} [CommRing S]

private theorem map_word (T : I → Diff S) (φ : R →+* S)
    (h : ∀ (i : I), i ≠ 0 → ∀ x, φ (D i x) = T i (φ x)) (σ : Perm9) (hσ : σ 0 = 0) :
    φ (word D M P q r σ) = word T (M.map φ) (P.map φ) (φ q) (φ r) σ := by
  have hne (i : I) (hi : i ≠ 0) : σ i ≠ 0 := fun H => hi (σ.injective (H.trans hσ.symm))
  have hd (i : I) (hi : i ≠ 0) (A : Matrix ι ι R) :
      (dm (D (σ i)) A).map φ = dm (T (σ i)) (A.map φ) := by
    ext j k
    exact h (σ i) (hne _ hi) (A j k)
  have ht (A : Matrix ι ι R) : φ (trace A) = trace (A.map φ) := by simp [trace]
  simp only [word, map_mul, ht, Matrix.map_mul,
    hd 1 (by decide), hd 2 (by decide), hd 3 (by decide), hd 4 (by decide),
    hd 5 (by decide), hd 6 (by decide),
    h (σ 7) (hne 7 (by decide)), h (σ 8) (hne 8 (by decide))]

theorem map_flux (T : I → Diff S) (φ : R →+* S)
    (h : ∀ (i : I), i ≠ 0 → ∀ x, φ (D i x) = T i (φ x)) :
    φ (flux D M P q r 0) = flux T (M.map φ) (P.map φ) (φ q) (φ r) 0 := by
  rw [flux, flux, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hσ : σ 0 = 0
  · simp only [ite_eq_left hσ, map_mul, map_sub, sgn, map_intCast,
      map_word D M P q r T φ h σ hσ, map_word D P M q r T φ h σ hσ]
  · simp [hσ]

theorem map_theta (E : Fin 8 → Diff R) (T : Fin 8 → Diff S) (φ : R →+* S)
    (h : ∀ (i : Fin 8) x, φ (E i x) = T i (φ x)) :
    φ (theta E M P q r) = theta T (M.map φ) (P.map φ) (φ q) (φ r) := by
  apply map_flux
  intro i hi
  cases i using Fin.cases with
  | zero => exact absurd rfl hi
  | succ i => simpa only [Fin.cons_succ] using h i

@[simp] theorem theta_zero (E : Fin 8 → Diff R) :
    theta E M P 0 r = 0 := by simp [theta, flux, word]

end
end PfaffianCurrent

import HodgeComputer.Constructions.StrictCertificate.RadialCorrection

/-!
# Block sign on polynomial fields

Negate the three Y coordinates. On a polynomial vector field the
corresponding pushforward also changes the signs of its last three
components. Directional derivatives and divergence transform naturally.
Prepared with OpenAI Codex.
-/

noncomputable section
namespace StrictCertificate.Sign

open MvPolynomial HodgeTestbed StrictCertificate.Axis StrictCertificate.Division

variable (k : Type*) [Field k]

def coeffSign (i : I) : k := if i.val < 3 then 1 else -1
def weight (i : I) : P k := C (coeffSign k i)
def flip : P k →ₐ[k] P k := aeval fun i => weight k i * X i
def act (N : I → P k) (i : I) := weight k i * flip k (N i)

theorem flip_X (i : I) : flip k (X i) = weight k i * X i := by simp [flip]

theorem flip_C (c : k) : flip k (C c) = C c := by simp [flip]

theorem flip_weight (i : I) : flip k (weight k i) = weight k i := flip_C _ _

theorem square (i : I) : weight k i * weight k i = 1 := by
  unfold weight coeffSign
  split <;> simp

theorem twice (p : P k) : flip k (flip k p) = p := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [flip_C, flip_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, flip_X, map_mul, flip_X, flip_weight,
      ← mul_assoc (weight k i) (weight k i), square, one_mul]

theorem twice_act (N : I → P k) (i : I) : act k (act k N) i = N i := by
  rw [act, act, map_mul, flip_weight, twice, ← mul_assoc, square, one_mul]

theorem derivative (p : P k) (i : I) :
    pderiv i (flip k p) = weight k i * flip k (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [flip_C, pderiv_C, map_zero, mul_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add, mul_add]
  | mul_X p j hp =>
    have hw : pderiv i (weight k j) = 0 := pderiv_C
    rw [map_mul, pderiv_mul, hp, pderiv_mul, map_add, map_mul, map_mul, flip_X,
      pderiv_mul, hw, zero_mul, zero_add]
    by_cases h : j = i
    · subst j
      rw [pderiv_X_self, map_one]
      ring
    · rw [pderiv_X_of_ne h, map_zero]
      ring

theorem normal (p : P k) (N : I → P k) :
    directional (flip k p) (act k N) = flip k (directional p N) := by
  rw [directional, directional, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [derivative, act, map_mul, mul_mul_mul_comm, square, one_mul]

theorem div (N : I → P k) :
    divergence (act k N) = flip k (divergence N) := by
  rw [divergence, divergence, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [act, pderiv_mul, derivative, ← mul_assoc, square, one_mul,
    show pderiv i (weight k i) = 0 from pderiv_C, zero_mul, zero_add]

theorem divnum (D : P k) (N : I → P k) :
    divergenceNumerator (flip k D) (act k N) = flip k (divergenceNumerator D N) := by
  rw [divergenceNumerator, div, normal, divergenceNumerator, map_sub, map_mul]

variable {k} {p : P k} {N : I → P k} {m : ℕ}

theorem fixed (hp : Fixed (axis k) p) : Fixed (axis k) (flip k p) := by
  constructor
  · intro h
    exact hp.ne (by rw [← twice k p, h, map_zero])
  · rw [StrictCertificate.Axis.apply, derivative, derivative,
      show weight k 0 = 1 by simp [weight, coeffSign],
      show weight k 1 = 1 by simp [weight, coeffSign], one_mul, one_mul,
      ← map_add, ← StrictCertificate.Axis.apply, hp.zero, map_zero]

theorem homogeneous (hp : p.IsHomogeneous m) : (flip k p).IsHomogeneous m := by
  simpa only [one_mul, flip] using hp.aeval (fun i => weight k i * X i)
    (fun i => (isHomogeneous_X k i).C_mul (coeffSign k i))

theorem act_homogeneous (hN : ∀ i, (N i).IsHomogeneous m) (i : I) :
    (act k N i).IsHomogeneous m :=
  (homogeneous (hN i)).C_mul _

end StrictCertificate.Sign
end

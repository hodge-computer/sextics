import Proposal.PfCompare

/-! # Alternation eliminates the derivatives of the scalar pair. -/
set_option autoImplicit false
namespace PfaffianCurrent.Compare
open Matrix Equiv
noncomputable section
variable {R V W : Type} [CommRing R] [Fintype V] [Fintype W]
  [DecidableEq V] [DecidableEq W]

def alt (u v : I → R) (p : Perm9 → R) : R :=
  ∑ σ : Perm9, if σ 0 = 0 then sgn σ * (p σ * u (σ 7) * v (σ 8)) else 0

theorem alt_add (u v : I → R) (p q : Perm9 → R) :
    alt u v (fun σ => p σ + q σ) = alt u v p + alt u v q := by
  unfold alt
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split <;> simp only [add_mul, mul_add, add_zero]

theorem alt_sub (u v : I → R) (p q : Perm9 → R) :
    alt u v (fun σ => p σ - q σ) = alt u v p - alt u v q := by
  unfold alt
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split <;> simp only [sub_mul, mul_sub, sub_zero]

private theorem cancel {i j : I} (h : i ≠ j) (B : Perm9 → R)
    (hB : ∀ σ, B (σ * swap i j) = B σ) :
    (∑ σ : Perm9, sgn σ * B σ) = 0 := by
  refine Finset.sum_involution (fun σ _ => σ * swap i j) ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
  · intro σ _
    simp [sgn, Perm.sign_mul, Perm.sign_swap h, hB]
  · intro σ _ _ he
    have z := congrArg (fun p : Perm9 => p i) he
    simp only [Perm.mul_apply, swap_apply_left] at z
    exact h (σ.injective z.symm)
  · simp [mul_assoc]

private theorem cancel_weight {i j : I} (h : i ≠ j) (hi : i ≠ 0) (hj : j ≠ 0)
    (B : Perm9 → R) (hB : ∀ σ, B (σ * swap i j) = B σ) :
    (∑ σ : Perm9, if σ 0 = 0 then sgn σ * B σ else 0) = 0 := by
  simp_rw [← mul_ite_zero]
  refine cancel h _ fun σ => ?_
  rw [hB, Perm.mul_apply, swap_apply_of_ne_of_ne (Ne.symm hi) (Ne.symm hj)]

variable {T : Type} [CommRing T] (φ : R →+* T)
variable (u v f : I → R) (q Q : R)
theorem kill (hf : ∀ j, φ (f j + u j * Q + v j * q) = 0)
    (i : I) (hi : i ≠ 0) (hu : i ≠ 7) (hv : i ≠ 8)
    (p : Perm9 → R) (pu : ∀ σ, p (σ * swap i 7) = p σ)
    (pv : ∀ σ, p (σ * swap i 8) = p σ) :
    φ (alt u v (fun σ => f (σ i) * p σ)) = 0 := by
  have a : alt u v (fun σ => u (σ i) * Q * p σ) = 0 := by
    refine cancel_weight hu hi (by decide) _ fun σ => ?_
    simp only [pu, Perm.mul_apply, swap_apply_left, swap_apply_right,
      swap_apply_of_ne_of_ne (Ne.symm hv) (by decide : (8 : I) ≠ 7)]
    ac_rfl
  have b : alt u v (fun σ => v (σ i) * q * p σ) = 0 := by
    refine cancel_weight hv hi (by decide) _ fun σ => ?_
    simp only [pv, Perm.mul_apply, swap_apply_left, swap_apply_right,
      swap_apply_of_ne_of_ne (Ne.symm hu) (by decide : (7 : I) ≠ 8)]
    ac_rfl
  have aux : φ (alt u v (fun σ => (f (σ i) + u (σ i) * Q + v (σ i) * q) * p σ)) = 0 := by
    rw [alt, map_sum]
    refine Finset.sum_eq_zero fun σ _ => ?_
    split <;> simp only [map_mul φ, hf, zero_mul, mul_zero, map_zero]
  simp only [add_mul, alt_add, a, b, add_zero] at aux
  exact aux

namespace Retract
variable (r : Retract R V W) (x : I → r.Letter)
def big (σ : Perm9) := r.tr ((x (σ 1)).X * (x (σ 2)).X * (x (σ 3)).X *
  (x (σ 4)).X * (x (σ 5)).X * (x (σ 6)).X)
def small (σ : Perm9) := trace (r.N * (x (σ 1)).Y * (x (σ 2)).Y * (x (σ 3)).Y *
  (x (σ 4)).Y * (x (σ 5)).Y * (x (σ 6)).Y)

theorem alternate (hb : IsLeftRegular r.b)
    (hf : ∀ j, φ ((x j).f + u j * Q + v j * q) = 0) :
    φ (alt u v (r.big x)) = φ (alt u v (r.small x)) := by
  rw [← sub_eq_zero, ← map_sub, ← alt_sub]
  simp only [big, small, r.comparison _ _ _ _ _ _ hb, alt_add, map_add]
  have hk := kill φ u v (fun i => (x i).f) q Q hf
  have sum {a b : T} (ha : a = 0) (hb' : b = 0) : a + b = 0 := by rw [ha, hb', add_zero]
  repeat' apply sum
  all_goals refine hk _ (by decide) (by decide) (by decide) _ ?_ ?_
  all_goals intro σ; simp (disch := decide) only [Perm.mul_apply, swap_apply_of_ne_of_ne]
end Retract
end
end PfaffianCurrent.Compare

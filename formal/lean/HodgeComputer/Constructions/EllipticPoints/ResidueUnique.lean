import HodgeComputer.Constructions.EllipticPoints.Independence
import HodgeComputer.Constructions.EllipticPoints.Regular
import HodgeComputer.Constructions.EllipticPoints.Criterion

/-!
# A derivative has no simple pole as its only principal part

For the iterated residue in §11, reducing higher poles leaves at most a
simple pole. Its coefficient is independent of the reduction. Indeed if
the primitive has a pole, differentiation increases its order by one.
-/

noncomputable section
namespace EllipticPoints
open RatFunc Pole

variable {K : Type} [Field K]

private theorem value_of_regular (g : RatFunc K) (hg : g ∈ regularAt 0) :
    ∃ b, Value 0 g b := by
  rw [mem_regularAt] at hg
  exact ⟨_, g.num, g.denom, hg,
    ((div_eq_iff (algebraMap_ne_zero g.denom_ne_zero)).mp g.num_div_denom).symm,
    (div_mul_cancel₀ _ hg).symm⟩

/-- The simple pole coefficient modulo regular functions and derivatives
is unique. -/
theorem residue_unique [CharZero K] (a : K) (h g : RatFunc K) (hg : g ∈ regularAt 0)
    (he : C a / X = coord K h + g) : a = 0 := by
  have hx : coord K X = 1 := liftD_X _ _
  have hc : ∀ c : K, coord K (C c) = 0 := by simp [coord]
  obtain ⟨_, hv⟩ := value_of_regular g hg
  have hd : Value 0 (X * coord K h) a := by
    have e : X * coord K h = C a - X * g := by
      rw [eq_sub_iff_add_eq, ← mul_add, ← he, mul_div_cancel₀ _ X_ne_zero]
    rw [e]
    simpa using (Value.const 0 a).sub ((Value.coord 0).mul hv)
  have hh : h ∈ regularAt 0 := by
    rw [mem_regularAt]
    intro hp
    obtain ⟨n, hn, u, hu, hv'⟩ := pole_unit h 0 hp
    have hval := Value.scaled_deriv (coord K) hx hc n hn hv'
    have hzero : Value 0 (X^(n+1) * coord K h) 0 := by
      rw [pow_succ, mul_assoc]
      simpa [zero_pow hn.ne'] using ((Value.coord 0).pow n).mul hd
    rw [map_zero, sub_zero] at hval
    exact mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne')) hu (hval.unique hzero)
  obtain ⟨_, hw⟩ := value_of_regular h hh
  obtain ⟨_, hw'⟩ := hw.deriv (coord K) hx hc
  simpa using hd.unique ((Value.coord 0).mul hw')

end EllipticPoints

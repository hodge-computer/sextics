import HodgeComputer.Constructions.EllipticPoints.Regular
import HodgeComputer.Constructions.EllipticPoints.Criterion

/-!
# Residue decomposition at zero

Repeatedly remove the leading term at zero. Every negative power except the
simple pole has a rational primitive, with no splitting hypothesis on the
rest of the denominator.
-/

noncomputable section
namespace EllipticPoints
open RatFunc
open scoped Polynomial
variable {K : Type} [Field K] [CharZero K]

private theorem pole_primitive (a : K) (n : ℕ) :
    ∃ (b : K) (h : RatFunc K), C a / X^(n+1) = C b / X + coord K h := by
  cases n with
  | zero => exact ⟨a, 0, by simp⟩
  | succ n =>
    refine ⟨0, C (-a / (n+1 : K)) / X^(n+1), ?_⟩
    rw [Derivation.leibniz_div, Derivation.leibniz_pow]
    simp only [coord, liftD_C, liftD_X, zero_apply, map_zero, zero_div, zero_add, smul_eq_mul,
      mul_one, mul_zero, zero_sub, nsmul_eq_mul, Nat.add_sub_cancel]
    simp only [map_div₀, map_neg,
      map_add, map_one, map_natCast, Nat.cast_add, Nat.cast_one]
    have hx : (X : RatFunc K) ≠ 0 := X_ne_zero
    have hn : (n : RatFunc K) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    simp only [pow_succ]
    field_simp

private theorem residue_fraction (p q : K[X]) (hq : q.eval 0 ≠ 0) (n : ℕ) :
    ∃ (a : K) (h g : RatFunc K), g ∈ regularAt 0 ∧
      algebraMap K[X] (RatFunc K) p / (X^n * algebraMap K[X] (RatFunc K) q) =
        C a / X + coord K h + g := by
  induction n generalizing p with
  | zero =>
    refine ⟨0, 0, algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q, ?_, by simp⟩
    rw [div_eq_mul_inv]
    exact mul_mem (regular_poly _ _) (regular_inv _ _ hq)
  | succ n ih =>
    let a := p.eval 0 / q.eval 0
    have hd : Polynomial.X ∣ p - Polynomial.C a * q := by
      rw [← sub_zero Polynomial.X, ← Polynomial.C_0, Polynomial.dvd_iff_isRoot,
        Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        div_mul_cancel₀ _ hq, sub_self]
    obtain ⟨p',hp⟩ := hd
    obtain ⟨b,h,g,hg,he⟩ := ih p'
    obtain ⟨c,w,hw⟩ := pole_primitive a n
    refine ⟨b+c,h+w,g,hg,?_⟩
    have hsplit : algebraMap K[X] (RatFunc K) p / (X^(n+1) * algebraMap K[X] (RatFunc K) q) =
        algebraMap K[X] (RatFunc K) p' / (X^n * algebraMap K[X] (RatFunc K) q) + C a / X^(n+1) := by
      have hq' : algebraMap K[X] (RatFunc K) q ≠ 0 :=
        RatFunc.algebraMap_ne_zero (by intro h; simp [h] at hq)
      have hx : (X : RatFunc K) ≠ 0 := X_ne_zero
      rw [sub_eq_iff_eq_add.mp hp, map_add, map_mul, map_mul, algebraMap_X, algebraMap_C, pow_succ]
      field_simp
    rw [hsplit, he, hw, map_add, map_add]
    ring

/-- Modulo derivatives and functions regular at zero, every rational function
has a representative that is a scalar multiple of the simple pole. -/
theorem residue_exists (u : RatFunc K) :
    ∃ (a : K) (h g : RatFunc K), g ∈ regularAt 0 ∧ u = C a / X + coord K h + g := by
  obtain ⟨q,hq,hd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ u.denom_ne_zero 0
  have hv : q.eval 0 ≠ 0 := mt Polynomial.dvd_iff_isRoot.mpr hd
  have he := u.num_div_denom
  rw [hq, map_zero, sub_zero, map_mul, map_pow, algebraMap_X] at he
  exact he ▸ residue_fraction u.num q hv (u.denom.rootMultiplicity 0)

end EllipticPoints

import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! # A partial fraction induction principle for rational functions

Over a splitting field for the denominator, the powers of the coordinate and
the principal parts at the distinct finite poles span the rational functions.
-/

namespace EllipticPoints

open RatFunc

variable {K : Type} [Field K]

/-- Induct on polynomial monomials and one-pole principal parts, allowing
repeated roots of the denominator. Only poles of the given input occur. -/
theorem pf_induction_at [IsAlgClosed K] (g : RatFunc K) (P : RatFunc K → Prop)
    (add : ∀ u v, P u → P v → P (u + v))
    (scale : ∀ (a : K) u, P u → P (C a * u))
    (poly : ∀ n : ℕ, P (X ^ n))
    (pole : ∀ t : K, g.denom.eval t = 0 → ∀ n : ℕ, P ((X - C t)⁻¹ ^ (n + 1))) : P g := by
  classical
  let lin (t : K) := Polynomial.X - Polynomial.C t
  let s := g.denom.roots.toFinset
  let n (t : K) := g.denom.roots.count t
  have split : g.denom = ∏ t ∈ s, lin t ^ n t :=
    ((IsAlgClosed.splits g.denom).eq_prod_roots_of_monic g.monic_denom).trans
      (Finset.prod_multiset_map_count _ _)
  have monic : ∀ t ∈ s, (lin t).Monic := fun t _ => Polynomial.monic_X_sub_C t
  have cop : Set.Pairwise s fun i j => IsCoprime (lin i) (lin j) :=
    fun _ _ _ _ hij => Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hij).isUnit
  have inv : ∀ t ∈ s, (X - C t)⁻¹ * algebraMap (Polynomial K) (RatFunc K) (lin t) = 1 := by
    intro t ht
    have h : algebraMap (Polynomial K) (RatFunc K) (lin t) ≠ 0 :=
      by simpa using (monic t ht).ne_zero
    simpa [lin] using inv_mul_cancel₀ h
  obtain ⟨q, r, hr, he⟩ :=
    Polynomial.mul_prod_pow_inverse_eq_quo_add_sum_rem_mul_pow_inverse g.num monic cop n inv
  have hg : g = algebraMap (Polynomial K) (RatFunc K) g.num * ∏ t ∈ s, (X - C t)⁻¹ ^ n t := by
    conv_lhs => rw [← num_div_denom g, split]
    simp only [div_eq_mul_inv, map_prod, map_pow, lin, map_sub, algebraMap_X, algebraMap_C,
      ← Finset.prod_inv_distrib, inv_pow]
  have zero : P 0 := by simpa using scale 0 _ (poly 0)
  rw [hg, he]
  refine add _ _ ?_ (Finset.sum_induction _ _ add zero fun t ht =>
    Finset.sum_induction _ _ add zero fun j _ => ?_)
  · clear he
    induction q using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add]; exact add _ _ ha hb
    | monomial m a => rw [algebraMap_monomial]; exact scale a _ (poly m)
  · have hd : (r t j).natDegree = 0 := by
      by_cases h : r t j = 0
      · simp [h]
      apply Nat.lt_one_iff.mp
      apply (Polynomial.natDegree_lt_iff_degree_lt h).mpr
      simpa [lin] using hr t ht j
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd, algebraMap_C]
    have hz := (Polynomial.mem_roots g.denom_ne_zero).mp (Multiset.mem_toFinset.mp ht)
    exact scale _ _ (pole t hz j.val)

/-- Induct on polynomial monomials and one-pole principal parts, allowing
repeated roots of the denominator. -/
theorem pf_induction [IsAlgClosed K] (P : RatFunc K → Prop)
    (add : ∀ u v, P u → P v → P (u + v))
    (scale : ∀ (a : K) u, P u → P (C a * u))
    (poly : ∀ n : ℕ, P (X ^ n))
    (pole : ∀ (t : K) (n : ℕ), P ((X - C t)⁻¹ ^ (n + 1)))
    (g : RatFunc K) : P g :=
  pf_induction_at g P add scale poly (fun t _ => pole t)

end EllipticPoints

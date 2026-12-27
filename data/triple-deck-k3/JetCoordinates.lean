import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import HodgeComputer.Constructions.ResidueTransport.CoordinateIndependence
import HodgeComputer.Constructions.DoubleOctic.Differential

/-!
# The three branches and their independent coordinates

Use the coordinate derivations criterion from `cycle-three` over the rationals
and restrict the coefficient map to the integral parameter algebra.
Prepared with OpenAI Codex assistance.
-/

namespace TripleDeckDP
open MvPolynomial in
theorem eval_injective {K : Type*} [Field K] [CharZero K]
    (D : Fin 6 → Derivation ℤ K K) (V : Fin 6 → K)
    (h : ∀ i j, D i (V j) = if j = i then 1 else 0) :
    Function.Injective (eval₂Hom (Int.castRingHom K) V) := by
  have hq := ResidueCoordinateIndependence.injective_of_coordinate_derivations
    (algebraMap ℚ K) V D (fun i => DoubleOctic.Differential.rat_zero (D i)) h
  have hi : (algebraMap ℚ K).comp (Int.castRingHom ℚ) = Int.castRingHom K :=
    Subsingleton.elim _ _
  intro p q hpq
  apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  apply hq
  rw [eval₂Hom_map_hom, eval₂Hom_map_hom, hi]
  exact hpq

open Polynomial

/-- Vieta's formula on the splitting field, with multiplicities. -/
theorem split_cubic (K : Type) [Field K] [CharZero K] (u v b c : K)
    (_hu : u ≠ 0) (hv : v ≠ 0) {P : Prop}
    (solve : ∀ (L : Type) [Field L] [CharZero L] [Algebra K L] [Module.Finite K L]
      [Algebra.IsSeparable K L] (d : Fin 3 → L),
      (∀ i, (1 - d i ^ 2) * (algebraMap K L u + d i * algebraMap K L v) +
        d i * (algebraMap K L b - d i * algebraMap K L c) = 0) →
      (d 0 * d 1 * d 2 = algebraMap K L u / algebraMap K L v) → P) : P := by
  let p : K[X] := C (-v) * X^3 +
    (C (-u-c) * X^2 + C (v+b) * X + C u)
  have hp : p.natDegree = 3 := by
    have hlo : (C (-u-c) * X^2 + C (v+b) * X + C u).natDegree ≤ 2 := by
      compute_degree
    have hhi := natDegree_C_mul_X_pow 3 (-v) (neg_ne_zero.mpr hv)
    exact (natDegree_add_eq_left_of_natDegree_lt
      (hlo.trans_lt (by rw [hhi]; decide))).trans hhi
  let L := p.SplittingField
  let ι := algebraMap K L
  let q := p.map ι
  have hs : q.Splits := SplittingField.splits p
  have hq : q.natDegree = 3 := by
    unfold q
    rw [natDegree_map_eq_of_injective ι.injective, hp]
  have hl : q.leadingCoeff = -ι v := by
    rw [leadingCoeff, hq, show q = p.map ι from rfl, coeff_map]
    simp only [p, coeff_add, coeff_C_mul]
    simp [coeff_X_pow, coeff_X]
  have hcard : q.roots.card = 3 := hs.natDegree_eq_card_roots.symm.trans hq
  obtain ⟨x, y, z, hr⟩ := Multiset.card_eq_three.mp hcard
  change q.roots = x ::ₘ y ::ₘ z ::ₘ 0 at hr
  have fact (a : L) :
      (1-a^2)*(ι u+a*ι v) + a*(ι b-a*ι c) = -ι v * (a-x)*(a-y)*(a-z) := by
    have h := hs.eval_eq_prod_roots a
    rw [hl, hr] at h
    simp only [q, p, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, Multiset.map_cons, Multiset.map_zero,
      Multiset.prod_cons, Multiset.prod_zero, eval_add, eval_mul, eval_pow,
      eval_C, eval_X] at h
    simp only [_root_.map_sub, _root_.map_add, _root_.map_neg] at h
    linear_combination h
  refine solve L ![x,y,z] ?_ ?_
  · intro i
    change (1-(![x,y,z] i)^2)*(ι u + ![x,y,z] i*ι v) +
      ![x,y,z] i*(ι b - ![x,y,z] i*ι c) = 0
    rw [fact]
    fin_cases i <;> simp
  · change x*y*z = ι u / ι v
    have hi : ι v ≠ 0 := fun e => hv (ι.injective (e.trans (map_zero ι).symm))
    apply (eq_div_iff hi).mpr
    linear_combination -fact 0

end TripleDeckDP

import Proposal.SeedIncidence
import HodgeComputer.Constructions.PolynomialCurves.OpenIncidence

/-!
# The generic polynomial curve on the moving Weierstrass level

Every equation and Jacobian entry comes from the same expression.
The second localization keeps the first coefficient of m invertible.
-/

noncomputable section
namespace CycleWeierstrass

open Polynomial Term ReflectionCoupledFano PolynomialEncoding.PolyOps

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Degree allowances on p, q, m, X and Y. -/
def allowance : Fin 5 → ℕ := ![2,2,6,16,24]

def Term.weight : Term → ℕ
  | lit _ | param | deform => 0
  | coord j => allowance j
  | plus a b | minus a b => max a.weight b.weight
  | times a b => a.weight + b.weight

theorem model_weight : model.weight = 48 := by decide +kernel

theorem value_degree {R : Type*} [CommRing R]
    (v h : R) (f : Fin 5 → Polynomial R)
    (hf : ∀ k, (f k).natDegree ≤ allowance k) (a : Term) :
    (value (C v) (C h) f a).natDegree ≤ a.weight := by
  induction a with
  | lit n =>
    rw [value, ← map_natCast (Polynomial.C : R →+* Polynomial R), natDegree_C]
    exact Nat.zero_le _
  | coord j => exact hf _
  | param | deform => simp [value, weight]
  | plus a b ia ib => exact (natDegree_add_le _ _).trans (max_le_max ia ib)
  | minus a b ia ib => exact (natDegree_sub_le _ _).trans (max_le_max ia ib)
  | times a b ia ib => exact natDegree_mul_le.trans (Nat.add_le_add ia ib)

theorem path_degree (k : Fin 5) : (path k).natDegree ≤ allowance k := by
  have hL : ∀ k, (seedTable k).length = allowance k + 1 := by decide +kernel
  have hS : ∀ j, offset j ≤ allowance (slot j) := by decide +kernel
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [path, coeff_add, coeff_add, coeff_C, ite_eq_right (by omega), add_zero, liftSeed,
    evalUPoly_coeff_eq_zero_of_le _ (by rw [List.length_map,hL]; omega), zero_add, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hk : k = slot j
  · subst k
    rw [ite_eq_left rfl, coeff_C_mul_X_pow, ite_eq_right (ne_of_gt ((hS j).trans_lt hn))]
  · rw [ite_eq_right hk, coeff_zero]

theorem path_slope : (path 2).coeff 1 = MvPolynomial.X 4 := by
  have h : (liftSeed 2).coeff 1 = (3 : System) := by
    rw [liftSeed, evalUPoly_coeff]
    rfl
  rw [path, coeff_add, coeff_add, coeff_C, ite_eq_right one_ne_zero, h, add_zero, finsetSum_coeff,
    Finset.sum_eq_single_of_mem (4 : I) (Finset.mem_univ _) ?_]
  · rw [ite_eq_left (show (2 : Fin 5) = slot 4 from rfl), coeff_C_mul_X_pow,
      ite_eq_left (show 1 = offset 4 from rfl), increment, show anchor 4 = 3 from rfl]
    simp
  · intro j _ hj
    have h4 : ∀ j, j ≠ (4 : I) → slot j = 2 → offset j ≠ 1 := by decide +kernel
    by_cases hk : 2 = slot j
    · rw [ite_eq_left hk, coeff_C_mul_X_pow, ite_eq_right (h4 _ hj hk.symm).symm]
    · rw [ite_eq_right hk, coeff_zero]

theorem path_start (k : Fin 5) (hk : k ≠ 4) :
    (path k).coeff 0 = ((seedTable k).getD 0 0).val + displacement k := by
  have h : (liftSeed k).coeff 0 = (((seedTable k).getD 0 0).val : System) := by
    rw [liftSeed, evalUPoly_coeff]
    fin_cases k <;> rfl
  rw [path, coeff_add, coeff_add, h, coeff_C_zero, finsetSum_coeff]
  have hS : ∀ j, slot j ≠ 4 → offset j ≠ 0 := by decide +kernel
  suffices (∑ j : I, (if k = slot j then C (increment j) * X^offset j
      else (0 : Polynomial System)).coeff 0) = 0 by rw [this, add_zero]
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : k = slot j
  · subst k
    rw [ite_eq_left rfl, coeff_C_mul_X_pow, ite_eq_right (hS _ hk).symm]
  · rw [ite_eq_right h, coeff_zero]

variable {R : Type*} [CommRing R]

def family (g : System →+* R) (k : Fin 5) := (path k).map g

theorem full_equation (g : System →+* R) (hg : ∀ i, g (equations i) = 0) :
    value (C (g vParam)) (C (g hParam)) (family g) model = C (20736 * g level) := by
  have h := value_map (Polynomial.mapRingHom g) (C vParam) (C hParam) path model
  change (value (C vParam) (C hParam) path model).map g =
    value ((C vParam).map g) ((C hParam).map g) (family g) model at h
  rw [map_C, map_C] at h
  rw [← h]
  have hc : (C (20736 * level)).map g = C (20736 * g level) := by simp [map_ofNat]
  rw [← hc, ← sub_eq_zero, ← Polynomial.map_sub]
  have hw : (value (C vParam) (C hParam) path model - C (20736*level)).natDegree ≤ 48 := by
    apply (natDegree_sub_le _ _).trans
    rw [natDegree_C]
    exact max_le ((value_degree _ _ _ path_degree _).trans model_weight.le) (by decide)
  ext n
  rw [coeff_map, coeff_zero]
  by_cases hn : n ≤ 48
  · exact hg ⟨n, by omega⟩
  · rw [natDegree_le_iff_coeff_eq_zero.mp hw n (by omega), map_zero]

theorem slope_unit (g : System →+* R) (hg : IsUnit (g (MvPolynomial.X 4))) :
    IsUnit ((family g 2).coeff 1) := by
  rw [family, coeff_map, path_slope]
  exact hg

/-- The finite separable field quotient can be used over any field containing
the integral parameter ring. This includes its fraction field. -/
theorem open_lift {F : Type*} [Field F] [Algebra Base F]
    (hinj : Function.Injective (algebraMap Base F)) :
    ∃ J : Ideal (OpenSquareGeneric F equations 4), J.IsMaximal ∧
      Module.Finite F ((OpenSquareGeneric F equations 4) ⧸ J) ∧
      Algebra.IsSeparable F ((OpenSquareGeneric F equations 4) ⧸ J) ∧
      (∀ i, MvPolynomial.aeval (openGenericCoordinates equations 4 J) (equations i) = 0) ∧
      IsUnit (Matrix.det (fun i j => MvPolynomial.aeval
        (openGenericCoordinates equations 4 J) (MvPolynomial.pderiv i (equations j)))) ∧
      IsUnit (openGenericCoordinates equations 4 J 4) := by
  let : Algebra Base K := baseTest.toAlgebra
  have h4 : IsUnit (seed 4) := isUnit_iff_ne_zero.mpr (by decide)
  exact openSquare_exists_fieldFactor equations seed test_equations test_jacobian 4 h4 hinj

end CycleWeierstrass

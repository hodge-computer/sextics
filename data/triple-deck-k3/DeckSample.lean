import Proposal.DeckPresent

/-!
# A rational point of the six-factor family and its tangent

The three products sum to a weighted Fermat polynomial. The derivative in
the parameter direction vanishes, while the Jacobian with that direction
in its last column has a surviving reduced monomial.
-/

set_option autoImplicit false

namespace Deck.Sample
open MvPolynomial Deck.Shape Deck.Grading Deck.Normal DoubleOctic.Directions
  KoszulTrace.KoszulMatrix
noncomputable section

def Y : Fin 6 → Poly ℚ :=
  let x := X (0 : Fin 5)
  let y := X (1 : Fin 5)
  let a := X (2 : Fin 5)
  let U := X (3 : Fin 5)
  let V := X (4 : Fin 5)
  ![2*a^2+2*x*y, 2*a^4-2*x*y*a^2+2*x^2*y^2,
    2*U*V+2*x^3+y^3, 2*U*V-2*x^3-y^3, 2*U^2+2*V^2, 2*U^2-4*V^2]

def Z : Fin 6 → Poly ℚ :=
  let U := X (3 : Fin 5)
  let V := X (4 : Fin 5)
  ![0, 0, 6*U*V, 6*U*V, -4*V^2, -8*V^2]

private def model {R : Type*} [CommRing R] (x y a U V : R) : Matrix (Fin 6) (Fin 6) R :=
  !![2*y, 2*x, 4*a, 0, 0, 0;
     -2*a^2*y+4*x*y^2, -2*a^2*x+4*x^2*y, 8*a^3-4*a*x*y, 0, 0, 0;
     6*x^2, 3*y^2, 0, 2*V, 2*U, 6*U*V;
     -6*x^2, -3*y^2, 0, 2*V, 2*U, 6*U*V;
     0, 0, 0, 4*U, 4*V, -4*V^2;
     0, 0, 0, 4*U, -8*V, -8*V^2]

private theorem model_det {R : Type*} [CommRing R] (x y a U V : R) :
    (model x y a U V).det =
      18432*a*V^2*(x*y-a^2)*(2*U^2+V^2)*(2*x^3-y^3) := by
  let M := model x y a U V
  let A := !![2*y, 2*x, 4*a;
    -2*a^2*y+4*x*y^2, -2*a^2*x+4*x^2*y, 8*a^3-4*a*x*y;
    12*x^2, 6*y^2, 0]
  let B := !![-6*x^2, -3*y^2, 0; 0, 0, 0; 0, 0, 0]
  let E := !![2*V, 2*U, 6*U*V; 4*U, 4*V, -4*V^2; 4*U, -8*V, -8*V^2]
  let e : (Fin 3 ⊕ Fin 3) ≃ Fin 6 := finSumFinEquiv
  have h : M.updateRow 2 (M 2 + (-1 : R) • M 3) =
      Matrix.reindex e e (Matrix.fromBlocks A 0 B E) := by
    ext i j
    fin_cases i <;> fin_cases j <;> try rfl
    · change 6*x^2 + (-1)*(-6*x^2) = 12*x^2
      ring
    · change 3*y^2 + (-1)*(-3*y^2) = 6*y^2
      ring
    all_goals exact (show ∀ b : R, b + (-1)*b = 0 from fun b => by ring) _
  change M.det = _
  rw [← Matrix.det_updateRow_add_smul_self M (show (2 : Fin 6) ≠ 3 by decide) (-1 : R),
    h, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]
  simp [A, E, Matrix.det_fin_three]
  ring

private theorem dNat (i : Fin 5) (n : ℕ) [n.AtLeastTwo] :
    partialD ℚ i (ofNat(n) : Poly ℚ) = 0 :=
  (partialD ℚ i).map_natCast n

private theorem jacobian_eq :
    jacobian Y Z = model (X 0) (X 1) (X 2) (X 3) (X 4) := by
  apply Matrix.ext
  intro i j
  cases j using Fin.lastCases
  · rw [jacobian, Matrix.of_apply, Fin.lastCases_last]
    fin_cases i <;> simp [Z, model]
  · rename_i j
    rw [jacobian, Matrix.of_apply, Fin.lastCases_castSucc]
    fin_cases i <;> fin_cases j <;>
      simp [Y, model, dNat, Derivation.leibniz, nsmul_eq_mul]
    all_goals ring

private theorem leading_term :
    (C (-73728 : ℚ) * X (0 : Fin 5)^3 * X 2^3 * X 3^2 * X 4^2).coeff mark = -73728 := by
  rw [C_mul_X_pow_eq_monomial, ← monomial_add_single, ← monomial_add_single,
    ← monomial_add_single, coeff_monomial]
  apply ite_eq_left
  ext i
  fin_cases i <;> simp [mark]

theorem value : (jacobian Y Z).det.coeff mark = -73728 := by
  rw [jacobian_eq, model_det]
  let x : Poly ℚ := X 0
  let y : Poly ℚ := X 1
  let a : Poly ℚ := X 2
  let U : Poly ℚ := X 3
  let V : Poly ℚ := X 4
  let B := 18432*a*V^2*(2*U^2+V^2)*(x*(2*x^3-y^3)+a^2*y^2)
  let D := -36864*a^3*x^3
  have split : 18432*a*V^2*(x*y-a^2)*(2*U^2+V^2)*(2*x^3-y^3) =
      C (-73728 : ℚ)*x^3*a^3*U^2*V^2 + B*y + D*V^4 := by
    simp only [B, D, map_neg, map_ofNat]
    ring
  have hy : (B*y).coeff mark = 0 := by
    simp [y, coeff_mul_X', mark]
  have hv : (D*V^4).coeff mark = 0 := by
    simp [V, X_pow_eq_monomial, coeff_mul_monomial', Finsupp.single_le_iff, mark]
  rw [split, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, Finsupp.add_apply, hy, hv, add_zero, add_zero]
  exact leading_term

theorem detected : (jacobian Y Z).det.coeff mark ≠ 0 := by
  norm_num [value]

theorem stationary : polar Y Z = 0 := by
  simp [polar, Y, Z]
  ring

theorem base_ne : Y 0 ≠ 0 := by
  intro h
  have e := congrArg (MvPolynomial.eval (fun _ => (1 : ℚ))) h
  norm_num [Y] at e

theorem mixed_ne : partialD ℚ 3 (partialD ℚ 4 (Y 2)) ≠ 0 := by
  norm_num [Y, dNat, Derivation.leibniz, nsmul_eq_mul]

theorem quadratic : qform Y =
    4*X 2^6 + 4*X 3^4 - 8*X 4^4 - 4*X 0^6 - X 1^6 := by
  simp [qform, Y]
  ring

theorem diagonal (i : Fin 5) :
    ∃ c : ℚ, c ≠ 0 ∧ partialD ℚ i (qform Y) = C c * X i ^ cap i := by
  refine ⟨![-24, -6, 24, 16, -32] i, ?_, ?_⟩
  · fin_cases i <;> norm_num
  · rw [quadratic]
    fin_cases i <;> norm_num [cap, dNat, Derivation.leibniz, nsmul_eq_mul]
    all_goals rw [map_ofNat]
    all_goals ring

private theorem pureNat (n : ℕ) [n.AtLeastTwo] : Pure 0 (ofNat(n) : Poly ℚ) := by
  simpa only [map_ofNat] using pure_C (ofNat(n) : ℚ)

theorem shapeY : Shaped Y := by
  intro i
  fin_cases i <;> simp [Y, column]
  all_goals repeat' first | apply Pure.add | apply Pure.sub
  all_goals apply Pure.regrade
  all_goals repeat' first | apply Pure.pow | apply Pure.mul | apply pure_X | apply pureNat
  all_goals simp [varWt, wt]
  all_goals decide

theorem shapeZ : Shaped Z := by
  intro i
  fin_cases i <;> simp [Z, column]
  all_goals repeat' first | apply pure_zero | apply Pure.neg
  all_goals apply Pure.regrade
  all_goals repeat' first | apply Pure.pow | apply Pure.mul | apply pure_X | apply pureNat
  all_goals simp [varWt, wt]
  all_goals decide

end
end Deck.Sample

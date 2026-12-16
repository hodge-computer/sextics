import HodgeComputer.Constructions.DoubleOctic.Restriction
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MonoidAlgebra.Lift

/-!
# Coefficient matrices in a polynomial representation

Replace coefficients by their multiplication matrices and variables by
central elements. The derivative of a coefficient matrix can carry a
commutator correction. It then obeys the same rule on all polynomials.
Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Block

open MvPolynomial Matrix DoubleOctic.CliffordMatrix
noncomputable section

variable {K L S σ : Type*} [CommRing K] [CommRing L] [CommRing S]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

def power (i : MvPolynomial σ K →+* S) : Multiplicative (σ →₀ ℕ) →* S where
  toFun a := i (monomial a.toAdd 1)
  map_one' := by
    change i (monomial 0 1) = 1
    rw [monomial_zero', map_one, map_one]
  map_mul' a b := by
    change i (monomial (a.toAdd + b.toAdd) 1) = _
    rw [← map_mul, monomial_mul_monomial, mul_one]

/-- Evaluation with central variables and commuting matrix coefficients. -/
def rep (i : MvPolynomial σ K →+* S) (φ : L →+* Matrix ι ι S) :
    MvPolynomial σ L →+* Matrix ι ι S :=
  AddMonoidAlgebra.liftNCRingHom φ
    ((algebraMap S (Matrix ι ι S)).toMonoidHom.comp (power i))
    (fun c a => (Algebra.commutes (power i a) (φ c)).symm)

variable (i : MvPolynomial σ K →+* S) (φ : L →+* Matrix ι ι S)

theorem rep_monomial (a : σ →₀ ℕ) (c : L) :
    rep i φ (monomial a c) = i (monomial a 1) • φ c := by
  refine (AddMonoidAlgebra.liftNCRingHom_single φ
    ((algebraMap S (Matrix ι ι S)).toMonoidHom.comp (power i))
    (fun c a => (Algebra.commutes (power i a) (φ c)).symm) a c).trans ?_
  change φ c * algebraMap S _ (i (monomial a 1)) = _
  rw [← Algebra.commutes (i (monomial a 1)), ← Algebra.smul_def]

@[simp] theorem rep_C (c : L) : rep i φ (C c) = φ c := by
  change rep i φ (monomial 0 c) = _
  rw [rep_monomial, monomial_zero', map_one, map_one, one_smul]

@[simp] theorem rep_X (s : σ) : rep i φ (X s) = i (X s) • (1 : Matrix ι ι S) := by
  change rep i φ (monomial (Finsupp.single s 1) 1) = _
  rw [rep_monomial, map_one φ]
  rfl

theorem rep_base [Algebra K L]
    (h : ∀ c, φ (algebraMap K L c) = i (C c) • (1 : Matrix ι ι S))
    (p : MvPolynomial σ K) :
    rep i φ (MvPolynomial.map (algebraMap K L) p) = i p • (1 : Matrix ι ι S) := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [map_C, rep_C, h]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, add_smul]
  | mul_X p s hp => rw [map_mul, map_mul, hp, map_X, rep_X, map_mul, Matrix.smul_mul,
      Matrix.one_mul, mul_smul]

omit [DecidableEq ι] in
/-- The corrected derivative is additive. -/
private theorem adjust_add (d : Derivation ℤ S S) (A B U : Matrix ι ι S) :
    adjust (A+B) ((A+B).map d) U =
      adjust A (A.map d) U + adjust B (B.map d) U := by
  rw [Matrix.map_add _ (map_add _)]
  simp only [adjust, Matrix.mul_add, Matrix.add_mul]
  abel

omit [DecidableEq ι] in
/-- The corrected derivative still obeys the product rule. -/
private theorem adjust_mul (d : Derivation ℤ S S) (A B U : Matrix ι ι S) :
    adjust (A*B) ((A*B).map d) U =
      adjust A (A.map d) U * B + A * adjust B (B.map d) U := by
  rw [matrix_leibniz]
  simp only [adjust, Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_assoc]
  abel

theorem lift_rule (δ : Derivation ℤ (MvPolynomial σ L) (MvPolynomial σ L))
    (d : Derivation ℤ S S) (U : Matrix ι ι S)
    (hC : ∀ c, rep i φ (δ (C c)) = adjust (φ c) ((φ c).map d) U)
    (hX : ∀ s, rep i φ (δ (X s)) = d (i (X s)) • (1 : Matrix ι ι S))
    (p : MvPolynomial σ L) :
    rep i φ (δ p) = adjust (rep i φ p) ((rep i φ p).map d) U := by
  have hx (s : σ) :
      rep i φ (δ (X s)) = adjust (rep i φ (X s)) ((rep i φ (X s)).map d) U := by
    rw [hX, rep_X, adjust, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, sub_self, add_zero]
    ext a b
    by_cases hab : a = b <;> simp [hab]
  induction p using MvPolynomial.induction_on with
  | C c => rw [rep_C, hC]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, adjust_add]
  | mul_X p s hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (X s), add_comm,
      map_add, map_mul, map_mul, hp, hx, map_mul, adjust_mul]

end
end DoubleOctic.Block

import Proposal.KleinRadix
import Mathlib.RingTheory.Derivation.Basic

/-!
# Homogeneity and directional derivatives for the chart checks

Track ordinary degree separately from h. For a homogeneous expression,
the five-variable check on the open set z₅ = 1 applies after rescaling.
Prepared with OpenAI Codex.
-/

namespace KleinTangent

open KleinRadix PolynomialEncoding.SignedExpressions

/-- Restrict to expressions in which every addition is homogeneous. -/
def grade : E → Option ℕ
  | .var 0 | .num _ | .intCast _ | .natCast _ => some 0
  | .var (_+1) => some 1
  | .neg a => grade a
  | .add a b | .sub a b => if grade a = grade b then grade a else none
  | .mul a b => return (← grade a) + (← grade b)
  | .pow a n => return (← grade a) * n

variable {K : Type*} [CommRing K]

def scaled (t : K) (v : ℕ → K) : ℕ → K
  | 0 => v 0
  | i+1 => t * v (i+1)

theorem scale (t : K) (v : ℕ → K) {e : E} {d : ℕ} (he : grade e = some d) :
    ringEval (scaled t v) e = t^d * ringEval v e := by
  induction e generalizing d with
  | var i => cases i <;> simp [grade] at he <;> simp [ringEval, scaled, ← he]
  | num | natCast | intCast => simp [grade] at he; simp [ringEval, ← he]
  | neg a ih => rw [ringEval, ringEval, ih he, mul_neg]
  | add a b ha hb | sub a b ha hb =>
    rw [grade] at he
    split at he
    · next h => rw [ringEval, ringEval, ha he, hb (h ▸ he)]; ring
    · cases he
  | mul a b ha hb =>
    rw [grade] at he
    cases h₁ : grade a with
    | none => simp [h₁] at he
    | some i =>
      cases h₂ : grade b with
      | none => simp [h₁,h₂] at he
      | some j =>
        simp [h₁,h₂] at he
        rw [ringEval, ringEval, ha h₁, hb h₂, ← he, pow_add]
        ring
  | pow a n ha =>
    rw [grade] at he
    cases h₁ : grade a with
    | none => simp [h₁] at he
    | some i =>
      simp [h₁] at he
      rw [ringEval, ringEval, ha h₁, ← he, pow_mul, mul_pow]

theorem zero {K : Type*} [Field K] (v : ℕ → K)
    (hh : v 0 ^ 3 + v 0 ^ 2 - 2 * v 0 - 1 = 0) (hu : v 1 ≠ 0)
    (d b : ℕ) (hb : 0 < b) {e : E} (hd : grade e = some d)
    (he : test d b (reduce e) = true) : ringEval v e = 0 := by
  let w := point (fun i => v (i+2) / v 1) (v 0)
  have hw : scaled (v 1) w = v := by
    funext i
    match i with
    | 0 => rfl
    | 1 => simp [w, point, scaled]
    | i+2 => simp [w, point, scaled, mul_div_cancel₀ _ hu]
  calc
    ringEval v e = ringEval (scaled (v 1) w) e := by rw [hw]
    _ = 0 := by rw [scale _ _ hd, test_zero _ _ hh hb he, mul_zero]

def vanishes : E → Bool
  | .natCast 0 => true
  | _ => false

def sumE (a b : E) : E :=
  if vanishes a then b else if vanishes b then a else a + b

def negE (a : E) : E := if vanishes a then 0 else -a

def product (a b : E) : E :=
  if vanishes a || vanishes b then 0 else a * b

/-- Discard terms with a literal zero derivative so that the simpler
homogeneity test continues to apply after differentiating. -/
def diff (u : ℕ → E) : E → E
  | .num _ | .intCast _ | .natCast _ => 0
  | .var i => u i
  | .neg a => negE (diff u a)
  | .add a b => sumE (diff u a) (diff u b)
  | .sub a b => sumE (diff u a) (negE (diff u b))
  | .mul a b => sumE (product (diff u a) b) (product a (diff u b))
  | .pow a n => product (product (.natCast n) (a ^ (n-1))) (diff u a)

variable (v : ℕ → K)

theorem vanishes_zero {a : E} (h : vanishes a = true) : ringEval v a = 0 := by
  unfold vanishes at h
  split at h
  · simp [ringEval]
  · cases h

theorem sum_eval (a b : E) :
    ringEval v (sumE a b) = ringEval v a + ringEval v b := by
  unfold sumE
  split
  · next h => rw [vanishes_zero v h, zero_add]
  split
  · next h => rw [vanishes_zero v h, add_zero]
  · rfl

theorem neg_eval (a : E) : ringEval v (negE a) = -ringEval v a := by
  unfold negE
  split
  · next h => rw [vanishes_zero v h]; simp [ringEval]
  · rfl

theorem product_eval (a b : E) :
    ringEval v (product a b) = ringEval v a * ringEval v b := by
  unfold product
  split
  · next h =>
      rcases Bool.or_eq_true_iff.mp h with h | h <;> rw [vanishes_zero v h] <;> simp [ringEval]
  · rfl

theorem diff_eval (D : Derivation ℤ K K) (u : ℕ → E)
    (hu : ∀ i, ringEval v (u i) = D (v i)) (e : E) :
    ringEval v (diff u e) = D (ringEval v e) := by
  induction e with
  | var i => exact hu i
  | num | natCast | intCast => simp [diff, ringEval]
  | neg a ha => rw [diff, neg_eval, ha, ringEval, map_neg]
  | add a b ha hb => rw [diff, sum_eval, ha, hb, ringEval, map_add]
  | sub a b ha hb => rw [diff, sum_eval, neg_eval, ha, hb, ringEval, map_sub, sub_eq_add_neg]
  | mul a b ha hb =>
    rw [diff, sum_eval, product_eval, product_eval, ha, hb, ringEval, Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  | pow a n ha =>
    rw [diff, product_eval, product_eval, ha, eval_pow, ringEval, ringEval,
      Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
    ring

end KleinTangent

import Proposal.KleinTangent

/-!
# A smaller positional encoding for the angular check

Interpolate in the fifth affine variable. The other four variables are
checked by positional encoding at each grid point. A separate bound on
the positive and negative coefficient sums rules out carries.
Prepared with OpenAI Codex.
-/

namespace KleinGrid

open KleinRadix KleinTangent PolynomialEncoding.SignedExpressions
open PolynomialEncoding.KroneckerCheck

def box (d : ℕ) (_ : Fin 4) := d + 1
def level (d : ℕ) (_ : Fin 1) := d

def limits (d b : ℕ) (e : E) : Bool :=
  varsInRange 5 e && (List.range 5).all (fun i => decide (exprDeg i e < d + 1)) &&
  decide (positiveMassGrid (m := 4) (level d) e (.natCast 0) < b) &&
  decide (negativeMassGrid (m := 4) (level d) e (.natCast 0) < b)

def vector (d b n i : ℕ) : ℤ := gridVal (box d) b (fun _ : Fin 1 => n) i

def bounded (d b : ℕ) (t : Triple) : Bool :=
  limits d b t.a && limits d b t.b && limits d b t.c

def checkAt (d b n : ℕ) (c : Triple) : Bool :=
  decide (ringEval (vector d b n) c.a = 0) && decide (ringEval (vector d b n) c.b = 0) &&
    decide (ringEval (vector d b n) c.c = 0)

theorem grid_check {d b : ℕ} (e : E)
    (h : ∀ n : Fin (d+1), ringEval (vector d b n.val) e = 0) :
    checkGrid (box d) (level d) b e (.natCast 0) = true := by
  rw [checkGrid, allGrid, List.all_eq_true]
  intro n hn
  rw [List.mem_range] at hn
  rw [allGrid, decide_eq_true_eq, ringEval, Nat.cast_zero]
  have hc : (Fin.cons n Fin.elim0 : Fin 1 → ℕ) = fun _ => n := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact i.elim0
  rw [hc]
  exact h ⟨n, hn⟩

variable {K : Type*} [Field K] (v : ℕ → K) {d b : ℕ}

theorem check_zero {e : E} (hb : 0 < b) (he : limits d b e = true)
    (h : ∀ n : Fin (d+1), ringEval (vector d b n.val) e = 0) :
    ringEval v e = 0 := by
  simp only [limits, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at he
  obtain ⟨⟨⟨hi, hd⟩, hp⟩, hn⟩ := he
  have heq := identity_of_grid_kronecker v (box d) (level d) b e (.natCast 0) hb hi rfl
    (fun i => hd i.val (by omega)) (fun _ => Nat.succ_pos d)
    (fun j => Nat.le_of_lt_succ (hd (4 + j.val) (by omega))) (fun _ => Nat.zero_le _)
    hp hn (grid_check e h)
  simpa only [ringEval, Nat.cast_zero] using heq

theorem on_grid (hh : v 0 ^ 3 + v 0 ^ 2 - 2 * v 0 - 1 = 0) (hu : v 1 ≠ 0)
    {e : E} (hb : 0 < b) (hd : grade e = some d) (hl : bounded d b (reduce e) = true)
    (he : ∀ n : Fin (d+1), checkAt d b n.val (reduce e) = true) : ringEval v e = 0 := by
  let w := fun i => v (i+2) / v 1
  have hw : scaled (v 1) (point w (v 0)) = v := by
    funext i
    match i with
    | 0 => rfl
    | 1 => simp [point, scaled]
    | i+2 => simp [w, point, scaled, mul_div_cancel₀ _ hu]
  simp only [checkAt, Bool.and_eq_true, decide_eq_true_eq] at he
  simp only [bounded, Bool.and_eq_true] at hl
  calc
    ringEval v e = ringEval (scaled (v 1) (point w (v 0))) e := by rw [hw]
    _ = 0 := by
      rw [scale _ _ hd, ← reduce_eval _ _ hh, eval,
        check_zero w hb hl.1.1 (fun n => (he n).1.1),
        check_zero w hb hl.1.2 (fun n => (he n).1.2),
        check_zero w hb hl.2 (fun n => (he n).2)]
      ring

end KleinGrid

import HodgeComputer.Constructions.DoubleOctic.Line

/-!
# Specialization through a pole of a rational solution

Multiply the solution by a common power of the line parameter to
make it regular. Differentiate with the twisted parameter derivative
to lower that power one step at a time. This leaves all components
regular, since the twisting polynomial is nonzero at the center.
Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Removal

open Polynomial DoubleOctic.Line DoubleOctic.Twist
noncomputable section

variable {B L : Type*} [Field B] [Field L] [Algebra B[X] L] [IsFractionRing B[X] L]
  {ι : Type*} [Fintype ι]

def Solves {E : Type*} [Field E] (D : ι → Derivation ℤ E E) (H y : E) : Prop :=
  ∃ w : ι → E, ∑ i, op H (D i) (w i) = y

variable {H y : L} {h b : B} {D : ι → Derivation ℤ B B}

theorem cancel [CharZero B] {n : ℕ} (hn : n ≠ 0)
    (hs : Solves D h (n * b)) : Solves D h b := by
  obtain ⟨w, hw⟩ := hs
  refine ⟨fun i => (n : B)⁻¹ * w i, ?_⟩
  have hd (i : ι) : D i (n : B)⁻¹ = 0 := by
    rw [Derivation.leibniz_inv, Derivation.map_natCast, smul_zero]
  simp only [op_mul, hd, zero_mul, zero_add, ← Finset.mul_sum, hw]
  exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn) _

theorem lower (n : ℕ) (H y : L) :
    op H (time B L) (s B L ^ (n+1) * y) =
      s B L ^ n * (((n+1 : ℕ) : L) * y + s B L * op H (time B L) y) := by
  rw [op_mul, Derivation.leibniz_pow, time_s, Nat.add_sub_cancel, smul_eq_mul,
    mul_one, nsmul_eq_mul, pow_succ]
  ring

/-- A commuting connection derivative lowers the vanishing order of
the right hand side. The leading value is multiplied by the old order. -/
theorem remove [CharZero B] (hH : At H h) (hh : h ≠ 0)
    (n : ℕ) (hy : At y b) (w : ι → L) (hw : ∀ i, ∃ c : B, At (w i) c)
    (he : ∑ i, op H (space B L (D i)) (w i) = s B L ^ n * y) :
    Solves D h b := by
  induction n generalizing y b w with
  | zero =>
    rw [pow_zero, one_mul] at he
    choose v hv using hw
    have hz := At.sum Finset.univ (fun i => (hv i).twisted hH hh (D i))
    rw [he] at hz
    exact ⟨v, hz.unique hy⟩
  | succ n ih =>
    let t := op H (time B L)
    have ht (i : ι) : ∃ c : B, At (t (w i)) c := by
      obtain ⟨c, hc⟩ := hw i
      exact hc.twisted_time hH hh
    have hc (i : ι) :
        t (op H (space B L (D i)) (w i)) = op H (space B L (D i)) (t (w i)) :=
      DoubleOctic.Twist.commute H _ _ (DoubleOctic.Line.commute B L (D i)) _
    have hp := congrArg t he
    rw [map_sum] at hp
    simp_rw [hc] at hp
    rw [show t (s B L ^ (n+1) * y) = _ from lower (B := B) n H y] at hp
    obtain ⟨c, hd⟩ := hy.twisted_time hH hh
    have hy' := ((At.nat (L := L) (B := B) (n+1)).mul hy).add ((at_s B L).mul hd)
    rw [zero_mul, add_zero] at hy'
    exact cancel (Nat.succ_ne_zero n) (ih hy' _ ht hp)

/-- A solution over the rational line specializes at any regular
right hand side, even when its components themselves have poles. -/
theorem specialize [CharZero B] (hH : At H h) (hh : h ≠ 0) (hy : At y b)
    (hs : Solves (fun i => space B L (D i)) H y) : Solves D h b := by
  obtain ⟨w, hw⟩ := hs
  obtain ⟨n, hn⟩ := regularize (B := B) w
  refine remove hH hh n hy _ hn ?_
  have hd (i : ι) : space B L (D i) (s B L ^ n) = 0 := by
    rw [Derivation.leibniz_pow, space_s, smul_zero, smul_zero]
  simp only [op_mul, hd, zero_mul, zero_add, ← Finset.mul_sum, hw]

end
end DoubleOctic.Removal

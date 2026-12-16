import HodgeComputer.Constructions.DoubleOctic.GoodPrime

/-!
# The modular iterate acts by an exponent shift

View one entry of a specialized symbol as a function of its polynomial
coefficient and exponent. Pullback along differentiation and pullback
along translation commute. In characteristic p the p-th power of
their difference is the difference of their p-th powers.
Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Iterate

open MvPolynomial DoubleOctic.OddFrame DoubleOctic.Grading DoubleOctic.Kernel DoubleOctic.Jets DoubleOctic.GoodPrime
  DoubleOctic.Labels DoubleOctic.Slice

noncomputable section

variable (p : ℕ) [Fact p.Prime]

abbrev Functions := Params → Exp → ZMod p

def diff (e : Label (8, 0)) : Module.End (ZMod p) (Functions p) where
  toFun g f a := g (pderiv (Sum.inl e : Base) f) a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def shift (e : Label (8, 0)) : Module.End (ZMod p) (Functions p) where
  toFun g f a := g f (a + e.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def entry (b : Frame) : Functions p :=
  fun f a => (atF f : ZMod p) * (hit a b : ZMod p)

theorem commute (e : Label (8, 0)) :
    (diff p e - shift p e) ^ p = diff p e ^ p - shift p e ^ p := by
  let R := Module.End (ZMod p) (Functions p)
  have : CharP R p := charP_of_injective_ringHom (algebraMap (ZMod p) R).injective p
  exact sub_pow_char_of_commute p (show Commute (diff p e) (shift p e) from rfl)

theorem diff_pow (e : Label (8, 0)) (g : Functions p) (n : ℕ) (f : Params) (a : Exp) :
    (diff p e ^ n) g f a = g ((pderiv (Sum.inl e : Base))^[n] f) a := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact ih (pderiv (Sum.inl e : Base) f)

theorem shift_pow (e : Label (8, 0)) (g : Functions p) (n : ℕ) (f : Params) (a : Exp) :
    (shift p e ^ n) g f a = g f (a + n • e.val) := by
  induction n generalizing a with
  | zero => rw [zero_smul, add_zero]; rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, succ_nsmul', ← add_assoc]
    exact ih _

variable {p}

/-- This calculation never casts a sum with an uncontrolled denominator. -/
theorem compute (e : Label (8, 0)) (n : ℕ) {f : Params} (hf : Allowed p f)
    (a : Exp) (b : Frame) :
    let c := moment (List.replicate n (Sum.inl e)) a f b
    Good p c ∧ (c : ZMod p) = ((diff p e - shift p e) ^ n) (entry p b) f a := by
  induction n generalizing f a with
  | zero =>
    have hg := hit_good (p := p) a b
    exact ⟨hf.value.mul hg, Rat.cast_mul_of_ne_zero hf.value hg⟩
  | succ n ih =>
    obtain ⟨hd, hd'⟩ := ih (hf.partial (Sum.inl e)) a
    obtain ⟨ht, ht'⟩ := ih hf (a + e.val)
    dsimp only [List.replicate_succ, moment, Pi.sub_apply]
    refine ⟨hd.sub ht, ?_⟩
    rw [Rat.cast_sub_of_ne_zero hd ht, hd', ht', pow_succ', mul_apply_eq_comp]
    rfl

theorem iterate (e : Label (8, 0)) {f : Params} (hf : Allowed p f)
    (hd : f.totalDegree < p) (a : Exp) (b : Frame) :
    let c := moment (List.replicate p (Sum.inl e)) a f b
    Good p c ∧ (c : ZMod p) = -((atF f : ZMod p) * (hit (a + p • e.val) b : ZMod p)) := by
  obtain ⟨hh, he⟩ := compute e p hf a b
  refine ⟨hh, ?_⟩
  rw [he, commute, LinearMap.sub_apply, Pi.sub_apply, Pi.sub_apply, diff_pow,
    shift_pow, exhausted (Sum.inl e : Base) _ hd, entry, map_zero, Rat.cast_zero, zero_mul, zero_sub]
  rfl

end
end DoubleOctic.Iterate

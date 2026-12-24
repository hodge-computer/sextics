import Proposal.PfCartEight
import Mathlib.Tactic.ReduceModChar

/-!
# Closed one-forms in characteristic seven

For commuting derivations whose seventh powers vanish, the components
of a closed one-form are exact when their own sixth derivatives vanish
and dual coordinates exist.

Adapted from the corresponding PowerClosed module of short-power-five.
Prepared with OpenAI Codex assistance.
-/

namespace Power.Closed
noncomputable section

variable {R : Type*} [CommRing R] [CharP R 7]

theorem seventh (d : Derivation ℤ R R) (x : R) : d (x^7) = 0 := by
  simp only [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, CharP.cast_eq_zero R 7,
    zero_mul]

theorem cartier_one (d : Derivation ℤ R R) (hn : ∀ x, (d^[7]) x = 0) (x : R) :
    (d^[6]) (x^6 * d x) = -(d x)^7 := by
  have h : d (d (d (d (d (d (d x)))))) = 0 := hn _
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, Derivation.leibniz,
    Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, map_add, Derivation.map_natCast,
    Nat.reduceSub, h, mul_zero, add_zero, zero_add]
  grind only

def integral (d : Derivation ℤ R R) (x f : R) : R :=
  x*f + ((3:ℕ):R)*x^2*d f + ((6:ℕ):R)*x^3*d (d f) + ((2:ℕ):R)*x^4*d (d (d f)) +
    x^5*d (d (d (d f))) + x^6*d (d (d (d (d f))))

theorem derivative_integral (d : Derivation ℤ R R) {x f : R}
    (hx : d x = 1) (hf : (d^[6]) f = 0) : d (integral d x f) = f := by
  have h : d (d (d (d (d (d f))))) = 0 := hf
  simp only [integral, map_add, Derivation.leibniz, smul_eq_mul, Derivation.leibniz_pow,
    hx, h, nsmul_eq_mul, Nat.reduceSub, Derivation.map_natCast]
  grind only

theorem derivative_sixth (d : Derivation ℤ R R) {x : R} (hx : d x = 1) {c : R} (hc : d c = 0) :
    (d^[6]) (x^6 * c) = -c := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, Derivation.leibniz,
    Derivation.leibniz_pow, hc, smul_eq_mul, nsmul_eq_mul, Derivation.map_natCast,
    Nat.reduceSub, hx, Derivation.map_one_eq_zero, mul_zero, add_zero, zero_add]
  grind only

omit [CharP R 7] in
theorem primitive_preserves (d e : Derivation ℤ R R) (h : Function.Commute d e)
    {x f : R} (hx : e x = 0) (hf : e f = 0) : e (integral d x f) = 0 := by
  simp only [integral, map_add, Derivation.leibniz, smul_eq_mul, Derivation.leibniz_pow,
    hx, h.symm _, hf, map_zero, smul_zero, mul_zero, add_zero, Derivation.map_natCast]

def iter (d : Derivation ℤ R R) (n : ℕ) : R →+ R :=
  ((d.toLinearMap : Module.End ℤ R)^n).toAddMonoidHom

omit [CharP R 7] in
theorem iter_apply (d : Derivation ℤ R R) (n : ℕ) (x : R) :
    iter d n x = (d^[n]) x := pow_apply_eq_iterate (d.toLinearMap : Module.End ℤ R) _ _

section Directions
variable {ι : Type*} [DecidableEq ι] (D : ι → Derivation ℤ R R) (X : ι → R)
  (hc : ∀ i j, Function.Commute (D i) (D j)) (hn : ∀ i x, ((D i)^[7]) x = 0)
  (hX : ∀ i j, D i (X j) = if j = i then 1 else 0)

include hc hn hX in
theorem primitive (s : Finset ι) (f : ι → R)
    (hf : ∀ i j, D i (f j) = D j (f i))
    (hz : ∀ i, ((D i)^[6]) (f i) = 0) :
    ∃ g : R, ∀ i ∈ s, D i g = f i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun i h => (Finset.notMem_empty i h).elim⟩
  | @insert a s ha ih =>
    obtain ⟨g, hg⟩ := ih
    have h0 : ((D a)^[6]) (f a - D a g) = 0 := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, map_sub,
        show D a (D a (D a (D a (D a (D a (f a)))))) = 0 from hz a,
        show D a (D a (D a (D a (D a (D a (D a g)))))) = 0 from hn a g, sub_zero]
    refine ⟨g + integral (D a) (X a) (f a - D a g), fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [map_add, derivative_integral _ (by simp [hX]) h0, add_sub_cancel]
    · have hi' : a ≠ i := fun e => ha (e.symm ▸ hi)
      rw [map_add, primitive_preserves _ _ (hc a i) (by simp [hX, hi'])
        (by rw [map_sub, hc i a g, hg i hi, hf, sub_self]), add_zero, hg i hi]

include hc hn hX in
theorem row [Fintype ι] (y : R) : ∃ p, ∀ i, y^6 * D i y = (D i y)^7 * X i^6 + D i p := by
  let f (i : ι) := y^6 * D i y - X i^6 * (D i y)^7
  have hz (i : ι) : ((D i)^[6]) (f i) = 0 := by
    have hs := derivative_sixth (D i) (x := X i) (by simp [hX]) (seventh (D i) (D i y))
    rw [show f i = y^6 * D i y - X i^6 * (D i y)^7 from rfl, ← iter_apply, map_sub, iter_apply, iter_apply, hs,
      cartier_one (D i) (hn i), sub_self]
  have hf (i j : ι) : D i (f j) = D j (f i) := by
    by_cases he : j = i
    · rw [he]
    · simp only [f, map_sub, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
        hX, he, Ne.symm he, ite_false, mul_zero, smul_zero, nsmul_eq_mul]
      grind only [hc i j y]
  obtain ⟨p, hp⟩ := primitive D X hc hn hX Finset.univ f hf hz
  exact ⟨p, fun i => by rw [hp i (Finset.mem_univ i), mul_comm ((D i y)^7)]; exact (add_sub_cancel _ _).symm⟩

end Directions
end
end Power.Closed

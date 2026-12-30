import HodgeComputer.Constructions.EllipticPoints.Invert
import HodgeComputer.Constructions.EllipticPoints.FieldBounds
import HodgeComputer.Constructions.EllipticPoints.EvenAverage
import HodgeComputer.Constructions.EllipticPoints.Allowed

/-!
# Localizing the averaged primitive

Outside the image of the prescribed parameter values, (25) separates
every denominator root from the fibre of x. A root of P is excluded as
well, since P(r) = s² is nonzero. Thus the extra term N(t)/z⁶ introduces
no poles over any finite x.
-/

noncomputable section
namespace EllipticPoints

open Polynomial MarkingTrace
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
  {A B C D r α s g : K}

local notation "ι" => algebraMap K Ω

private theorem marked_fibre_identity (m : Marking A B C D r α s g)
    (t z : Ω) (hz : z ≠ 0) (he : z^6 = P (ι A) (ι B) (ι C) (ι D) t)
    (φ : RatFunc K →+* Ω) (hc : ∀ c, φ (RatFunc.C c) = ι c)
    (hx : φ RatFunc.X = xCoord (ι r) (ι α) t z) :
    φ (RatFunc.C A) * (t - φ (RatFunc.C r))^3 +
      (φ RatFunc.X)^3 * P (φ (RatFunc.C A)) (φ (RatFunc.C B))
        (φ (RatFunc.C C)) (φ (RatFunc.C D)) t = 0 := by
  simp only [hc, hx, ← he, xCoord]
  rw [show ι A = (ι α)^3 by rw [← map_pow, m.cube]]
  field_simp
  ring

private theorem away_from_branch (m : Marking A B C D r α s g)
    (a b : K) (hb : (FieldBounds.pencil A B C D).eval b = 0) :
    A*(b-r)^3 + a^3 * P A B C D b ≠ 0 := by
  have h : P A B C D b = 0 := by
    simpa only [FieldBounds.pencil, eval_add, eval_mul, eval_C, eval_X, eval_pow, P] using hb
  have hbr : b ≠ r := by
    rintro rfl
    exact pow_ne_zero 2 m.unit (m.sq.trans h)
  rw [h, mul_zero, add_zero]
  exact mul_ne_zero m.top (pow_ne_zero 3 (sub_ne_zero.mpr hbr))

/-- Regularity over the local x-ring away from the allowed finite images.
The result applies to arbitrary multiplicities of the denominator roots. -/
theorem generated_supported [IsAlgClosed K] (m : Marking A B C D r α s g)
    (t z : Ω) (hz : z ≠ 0) (he : z^6 = P (ι A) (ι B) (ι C) (ι D) t)
    (φ : RatFunc K →+* Ω) (hc : ∀ c, φ (RatFunc.C c) = ι c)
    (hx : φ RatFunc.X = xCoord (ι r) (ι α) t z)
    (a : K) (S : K[X]) (n : ℕ) (ha : ¬ Allowed A B C D r S n a)
    (w : Ω) (hw : EvenAverage.Supported S n t w) (N : K[X]) :
    w + aeval t N / z^6 ∈ generated φ a t := by
  have hf := marked_fibre_identity m t z hz he φ hc hx
  have hi : φ.comp RatFunc.C = ι := RingHom.ext hc
  have hev (p : K[X]) : aeval t p ∈ generated φ a t := by
    rw [aeval_def, ← hi]
    exact generated_eval φ a t p
  obtain ⟨p, q, rfl, hq⟩ := hw
  rw [div_eq_mul_inv, div_eq_mul_inv]
  refine add_mem (mul_mem (hev p) ?_) (mul_mem (hev N) ?_)
  · rw [aeval_def, ← hi]
    exact generated_inv_eval φ a t A B C D r hf q fun b hb e ↦ ha ⟨b, hq b hb, e⟩
  · rw [he, ← FieldBounds.pencil_eval, aeval_def, ← hi]
    exact generated_inv_eval φ a t A B C D r hf _ (away_from_branch m a)

end EllipticPoints

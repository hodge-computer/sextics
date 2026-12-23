import HodgeComputer.Constructions.EllipticPoints.Moments
import HodgeComputer.Constructions.EllipticPoints.Span

/-!
# Weighted trace preserves regularity away from the two-torsion

Work in the chart of (11) with a³ + 1 nonzero. The local algebra generated
by t is spanned by 1, t, t². The normalized traces after division by the
Jacobian are regular on each of these three generators. This permits
ramification of the cubic over the chosen elliptic point.
-/

noncomputable section
namespace EllipticPoints.MarkingTrace

open Elliptic
open RatFunc (X C)

variable {K Ω : Type} [Field K] [Field Ω] [CharZero K]

private def correction (α g : K) : RatFunc K :=
  C (2*g/α^4) * X^3 * (X^3 + 1)⁻¹

omit [CharZero K] in
private theorem correction_regular (α g a : K) (ha : a^3 + 1 ≠ 0) :
    correction α g ∈ regularAt a := by
  have h : ((X : RatFunc K)^3 + 1)⁻¹ ∈ regularAt a := by
    have hp : ((Polynomial.X : Polynomial K)^3 + 1).eval a ≠ 0 := by
      rw [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_X]
      exact ha
    have he := regular_inv a _ hp
    rw [map_add, map_pow, RatFunc.algebraMap_X, map_one] at he
    exact he
  exact mul_mem (mul_mem (regular_C _ _) (pow_mem (regular_X _) _)) h

private theorem correction_image (α g : K) :
    algebraMap (RatFunc K) (Elliptic K) (correction α g) =
      2 * scalar g * x^3 / (scalar α^4 * (x^3 + 1)) := by
  have hx : algebraMap (RatFunc K) (Elliptic K) X = x := rfl
  simp only [correction, scalar, map_mul, map_ofNat, map_pow, map_add, map_one,
    map_inv₀, hx, div_eq_mul_inv, mul_inv]
  ring

variable [Algebra K Ω] {A B c D r α s g : K}
    (h : Marking A B c D r α s g) (t z : Ω) (hz : z ≠ 0) [Algebra (Elliptic K) Ω]
    (hx : algebraMap (Elliptic K) Ω x = xCoord (algebraMap K Ω r) (algebraMap K Ω α) t z)
    (hy : algebraMap (Elliptic K) Ω y =
      yCoord (algebraMap K Ω r) (algebraMap K Ω s) (algebraMap K Ω g) t z)
    (hc : ∀ a, algebraMap (Elliptic K) Ω (scalar a) = algebraMap K Ω a)
    [Algebra.IsAlgebraic (Elliptic K) Ω]

include h hz hx hy hc

private theorem Marking.weighted (p q u : RatFunc K) :
    let i := algebraMap K Ω
    let e := algebraMap (RatFunc K) (Elliptic K)
    let φ := (algebraMap (Elliptic K) Ω).comp e
    let J := jac (i r) (i α) (i s) (i g) t
    Algebra.normalizedTrace (Elliptic K) Ω ((φ p + φ q*t + φ u*t^2) / J) =
      e (p * C (-2/(α*s)) + q * C (-2*r/(α*s)) +
        u * (C (-2*r^2/(α*s)) + correction α g)) := by
  let i := algebraMap K Ω
  let J := jac (i r) (i α) (i s) (i g) t
  let e := algebraMap (RatFunc K) (Elliptic K)
  let φ := (algebraMap (Elliptic K) Ω).comp e
  let N := Algebra.normalizedTrace (Elliptic K) Ω
  have h0 : N (1/J) = e (C (-2/(α*s))) := by
    simpa [scalar, J, N, e, i, map_ofNat] using h.normalized t z hz hx hy hc 1 0
  have h1 : N (t/J) = e (C (-2*r/(α*s))) := by
    simpa [scalar, J, N, e, i, map_ofNat] using h.normalized t z hz hx hy hc 0 1
  have h2 : N (t^2/J) = e (C (-2*r^2/(α*s)) + correction α g) := by
    rw [map_add, show e (correction α g) = _ from correction_image α g]
    simpa [scalar, J, N, e, i, map_ofNat] using h.second_moment t z hz hx hy hc
  have lin (b : RatFunc K) (w : Ω) : N (φ b * w) = e b * N w := by
    change N (algebraMap (Elliptic K) Ω (e b) * w) = _
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  change N ((φ p + φ q*t + φ u*t^2) / J) = _
  rw [add_div, add_div, mul_div_assoc, mul_div_assoc,
    show φ p / J = φ p * (1/J) by ring, map_add, map_add,
    lin, lin, lin, h0, h1, h2]
  simp only [e, map_add, map_mul]

/-- Weighted trace on the local cubic algebra, including ramified
fibres. At a nonbranch abscissa, its even part is regular. -/
theorem Marking.regular_trace [CharZero Ω]
    (he : z^6 = P (algebraMap K Ω A) (algebraMap K Ω B) (algebraMap K Ω c)
      (algebraMap K Ω D) t) (a : K) (ha : a^3 + 1 ≠ 0) (W : Ω)
    (hW : W ∈ generated ((algebraMap (Elliptic K) Ω).comp
      (algebraMap (RatFunc K) (Elliptic K))) a t) :
    let i := algebraMap K Ω
    (Algebra.normalizedTrace (Elliptic K) Ω (W / jac (i r) (i α) (i s) (i g) t)).re ∈
      regularAt a := by
  let φ := (algebraMap (Elliptic K) Ω).comp (algebraMap (RatFunc K) (Elliptic K))
  have hφ (b : K) : φ (C b) = algebraMap K Ω b := hc b
  have hx' : φ X = xCoord (algebraMap K Ω r) (algebraMap K Ω α) t z := hx
  have hf : φ (C A) * (t-φ (C r))^3 + φ X^3 *
      P (φ (C A)) (φ (C B)) (φ (C c)) (φ (C D)) t = 0 := by
    simp only [hφ, hx', ← he, xCoord]
    rw [← (h.extend (algebraMap K Ω)).cube]
    field_simp
    ring
  obtain ⟨u, v, w, hu, hv, hw, ht⟩ := fibre_relation φ a t A B c D r ha h.top hf
  obtain ⟨p, q, b, hp, hq, hb, hw'⟩ :=
    generated_span φ a t u v w hu hv hw ht W hW
  dsimp only
  rw [hw', h.weighted t z hz hx hy hc p q b, QuadraticAlgebra.algebraMap_re]
  exact add_mem (add_mem (mul_mem hp (regular_C _ _)) (mul_mem hq (regular_C _ _)))
    (mul_mem hb (add_mem (regular_C _ _) (correction_regular _ _ _ ha)))

end EllipticPoints.MarkingTrace

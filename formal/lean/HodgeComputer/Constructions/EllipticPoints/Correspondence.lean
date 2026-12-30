import HodgeComputer.Constructions.EllipticPoints.Pullback
import HodgeComputer.Constructions.EllipticPoints.Transport
import HodgeComputer.Constructions.EllipticPoints.Conjugates
import HodgeComputer.Constructions.EllipticPoints.Embedding
import HodgeComputer.Constructions.EllipticPoints.Tower

/-!
# Transport of absolute primitives
The new frame descends to the concrete elliptic field, so normalized
traces of primitives may be taken in that frame.
-/

noncomputable section
namespace EllipticPoints
open Elliptic MarkingTrace
variable {K Ω : Type} [Field K] [CharZero K] [Field Ω] [CharZero Ω]
  {I : Type} [Fintype I] [Algebra K Ω]
  (d : I → Derivation ℚ K K) (dt : Derivation ℚ Ω Ω) (B : I → Derivation ℚ Ω Ω)
  (dt₀ : ∀ a, dt (algebraMap K Ω a) = 0)
  (ext : ∀ i a, B i (algebraMap K Ω a) = algebraMap K Ω (d i a))
  (comm : ∀ i, Function.Commute (B i) dt)

section
variable [Algebra (Elliptic K) Ω]
local notation "j" => algebraMap (Elliptic K) Ω
local notation "V" => verticalChange dt (j x) (j y)
local notation "H" => horizontalChange dt B (algebraMap (Elliptic K) Ω x)
variable (hc : ∀ a, algebraMap (Elliptic K) Ω (scalar a) = algebraMap K Ω a)
  (hy : algebraMap (Elliptic K) Ω y ≠ 0) (hx : dt (algebraMap (Elliptic K) Ω x) ≠ 0)
include dt₀ hc hy hx

omit [Fintype I] in
private theorem vert_comm (u : Elliptic K) :
    V (j u) = j (vertical (coord K) (canonical d).x u) := by
  have he : (j y)^2 = (j x)^3 + 1 := by rw [← map_pow, equation, map_add, map_pow, map_one]
  exact along_vertical d j V (verticalChange_x dt _ _ hx)
    (verticalChange_y dt _ _ he hy hx) (fun a => by simp [hc, verticalChange, dt₀]) u

include ext

omit [Fintype I] in
private theorem hor_comm (i : I) (u : Elliptic K) :
    H i (j u) = j (horizontal (base d i) ((canonical d).bx i) u) := by
  have he : (j y)^2 = (j x)^3 + 1 := by rw [← map_pow, equation, map_add, map_pow, map_one]
  exact along_horizontal d j (H i) i (horizontalChange_x dt B _ hx i)
    (horizontalChange_y dt B _ _ he hy hx i)
    (fun a => by simp [hc, horizontalChange, dt₀, ext]) u

include comm

theorem pull_elliptic (f : K) (h : Exact d f) :
    DivExact dt B (dt (j x) / (2 * j y) * algebraMap K Ω f) := by
  have he : (j y)^2 = (j x)^3 + 1 := by rw [← map_pow, equation, map_add, map_pow, map_one]
  apply (divExact_change dt B comm _ _ he hy hx _).mp
  obtain ⟨u, s, hu⟩ := h
  refine ⟨j u, fun i => j (s i), ?_⟩
  rw [← hc]
  simp only [vert_comm d dt dt₀ hc hy hx, hor_comm d dt B dt₀ ext hc hy hx,
    ← map_sum, ← map_add]
  exact congrArg j hu

/-- Retain the horizontal components when tracing a primitive. The vertical
component absorbs the motion of x and does not enter the pole bound. -/
theorem trace_components [Algebra.IsAlgebraic (Elliptic K) Ω] (a : Ω) (f : K)
    (ht : Algebra.normalizedTrace (Elliptic K) Ω a = scalar f)
    (u : Ω) (w : I → Ω)
    (h : dt (j x) / (2 * j y) * a =
      dt u + ∑ i, B i (dt (j x) / (2 * j y) * w i)) :
    ∃ v : RatFunc K, RatFunc.C f = op (coord K) v +
      ∑ i, base d i (Algebra.normalizedTrace (Elliptic K) Ω (w i)).re := by
  let : Algebra.IsIntegral (Elliptic K) Ω := Algebra.IsAlgebraic.isIntegral
  have he : (j y)^2 = (j x)^3 + 1 := by rw [← map_pow, equation, map_add, map_pow, map_one]
  let U := u + ∑ i, B i (j x) / (2 * j y) * w i
  have eq : a = V U + ∑ i, H i (w i) := by
    apply mul_left_cancel₀ (div_ne_zero hx (mul_ne_zero (by norm_num : (2 : Ω) ≠ 0) hy))
    rw [elliptic_divergence dt B comm _ _ he hy hx, h, show U - _ = u from add_sub_cancel_right ..]
  let T := Algebra.normalizedTrace (Elliptic K) Ω
  have tr : scalar f = vertical (coord K) (canonical d).x (T U) +
      ∑ i, horizontal (base d i) ((canonical d).bx i) (T (w i)) := by
    rw [← ht, eq, map_add, map_sum,
      algebraicTrace_derivation _ V (vert_comm d dt dt₀ hc hy hx)]
    congr 1
    exact Finset.sum_congr rfl fun i _ =>
      algebraicTrace_derivation _ (H i) (hor_comm d dt B dt₀ ext hc hy hx i) _
  refine ⟨(T U).im, ?_⟩
  let π := QuadraticAlgebra.reₗ ((RatFunc.X : RatFunc K) ^ 3 + 1) 0
  have h' := congrArg π tr
  rw [map_add, map_sum] at h'
  exact h'

theorem trace_elliptic [Algebra.IsAlgebraic (Elliptic K) Ω] (a : Ω) (f : K)
    (ht : Algebra.normalizedTrace (Elliptic K) Ω a = scalar f)
    (h : DivExact dt B (dt (j x) / (2 * j y) * a)) : Exact d f := by
  let : Algebra.IsIntegral (Elliptic K) Ω := Algebra.IsAlgebraic.isIntegral
  have he : (j y)^2 = (j x)^3 + 1 := by rw [← map_pow, equation, map_add, map_pow, map_one]
  obtain ⟨u, s, hu⟩ := (divExact_change dt B comm _ _ he hy hx _).mpr h
  let T := Algebra.normalizedTrace (Elliptic K) Ω
  refine ⟨T u, fun i => T (s i), ?_⟩
  change scalar f = _
  rw [← ht, hu, map_add, map_sum,
    algebraicTrace_derivation _ V (vert_comm d dt dt₀ hc hy hx)]
  congr 1
  exact Finset.sum_congr rfl fun i _ =>
    algebraicTrace_derivation _ (H i) (hor_comm d dt B dt₀ ext hc hy hx i) _

end

variable [IsAlgClosed K]
include dt₀ ext comm

/-- For one marking, trace gives the forward implication. Pullback gives a
single weighted summand for the reverse implication. -/
theorem one_marking {A b c e r α s g : K} (m : Marking A b c e r α s g)
    (t z : Ω) [Algebra.IsAlgebraic (IntermediateField.adjoin K {t}) Ω]
    (ht : dt t = 1) (hz : z ≠ 0)
    (he : z^6 = P (algebraMap K Ω A) (algebraMap K Ω b)
      (algebraMap K Ω c) (algebraMap K Ω e) t) (u v : K) :
    let i := algebraMap K Ω
    let f := (u + v*r)/(α*s)
    (DivExact dt B ((i u+i v*t)/z^5) → Moving d f) ∧
    (Moving d f → DivExact dt B (jac (i r) (i α) (i s) (i g) t * i f / z^5)) := by
  let i := algebraMap K Ω
  let f := (u+v*r)/(α*s)
  let J := jac (i r) (i α) (i s) (i g) t
  obtain ⟨_, hY, hJ, ψ, hx, hy, hc⟩ :=
    m.embedding t z (transcendental_of_deriv dt dt₀ t ht) hz he
  let : Algebra (Elliptic K) Ω := ψ.toAlgebra
  have : Algebra.IsAlgebraic (Elliptic K) Ω := m.algebraic t z hz hx hy hc
  have py : ψ y ≠ 0 := hy ▸ hY
  have diff : dt (ψ x) = 2 * ψ y * J / z^5 := by
    rw [hx, hy, (m.mapHom i).jacobian t z hz he dt (dt₀ _) (dt₀ _) (dt₀ _) (dt₀ _) (dt₀ _),
      ht, mul_one]
  have px : dt (ψ x) ≠ 0 := by
    rw [diff]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) py) hJ) (pow_ne_zero _ hz)
  have ratio : dt (ψ x) / (2 * ψ y) = J / z^5 := by rw [diff]; field_simp
  have nj : J ≠ 0 := hJ
  dsimp only
  constructor
  · intro h
    apply (canonical d).necessary
    apply (ellipticExact_iff _ _ (canonical d).x (canonical d).bx _).mp
    apply trace_elliptic d dt B dt₀ ext comm hc py px
      ((↑(-1/2 : ℚ) : Ω) * ((i u + i v*t) / J)) f
    · rw [show (↑(-1/2 : ℚ) : Ω) * ((i u+i v*t)/J) =
          (-1/2 : ℚ) • ((i u+i v*t)/J) by rw [Rat.smul_def], map_rat_smul,
          m.normalized t z hz hx hy hc u v, Rat.smul_def]
      simp only [scalar, f, map_div₀, map_mul, map_add]
      norm_num
      ring
    · change DivExact dt B (dt (ψ x) / (2 * ψ y) * _)
      rw [ratio, show J/z^5 * ((↑(-1/2 : ℚ) : Ω) * ((i u+i v*t)/J)) =
        ↑(-1/2 : ℚ) * ((i u+i v*t)/z^5) by field_simp]
      exact h.rat_mul _
  · intro h
    have h' : Exact d f := (ellipticExact_iff _ _ (canonical d).x (canonical d).bx _).mpr
      ((canonical d).sufficient h)
    have H := pull_elliptic d dt B dt₀ ext comm hc py px f h'
    change DivExact dt B (dt (ψ x) / (2 * ψ y) * i f) at H
    rw [ratio, div_mul_eq_mul_div] at H
    exact H

end EllipticPoints

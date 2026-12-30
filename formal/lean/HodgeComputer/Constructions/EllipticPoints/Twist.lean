import HodgeComputer.Constructions.EllipticPoints.Criterion
import HodgeComputer.Constructions.EllipticPoints.Pencil

/-!
# Corollary 6, the elliptic equation over the quartic field

Here k is the quartic field and K can be any algebraic extension containing
the two radicals. The variables A, P and R stand for A, P(r) and R(r).
The horizontal derivatives of the unknowns in (27) keep x and y fixed.
-/

noncomputable section
namespace EllipticPoints
open Elliptic
open RatFunc (X C)
variable {I k K : Type} [Fintype I] [Field k] [CharZero k] [Field K] [CharZero K]

/-- Equation (27) over the elliptic function field. -/
def TwistedExact (d : I → Derivation ℚ k k) (a : I → k) (R : k) : Prop :=
  ∃ (H : Elliptic k) (v : I → Elliptic k),
    algebraMap (RatFunc k) (Elliptic k) (C R) =
      vertical (coord k) (canonical d).x H +
      ∑ i, (horizontal (base d i) ((canonical d).bx i) (v i) -
        algebraMap (RatFunc k) (Elliptic k) (C (a i)) * v i)

private def EvenTwist (d : I → Derivation ℚ k k) (a : I → k) (R : k) : Prop :=
  ∃ (h : RatFunc k) (v : I → RatFunc k),
    C R = op (coord k) h + ∑ i, (base d i (v i) - C (a i) * v i)

/-- The scalar zeroth-order terms preserve parity. -/
private theorem twist_parity (d : I → Derivation ℚ k k) (a : I → k) (R : k) :
    TwistedExact d a R ↔ EvenTwist d a R := by
  let π := QuadraticAlgebra.reₗ ((X : RatFunc k) ^ 3 + 1) 0
  constructor
  · rintro ⟨H, v, hv⟩
    refine ⟨H.im, fun i => (v i).re, ?_⟩
    have h := congrArg π hv
    rw [map_add, map_sum] at h
    refine h.trans (congrArg (_ + ·) (Finset.sum_congr rfl ?_))
    intro i _
    simp [π, horizontal]
  · rintro ⟨h, v, hv⟩
    refine ⟨⟨0,h⟩, fun i => ⟨v i,0⟩, ?_⟩
    rw [hv, map_add, map_sum]
    congr 1
    · ext <;> simp [vertical]
    · apply Finset.sum_congr rfl
      intro i _
      ext <;> simp [horizontal]

/-- Multiplication by ℓ transports the whole divergence. -/
private theorem conjugate_op (d : I → Derivation ℚ k k) (a : I → k)
    (l : k) (hl : ∀ i, d i l = a i * l) (h : RatFunc k) (v : I → RatFunc k) :
    C l * (op (coord k) h + ∑ i, base d i (v i)) =
      op (coord k) (C l * h) +
        ∑ i, (base d i (C l * v i) - C (a i) * (C l * v i)) := by
  rw [mul_add, Finset.mul_sum]
  congr 1
  · rw [op, op, Derivation.leibniz, (canonical d).c, smul_zero, add_zero, smul_eq_mul]
    ring
  · apply Finset.sum_congr rfl
    intro i _
    rw [Derivation.leibniz, (canonical d).bc, hl, map_mul, smul_eq_mul, smul_eq_mul]
    ring

private theorem twist_scale (d : I → Derivation ℚ k k) (a : I → k)
    (l : k) (hl : ∀ i, d i l = a i * l) (hl₀ : l ≠ 0) (R : k) :
    EvenExact (coord k) (base d) (R / l) ↔ EvenTwist d a R := by
  have hn : C l ≠ 0 := (map_ne_zero C).mpr hl₀
  constructor
  · rintro ⟨h, v, e⟩
    refine ⟨C l * h, fun i => C l * v i, ?_⟩
    rw [← conjugate_op d a l hl h v, ← e, ← map_mul, mul_div_cancel₀ _ hl₀]
  · rintro ⟨h, v, e⟩
    refine ⟨h / C l, fun i => v i / C l, ?_⟩
    apply mul_left_cancel₀ hn
    rw [← map_mul, mul_div_cancel₀ _ hl₀, conjugate_op d a l hl, e]
    simp only [mul_div_cancel₀ _ hn]

variable [Algebra k K]

omit [Fintype I] in
/-- The logarithmic derivative of the product of the two radicals. -/
theorem radical_derivative (d : Derivation ℚ k k) (D : Derivation ℚ K K)
    (hD : ∀ x, D (algebraMap k K x) = algebraMap k K (d x))
    (A P : k) (α s : K) (hα : α ^ 3 = algebraMap k K A) (hs : s ^ 2 = algebraMap k K P)
    (hα₀ : α ≠ 0) (hs₀ : s ≠ 0) :
    D (α * s) = algebraMap k K (d A / (3*A) + d P / (2*P)) * (α*s) := by
  rw [map_add, map_div₀, map_div₀, ← hD, ← hD,
    map_mul (algebraMap k K), map_mul (algebraMap k K), map_ofNat, map_ofNat,
    ← hα, ← hs, Derivation.leibniz_pow, Derivation.leibniz_pow, Derivation.leibniz]
  simp only [smul_eq_mul, nsmul_eq_mul]
  norm_num
  field_simp
  ring

variable [Algebra.IsAlgebraic k K]

/-- A twist already defined over k passes unchanged through normalized trace. -/
private theorem twist_extension (d : I → Derivation ℚ k k) (D : I → Derivation ℚ K K)
    (hD : ∀ i x, D i (algebraMap k K x) = algebraMap k K (d i x)) (a : I → k) (R : k) :
    EvenTwist D (algebraMap k K ∘ a) (algebraMap k K R) ↔ EvenTwist d a R := by
  let ι := includeRat k K
  have hC : ∀ u, ι (C u) = C (algebraMap k K u) := includeRat_C
  have hX : ι X = X := includeRat_X
  have hx (z : RatFunc k) : coord K (ι z) = ι (coord k z) :=
    liftD_map (algebraMap k K) ι 0 0 1 1 (by simp) hC hX (map_one ι) z
  have hb (i : I) (z : RatFunc k) : base D i (ι z) = ι (base d i z) :=
    liftD_map (algebraMap k K) ι _ _ 0 0 (hD i) hC hX (map_zero ι) z
  constructor
  · rintro ⟨h, v, e⟩
    obtain ⟨T, left, linear, comm⟩ := ratFunc_retraction ι hC hX
    refine ⟨T h, T ∘ v, ?_⟩
    have h₁ : (3 * X^2 : RatFunc K) = ι (3 * X^2) := by rw [map_mul, map_ofNat, map_pow, hX]
    have h₂ : (2 * (X^3 + 1) : RatFunc K) = ι (2 * (X^3 + 1)) := by
      rw [map_mul, map_ofNat, map_add, map_pow, hX, map_one]
    have hbase (i : I) (z : RatFunc K) : T (base D i z) = base d i (T z) := comm _ _ (hb i) z
    simp only [Function.comp_apply, ← hC, op, h₁, h₂] at e
    simpa only [left, map_add, map_sub, linear, comm _ _ hx, map_sum, hbase, Function.comp_apply,
      op] using congrArg T e
  · rintro ⟨h, v, e⟩
    refine ⟨ι h, ι ∘ v, ?_⟩
    simpa only [op, hC, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, hX,
      map_sum, Function.comp_apply, hx, hb] using congrArg ι e

/-- Corollary 6, the passage from the elliptic product to (27).
Take k = k₁, P = P(r), R = R(r). -/
theorem quartic_twist_iff (d : I → Derivation ℚ k k) (D : I → Derivation ℚ K K)
    (hD : ∀ i x, D i (algebraMap k K x) = algebraMap k K (d i x))
    (A P R : k) (α s : K) (hα : α ^ 3 = algebraMap k K A) (hs : s ^ 2 = algebraMap k K P)
    (hα₀ : α ≠ 0) (hs₀ : s ≠ 0) :
    Exact D (algebraMap k K R / (α*s)) ↔
      TwistedExact d (fun i => d i A / (3*A) + d i P / (2*P)) R := by
  let a := fun i => d i A / (3*A) + d i P / (2*P)
  have hl (i : I) : D i (α*s) = (algebraMap k K ∘ a) i * (α*s) :=
    radical_derivative _ _ (hD i) A P α s hα hs hα₀ hs₀
  rw [Exact, ellipticExact_iff, twist_parity,
    twist_scale D _ (α*s) hl (mul_ne_zero hα₀ hs₀), twist_extension d D hD]

/-- Differentiate the coefficients only. -/
def coefficientDerivative (d : Derivation ℚ k k) (p : Polynomial k) : Polynomial k :=
  PolynomialModule.equivPolynomialSelf (d.mapCoeffs p)

theorem coefficientDerivative_coeff (d : Derivation ℚ k k) (p : Polynomial k) (n : ℕ) :
    (coefficientDerivative d p).coeff n = d (p.coeff n) := rfl

omit [Algebra.IsAlgebraic k K] in
/-- Here k denotes the original parameter field, K the quartic field or
an overfield. The total derivative of P(r) includes the motion of r. -/
theorem moving_evaluation (d : Derivation ℚ k k) (D : Derivation ℚ K K)
    (hD : ∀ x, D (algebraMap k K x) = algebraMap k K (d x))
    (p : Polynomial k) (r : K) :
    D (Polynomial.aeval r p) = Polynomial.aeval r (coefficientDerivative d p) +
      Polynomial.aeval r (Polynomial.derivative p) * D r := by
  let : Differential k := ⟨d.restrictScalars ℤ⟩
  let : Differential K := ⟨D.restrictScalars ℤ⟩
  let : DifferentialAlgebra k K := ⟨hD⟩
  exact Differential.deriv_aeval_eq r p

omit [Algebra.IsAlgebraic k K] in
/-- The implicit derivative of the marking root in Corollary 6. -/
theorem marking_derivative (d : Derivation ℚ k k) (D : Derivation ℚ K K)
    (hD : ∀ x, D (algebraMap k K x) = algebraMap k K (d x)) (p : Cubic k)
    (ha : p.a ≠ 0) (hsep : p.toPoly.Separable) (r : K) (hr : Polynomial.aeval r (Pencil.Q p) = 0) :
    D r = -Polynomial.aeval r (coefficientDerivative d (Pencil.Q p)) /
      Polynomial.aeval r (Polynomial.derivative (Pencil.Q p)) := by
  have hs := (Pencil.separable_Q ha hsep).aeval_derivative_ne_zero hr
  have he := moving_evaluation d D hD (Pencil.Q p) r
  rw [hr, map_zero] at he
  rw [eq_div_iff hs, mul_comm, eq_neg_iff_add_eq_zero, add_comm]
  exact he.symm

end EllipticPoints

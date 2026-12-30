import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Cubic markings and the two trace sums

These are the coordinate calculations in §§3–4 of Diamond and Burns,
*A Moving-Point Criterion for Rational Exactness on a Skew Sextic*.
We work in a characteristic-zero field containing the displayed roots.
The trace formulas here are sums over distinct roots. Identifying these
sums with field traces requires the degrees and separability of the maps.
-/

noncomputable section
namespace EllipticPoints.MarkingTrace

variable {K : Type} [Field K] [CharZero K]

def P (A B C D t : K) : K := A*t^3 + B*t^2 + C*t + D

def P' (A B C t : K) : K := 3*A*t^2 + 2*B*t + C

def Q (A B C D t : K) : K :=
  3*A^2*t^4 + 4*A*B*t^3 + 6*A*C*t^2 + 12*A*D*t + 4*B*D - C^2

omit [CharZero K] in
theorem quartic (A B C D t : K) :
    Q A B C D t = 2 * P A B C D t * (6*A*t + 2*B) - P' A B C t ^ 2 := by
  unfold P P' Q
  ring

/-- The choices made in (5), with nonvanishing made explicit. -/
structure Marking (A B C D r α s g : K) : Prop where
  top : A ≠ 0
  root : Q A B C D r = 0
  cube : α^3 = A
  sq : s^2 = P A B C D r
  unit : s ≠ 0
  slope : g = P' A B C r / (2*s)

def xCoord (r α t z : K) : K := -α*(t-r) / z^2

def yCoord (r s g t z : K) : K := (s + g*(t-r)) / z^3

/-- The cubic cutting out the fibre in (12). -/
def fibre (α s g x y z : K) : K := y*z^3 + (g*x/α)*z^2 - s

/-- The coefficient of the invariant differential, relative to dt/z⁵. -/
def jac (r α s g t : K) : K := -α/6 * (3*s + g*(t-r))

/-- Recovering t from x and z in (12). -/
def source (r α x z : K) : K := r - x*z^2/α

section Cover

variable {A B C D r α s g : K} (h : Marking A B C D r α s g)
include h

omit [CharZero K] in
theorem Marking.nonzero : α ≠ 0 := by
  intro ha
  exact h.top (by rw [← h.cube, ha]; ring)

theorem Marking.linear : 2*s*g = P' A B C r := by
  rw [h.slope, mul_div_cancel₀ _ (mul_ne_zero (by norm_num) h.unit)]

theorem Marking.quadratic : g^2 = 3*A*r + B := by
  have hq := h.root
  rw [quartic, ← h.sq, ← h.linear] at hq
  apply mul_left_cancel₀ (show 4*s^2 ≠ 0 from
    mul_ne_zero (by norm_num) (pow_ne_zero _ h.unit))
  linear_combination -hq

/-- Equation (11), including the quadratic Taylor coefficient. -/
theorem Marking.normalForm (t : K) :
    P A B C D t = A*(t-r)^3 + (s + g*(t-r))^2 := by
  have h0 := h.sq
  have h1 := h.linear
  unfold P at h0 ⊢
  unfold P' at h1
  linear_combination -h0 - (t-r)*h1 - (t-r)^2*h.quadratic

theorem Marking.coordinate_identity (t z : K) (hz : z ≠ 0) :
    (yCoord r s g t z ^ 2 - xCoord r α t z ^ 3) * z^6 = P A B C D t := by
  rw [h.normalForm, ← h.cube]
  unfold xCoord yCoord
  field_simp
  ring

/-- Every point of the cover in this chart maps to y² = x³ + 1. -/
theorem Marking.map (t z : K) (hz : z ≠ 0) (ht : z^6 = P A B C D t) :
    yCoord r s g t z ^ 2 = xCoord r α t z ^ 3 + 1 := by
  have eq := h.coordinate_identity t z hz
  rw [← ht] at eq
  have he := mul_right_cancel₀ (pow_ne_zero 6 hz) (eq.trans (one_mul _).symm)
  linear_combination he

omit [CharZero K] in
theorem Marking.fibre_eq (t z : K) (hz : z ≠ 0) :
    source r α (xCoord r α t z) z = t ∧
    fibre α s g (xCoord r α t z) (yCoord r s g t z) z = 0 := by
  have := h.nonzero
  unfold source fibre xCoord yCoord
  constructor <;> field_simp <;> ring

/-- Every root in (12) recovers a point of the cover and lies in the requested fibre. -/
theorem Marking.inverse (x y z : K) (he : y^2 = x^3 + 1) (hp : fibre α s g x y z = 0) :
    z ≠ 0 ∧ xCoord r α (source r α x z) z = x ∧
    yCoord r s g (source r α x z) z = y ∧ z^6 = P A B C D (source r α x z) := by
  unfold fibre at hp
  have ha := h.nonzero
  have hz : z ≠ 0 := by
    intro hz
    exact h.unit (by simpa [hz] using hp)
  have hx : xCoord r α (source r α x z) z = x := by
    unfold xCoord source
    field_simp
    ring
  have hy : yCoord r s g (source r α x z) z = y := by
    unfold yCoord source
    rw [div_eq_iff (pow_ne_zero 3 hz)]
    linear_combination -hp
  refine ⟨hz, hx, hy, ?_⟩
  rw [← h.coordinate_identity _ _ hz, hx, hy, he]
  ring

/-- Relative differential formula underlying (13), without dividing by y. -/
theorem Marking.jacobian (t z : K) (hz : z ≠ 0) (ht : z^6 = P A B C D t)
    (δ : Derivation ℚ K K) (dA : δ A = 0) (dr : δ r = 0)
    (dα : δ α = 0) (ds : δ s = 0) (dg : δ g = 0) :
    δ (xCoord r α t z) = 2 * yCoord r s g t z * jac r α s g t * δ t / z^5 := by
  rw [h.normalForm] at ht
  have dh := congrArg δ ht
  simp only [Derivation.leibniz_pow, Derivation.leibniz, map_add, map_sub,
    dA, dr, ds, dg, smul_eq_mul, nsmul_eq_mul] at dh
  norm_num at dh
  unfold xCoord yCoord jac
  simp only [Derivation.leibniz_div, Derivation.leibniz, Derivation.leibniz_pow,
    smul_eq_mul, nsmul_eq_mul, map_neg, map_sub, dr, dα]
  norm_num
  field_simp
  linear_combination 2*α*(t-r)*dh - 6*α*δ t*ht

end Cover

section Cubic

omit [CharZero K]

/-- Coefficient comparison using the three pairwise distinct roots. -/
private theorem cubic_coeffs (y u v w a b c : K)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : y*a^3 + u*a^2 + v*a + w = 0)
    (hb : y*b^3 + u*b^2 + v*b + w = 0)
    (hc : y*c^3 + u*c^2 + v*c + w = 0) :
    u = -y*(a+b+c) ∧ v = y*(a*b + b*c + c*a) ∧ w = -y*a*b*c := by
  have dab : y*(a^2+a*b+b^2)+u*(a+b)+v = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hab)
    linear_combination ha - hb
  have dac : y*(a^2+a*c+c^2)+u*(a+c)+v = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hac)
    linear_combination ha - hc
  have hu : u = -y*(a+b+c) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hbc)
    linear_combination dab - dac
  have hv : v = y*(a*b + b*c + c*a) := by
    linear_combination dab - (a+b)*hu
  exact ⟨hu, hv, by linear_combination ha - a^2*hu - a*hv⟩

/-- The factor multiplying −α/6 in the relative Jacobian is zp'(z). -/
theorem fibre_derivative (r α s g x y z : K) (hp : fibre α s g x y z = 0) :
    3*s + g*(source r α x z-r) = z*(3*y*z^2 + 2*(g*x/α)*z) := by
  unfold source
  unfold fibre at hp
  simp only [div_eq_mul_inv] at hp ⊢
  linear_combination -3*hp

/-- The partial fractions of 1/p give the two moments used by the forward trace. -/
private theorem moments (a b c : K) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (A B : K) :
    (A+B*a^2)/(a*(a-b)*(a-c)) + (A+B*b^2)/(b*(b-a)*(b-c)) +
      (A+B*c^2)/(c*(c-a)*(c-b)) = A/(a*b*c) := by
  have := sub_ne_zero.mpr hab
  have := sub_ne_zero.mpr hac
  have := sub_ne_zero.mpr hbc
  rw [show b-a = -(a-b) by ring, show c-a = -(a-c) by ring, show c-b = -(b-c) by ring]
  field_simp
  ring

variable [CharZero K]

private theorem derivative_factor (r α s g x y a b c : K) (hp : fibre α s g x y a = 0)
    (hsum : g*x/α = -y*(a+b+c)) (hpairs : 0 = y*(a*b + b*c + c*a)) :
    jac r α s g (source r α x a) = -α/6 * (a*(y*(a-b)*(a-c))) := by
  have hd : 3*y*a^2 + 2*(g*x/α)*a = y*(a-b)*(a-c) := by
    linear_combination 2*a*hsum + hpairs
  unfold jac
  rw [fibre_derivative _ _ _ _ _ _ _ hp, hd]

/-- Nonvanishing for the denominators in the trace calculation. -/
theorem jac_ne_zero (r α s g x y a b c : K) (hα : α ≠ 0) (hs : s ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : fibre α s g x y a = 0) (hb : fibre α s g x y b = 0)
    (hc : fibre α s g x y c = 0) :
    jac r α s g (source r α x a) ≠ 0 := by
  obtain ⟨hsum, hpairs, hprod⟩ :=
    cubic_coeffs y (g*x/α) 0 (-s) a b c hab hac hbc
      (by simpa [fibre, sub_eq_add_neg] using ha)
      (by simpa [fibre, sub_eq_add_neg] using hb)
      (by simpa [fibre, sub_eq_add_neg] using hc)
  have ha0 : a ≠ 0 := fun h => hs (by simpa [h] using hprod)
  have hy : y ≠ 0 := fun h => hs (by simpa [h] using hprod)
  rw [derivative_factor _ _ _ _ _ _ _ _ _ ha hsum hpairs]
  exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hα) (by norm_num))
    (mul_ne_zero ha0 (mul_ne_zero (mul_ne_zero hy (sub_ne_zero.mpr hab)) (sub_ne_zero.mpr hac)))

private theorem forward_term (r α s g x y a b c u v : K) (hp : fibre α s g x y a = 0)
    (hsum : g*x/α = -y*(a+b+c)) (hpairs : 0 = y*(a*b + b*c + c*a)) :
    (u + v * source r α x a) / jac r α s g (source r α x a) =
      (-6/α/y) * (((u+v*r) + (-v*x/α)*a^2)/(a*(a-b)*(a-c))) := by
  rw [derivative_factor _ _ _ _ _ _ _ _ _ hp hsum hpairs]
  unfold source
  simp only [div_eq_mul_inv, mul_inv, inv_neg, inv_inv]
  ring

/-- Forward identity of (13), relative to ω ∧ ν. This is a sum,
not an average, over the three roots of (12). -/
theorem forward_trace (r α s g x y a b c u v : K)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hs : s ≠ 0)
    (ha : fibre α s g x y a = 0) (hb : fibre α s g x y b = 0)
    (hc : fibre α s g x y c = 0) :
    (u + v * source r α x a) / jac r α s g (source r α x a) +
    (u + v * source r α x b) / jac r α s g (source r α x b) +
    (u + v * source r α x c) / jac r α s g (source r α x c) =
      -6 * (u + v*r) / (α*s) := by
  obtain ⟨hsum, hpairs, hprod⟩ :=
    cubic_coeffs y (g*x/α) 0 (-s) a b c hab hac hbc
      (by simpa [fibre, sub_eq_add_neg] using ha)
      (by simpa [fibre, sub_eq_add_neg] using hb)
      (by simpa [fibre, sub_eq_add_neg] using hc)
  have hprod' : s = y*a*b*c := by linear_combination -hprod
  have ha0 : a ≠ 0 := fun h => hs (by rw [hprod', h]; ring)
  have hb0 : b ≠ 0 := fun h => hs (by rw [hprod', h]; ring)
  have hc0 : c ≠ 0 := fun h => hs (by rw [hprod', h]; ring)
  rw [forward_term _ _ _ _ _ _ a b c _ _ ha hsum hpairs,
      forward_term _ _ _ _ _ _ b a c _ _ hb (by linear_combination hsum)
        (by linear_combination hpairs),
      forward_term _ _ _ _ _ _ c a b _ _ hc (by linear_combination hsum)
        (by linear_combination hpairs),
      ← mul_add, ← mul_add, moments _ _ _ hab hac hbc ha0 hb0 hc0, hprod']
  simp only [div_eq_mul_inv, mul_inv]
  ring

end Cubic

section Quartic

omit [CharZero K] in
/-- Translation of Q by one of its roots, followed by division by t−a. -/
private theorem translated (A B C D a b : K)
    (hab : a ≠ b) (ha : Q A B C D a = 0) (hb : Q A B C D b = 0) :
    3*A^2*(b-a)^3 + (12*A^2*a+4*A*B)*(b-a)^2 +
      6*A*P' A B C a*(b-a) + 12*A*P A B C D a = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hab.symm)
  unfold Q at ha hb
  unfold P P'
  linear_combination hb - ha

/-- The marking ratio P′(a)/(2P(a)) equals a sum of three simple fractions. -/
theorem logDerivative (A B C D a b c d : K) (hA : A ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ha : Q A B C D a = 0) (hb : Q A B C D b = 0)
    (hc : Q A B C D c = 0) (hd : Q A B C D d = 0) :
    P' A B C a / (2*P A B C D a) = (a-b)⁻¹ + (a-c)⁻¹ + (a-d)⁻¹ := by
  obtain ⟨_, hv, hw⟩ :=
    cubic_coeffs (3*A^2) (12*A^2*a+4*A*B) (6*A*P' A B C a) (12*A*P A B C D a)
      (b-a) (c-a) (d-a) (by simpa using hbc) (by simpa using hbd) (by simpa using hcd)
      (translated _ _ _ _ _ _ hab ha hb) (translated _ _ _ _ _ _ hac ha hc)
      (translated _ _ _ _ _ _ had ha hd)
  have hn : 6*A ≠ 0 := mul_ne_zero (by norm_num) hA
  have := sub_ne_zero.mpr hab
  have := sub_ne_zero.mpr hac
  have := sub_ne_zero.mpr had
  rw [← mul_div_mul_left _ _ hn, hv, show 6*A*(2*P A B C D a) = 12*A*P A B C D a by ring, hw]
  rw [show b-a = -(a-b) by ring, show c-a = -(a-c) by ring, show d-a = -(a-d) by ring]
  field_simp
  ring

omit [CharZero K] in
private theorem pair (u v t a b : K) (hab : a ≠ b) :
    (u+v*a)*(t-a)*(a-b)⁻¹ + (u+v*b)*(t-b)*(b-a)⁻¹ = v*(t-a-b) - u := by
  rw [show b-a = -(a-b) by ring]
  have := sub_ne_zero.mpr hab
  field_simp
  ring

omit [CharZero K] in
/-- Equation (14) for every affine R(t) = u + vt. The six terms below
pair the two reciprocal differences for each unordered pair of roots. -/
theorem interpolation (u v t a b c d : K)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (u+v*a)*(3+((a-b)⁻¹+(a-c)⁻¹+(a-d)⁻¹)*(t-a)) +
    (u+v*b)*(3+((b-a)⁻¹+(b-c)⁻¹+(b-d)⁻¹)*(t-b)) +
    (u+v*c)*(3+((c-a)⁻¹+(c-b)⁻¹+(c-d)⁻¹)*(t-c)) +
    (u+v*d)*(3+((d-a)⁻¹+(d-b)⁻¹+(d-c)⁻¹)*(t-d)) = 6 * (u+v*t) := by
  linear_combination pair u v t _ _ hab + pair u v t _ _ hac + pair u v t _ _ had +
    pair u v t _ _ hbc + pair u v t _ _ hbd + pair u v t _ _ hcd

/-- Pullback of Θ relative to dt ∧ ν/z⁵. Dependence on the auxiliary
square and cube roots cancels. -/
theorem Marking.pullback {A B C D a α s g : K} (h : Marking A B C D a α s g)
    (u v t : K) :
    jac a α s g t * ((u+v*a)/(α*s)) =
      -(u+v*a) * (3 + P' A B C a / (2*P A B C D a) * (t-a)) / 6 := by
  have := h.nonzero
  have := h.unit
  unfold jac
  rw [← h.sq, ← h.linear]
  field_simp

/-- The coefficient descending to the quartic field. -/
def pull (A B C D u v t a : K) : K :=
  -(u+v*a) * (3 + P' A B C a / (2*P A B C D a) * (t-a)) / 6

theorem quartic_sum (A B C D u v t a b c d : K) (hA : A ≠ 0)
    (ha : Q A B C D a = 0) (hb : Q A B C D b = 0)
    (hc : Q A B C D c = 0) (hd : Q A B C D d = 0)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    pull A B C D u v t a + pull A B C D u v t b +
      pull A B C D u v t c + pull A B C D u v t d = -(u+v*t) := by
  have log := logDerivative A B C D
  unfold pull
  rw [log a b c d hA hab hac had hbc hbd hcd ha hb hc hd,
    log b a c d hA hab.symm hbc hbd hac had hcd hb ha hc hd,
    log c a b d hA hac.symm hbc.symm hcd hab had hbd hc ha hb hd,
    log d a b c hA had.symm hbd.symm hcd.symm hab hac hbc hd ha hb hc]
  linear_combination -1/6 * interpolation u v t a b c d hab hac had hbc hbd hcd

/-- Reverse identity of (13), relative to dt ∧ ν/z⁵. Each of four
markings may use its own choices of square and cube root. -/
theorem reverse_trace {A B C D a b c d α₁ α₂ α₃ α₄ s₁ s₂ s₃ s₄ g₁ g₂ g₃ g₄ : K}
    (ha : Marking A B C D a α₁ s₁ g₁) (hb : Marking A B C D b α₂ s₂ g₂)
    (hc : Marking A B C D c α₃ s₃ g₃) (hd : Marking A B C D d α₄ s₄ g₄)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (u v t : K) :
    (jac a α₁ s₁ g₁ t * ((u+v*a)/(α₁*s₁)) +
      jac b α₂ s₂ g₂ t * ((u+v*b)/(α₂*s₂)) +
      jac c α₃ s₃ g₃ t * ((u+v*c)/(α₃*s₃)) +
      jac d α₄ s₄ g₄ t * ((u+v*d)/(α₄*s₄))) / 4 = -(u+v*t) / 4 := by
  rw [ha.pullback, hb.pullback, hc.pullback, hd.pullback]
  exact congrArg (· / 4) (quartic_sum _ _ _ _ u v t _ _ _ _ ha.top
    ha.root hb.root hc.root hd.root hab hac had hbc hbd hcd)

end Quartic

end EllipticPoints.MarkingTrace

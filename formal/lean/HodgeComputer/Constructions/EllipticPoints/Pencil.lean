import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.CubicDiscriminant
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Ring

/-!
# Reducing the skew pencil

Sections 1–2 and the specialization in §11 of Diamond and Burns,
*A Moving-Point Criterion for Rational Exactness on a Skew Sextic*.

`input` treats b as transcendental over a field containing c and λ.
`skew_reduction` proves equation (9) on scalar coefficients.
`f_nonzero` uses the quartic degree of r as a hypothesis.
-/

noncomputable section
namespace EllipticPoints.Pencil
open Polynomial
variable {K : Type} [Field K]

section Input
variable [CharZero K]

/-- The affine skew sextic of equation (1). -/
def G (b c d e : K) : K :=
  1 + b^6 + c^6 + d^6 + e^6 + b*d*e*(1 + b^2*c + (d^2 - e^2)/7)

/-- The pencil of equation (3), in descending powers of t. -/
def pencil (b c l : K) : Cubic K :=
  ⟨1 + b^6 + c^6, b*l*(1 + b^2*c), b*l*(1 - l^2)/7, 1 + l^6⟩

theorem regroup (b c d e : K) (hd : d ≠ 0) :
    G b c d e = d^6 * (pencil b c (e/d)).toPoly.eval (1/d^2) := by
  simp only [G, pencil, Cubic.toPoly, eval_add, eval_mul, eval_C, eval_X, eval_pow]
  field_simp
  ring

section Generic

variable {F : Type} [Field F] [Algebra K F]

/-- Specialization at b = 0 certifies the two nonvanishing conditions in §1.
The coefficient field K here contains c and λ and b is transcendental over K. -/
theorem generic (b : F) (hb : Transcendental K b) (c l : K)
    (hc : 1 + c^6 ≠ 0) (hl : 1 + l^6 ≠ 0) :
    let P := pencil b (algebraMap K F c) (algebraMap K F l)
    P.a ≠ 0 ∧ P.discr ≠ 0 := by
  let U : Cubic K[X] :=
    ⟨1 + X^6 + (C c)^6, X*C l*(1 + X^2*C c), X*C l*(1 - (C l)^2)*C (7⁻¹),
     1 + (C l)^6⟩
  have spec (p : K[X]) (hp : p.eval 0 ≠ 0) : aeval b p ≠ 0 := by
    intro h
    exact hp (by rw [transcendental_iff.mp hb p h, eval_zero])
  have ha : aeval b U.a ≠ 0 := spec _ (by simpa [U] using hc)
  have hd : aeval b U.discr ≠ 0 := spec _ (by
    simp [Cubic.discr, U, hc, hl, show (27 : K) ≠ 0 by norm_num])
  constructor
  · simpa [U, pencil] using ha
  · simpa only [U, Cubic.discr, pencil, div_eq_mul_inv, map_add, map_mul, map_sub,
      map_pow, map_ofNat, map_one, aeval_C, aeval_X, map_inv₀] using hd

omit [CharZero K] in
theorem second_coefficient (b : F) (hb : Transcendental K b) (c l : K) (hl : l ≠ 0) :
    (pencil b (algebraMap K F c) (algebraMap K F l)).b ≠ 0 := by
  have hb' : b ≠ 0 := by
    intro h
    exact X_ne_zero (R := K) (transcendental_iff.mp hb X (by simp [h]))
  apply mul_ne_zero (mul_ne_zero hb' ((_root_.map_ne_zero (algebraMap K F)).mpr hl))
  intro h
  have he := transcendental_iff.mp hb (1 + X^2*C c) (by simpa only [map_add,
    map_one, map_mul, aeval_X_pow, aeval_C] using h)
  have := congrArg (eval 0) he
  simp at this

end Generic

end Input

section Cubics

variable {P : Cubic K}

theorem poly_ne (ha : P.a ≠ 0) : P.toPoly ≠ 0 := by
  intro h
  exact ha (by rw [← Cubic.coeff_eq_a, h, coeff_zero])

theorem separable (ha : P.a ≠ 0) (hd : P.discr ≠ 0) : P.toPoly.Separable := by
  have hs := IsAlgClosed.splits (P.toPoly.map (algebraMap K (AlgebraicClosure K)))
  have hr := (Cubic.discr_ne_zero_iff_roots_nodup ha hs).mp hd
  rw [Cubic.map_roots] at hr
  exact (nodup_aroots_iff_of_splits (poly_ne ha) hs).mp hr

/-- Equation (5) as a polynomial identity. -/
def Q (P : Cubic K) : K[X] :=
  2 * P.toPoly * derivative (derivative P.toPoly) - (derivative P.toPoly)^2

theorem quartic (P : Cubic K) :
    Q P = 3*C P.a^2*X^4 + 4*C P.a*C P.b*X^3 + 6*C P.a*C P.c*X^2 +
       12*C P.a*C P.d*X + 4*C P.b*C P.d - C P.c^2 := by
  simp [Q, Cubic.toPoly, derivative_mul, map_ofNat]
  ring

theorem degree_Q [CharZero K] (ha : P.a ≠ 0) : (Q P).natDegree = 4 := by
  rw [quartic]
  compute_degree!

theorem derivative_Q (P : Cubic K) :
    derivative (Q P) = 12 * C P.a * P.toPoly := by
  rw [quartic]
  simp [Cubic.toPoly, derivative_mul, map_ofNat, derivative_pow]
  ring

theorem off_branch {F : Type} [Field F] [Algebra K F] (hsep : P.toPoly.Separable)
    {r : F} (hr : aeval r (Q P) = 0) : aeval r P.toPoly ≠ 0 := by
  intro h
  have hn := hsep.aeval_derivative_ne_zero h
  simp [Q, h, hn] at hr

theorem separable_Q [CharZero K] (ha : P.a ≠ 0) (hsep : P.toPoly.Separable) :
    (Q P).Separable := by
  unfold Separable at *
  rw [derivative_Q]
  have hconst : IsCoprime (Q P) (12 * C P.a) := by
    refine ⟨0, C ((12*P.a)⁻¹), ?_⟩
    rw [zero_mul, zero_add, ← C_ofNat, ← C_mul, ← C_mul,
      inv_mul_cancel₀ (mul_ne_zero (by norm_num) ha), C_1]
  apply hconst.mul_right
  have he := (hsep.pow_right (n := 2)).neg_right.add_mul_left_right
    (2 * derivative (derivative P.toPoly))
  apply IsCoprime.symm
  convert he using 1
  unfold Q
  ring

end Cubics

section Hermite

/-- q is the polynomial quotient from (4). The degree bound makes h unique. -/
def Reduces (p h q : K[X]) : Prop :=
  h.natDegree ≤ 2 ∧ X^2 + h * derivative p = p * q

def R (h q : K[X]) : K[X] := C (5/6 : K)*q - derivative h

variable {p h q : K[X]}

theorem reduce_unique (hp : p.natDegree = 3) (hs : p.Separable) :
    ∃! z : K[X] × K[X], Reduces p z.1 z.2 := by
  have hn : p ≠ 0 := by intro h; simp [h] at hp
  obtain ⟨u, v, huv⟩ := hs
  let g := -X^2*v
  let h := g % p
  let q := X^2*u - (g/p)*derivative p
  have hh : h.natDegree ≤ 2 := by
    by_cases h0 : h = 0
    · simp [h0]
    have hlt := degree_mod_lt g hn
    rw [degree_eq_natDegree hn, hp] at hlt
    exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt h0).mpr hlt)
  have he : X^2 + h * derivative p = p * q := by
    have hg : h + p * (g/p) = -X^2*v := EuclideanDomain.mod_add_div g p
    unfold q
    linear_combination derivative p * hg - X^2 * huv
  refine ⟨⟨h,q⟩, ⟨hh, he⟩, ?_⟩
  rintro ⟨h', q'⟩ ⟨hh', he'⟩
  change h'.natDegree ≤ 2 at hh'
  change X^2 + h' * derivative p = p * q' at he'
  have hd : p ∣ (h' - h) * derivative p :=
    ⟨q' - q, by linear_combination he' - he⟩
  have heq : h' - h = 0 := by
    by_contra hne
    have hlo := natDegree_le_of_dvd
      (IsCoprime.dvd_of_dvd_mul_right ⟨u,v,huv⟩ hd) hne
    have hhi := (natDegree_sub_le h' h).trans (max_le hh' hh)
    omega
  have := sub_eq_zero.mp heq
  subst h'
  exact Prod.ext rfl (mul_left_cancel₀ hn (he'.symm.trans he))

theorem affine (hp : p.natDegree = 3) (hr : Reduces p h q) :
    (R h q).natDegree ≤ 1 := by
  have hq : q.natDegree ≤ 1 := by
    by_cases h0 : q = 0
    · simp [h0]
    have hn : p ≠ 0 := by intro e; simp [e] at hp
    have he := natDegree_mul hn h0
    rw [← hr.2, hp] at he
    have h1 := natDegree_add_le (X^2) (h * derivative p)
    have h2 := natDegree_mul_le (p := h) (q := derivative p)
    have h3 := natDegree_derivative_le p
    rw [natDegree_X_pow] at h1
    have h4 := hr.1
    omega
  apply (natDegree_sub_le _ _).trans
  rw [mul_comm]
  exact max_le ((natDegree_mul_C_le _ _).trans hq)
    ((natDegree_derivative_le h).trans (Nat.sub_le_sub_right hr.1 1))

end Hermite

section Nonvanishing
variable [CharZero K] {P : Cubic K} {h q : K[X]}

/-- The remainder cannot vanish when the leading two cubic coefficients are nonzero. -/
theorem nonzero (ha : P.a ≠ 0) (hb : P.b ≠ 0) (hr : Reduces P.toPoly h q) :
    R h q ≠ 0 := by
  intro hz
  have hq := sub_eq_zero.mp hz
  have he : C (5 : K) * (X^2 + h * derivative P.toPoly) =
      C (6 : K) * (derivative h * P.toPoly) := by
    rw [hr.2, ← hq]
    calc
      _ = (C (6 : K)*C (5/6:K)) * (P.toPoly * q) := by
        rw [← C_mul, show (6:K)*(5/6) = 5 by norm_num]
      _ = _ := by ring
  have h3 : h.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hr.1 (by decide))
  have h4 : h.coeff 4 = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hr.1 (by decide))
  have h5 : h.coeff 5 = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hr.1 (by decide))
  have hp4 : P.toPoly.coeff 4 = 0 := Cubic.coeff_eq_zero (by decide)
  have hp5 : P.toPoly.coeff 5 = 0 := Cubic.coeff_eq_zero (by decide)
  have e4 := congrArg (fun p => p.coeff 4) he
  have e3 := congrArg (fun p => p.coeff 3) he
  have e2 := congrArg (fun p => p.coeff 2) he
  have e1 := congrArg (fun p => p.coeff 1) he
  simp only [coeff_C_mul, coeff_add, coeff_X_pow] at e4 e3 e2 e1
  norm_num [coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Finset.sum_range_zero,
    coeff_derivative, h3, h4, h5, hp4, hp5, Cubic.coeff_eq_a, Cubic.coeff_eq_b,
    Cubic.coeff_eq_c, Cubic.coeff_eq_d] at e4 e3 e2 e1
  have hz2 : h.coeff 2 = 0 := by
    apply (mul_eq_zero.mp (show (3 * P.a) * h.coeff 2 = 0 by linear_combination e4)).resolve_left
    exact mul_ne_zero (by norm_num) ha
  rw [hz2] at e3
  have hz1 : h.coeff 1 = 0 := by
    apply (mul_eq_zero.mp (show (9 * P.a) * h.coeff 1 = 0 by linear_combination e3)).resolve_left
    exact mul_ne_zero (by norm_num) ha
  rw [hz2, hz1] at e1
  have hz0 : h.coeff 0 = 0 := by
    apply (mul_eq_zero.mp (show (10 * P.b) * h.coeff 0 = 0 by linear_combination e1)).resolve_left
    exact mul_ne_zero (by norm_num) hb
  norm_num [hz2, hz1, hz0] at e2

/-- Nonvanishing of (6) once the degree of the chosen marking is known. -/
theorem f_nonzero {F : Type} [Field F] [Algebra K F] (ha : P.a ≠ 0) (hb : P.b ≠ 0)
    (hs : P.toPoly.Separable) (hr : Reduces P.toPoly h q)
    {r α s : F} (root : aeval r (Q P) = 0) (hdeg : (minpoly K r).natDegree = 4)
    (alpha : α^3 = algebraMap K F P.a) (sq : s^2 = aeval r P.toPoly) :
    aeval r (R h q) / (α*s) ≠ 0 := by
  have ha' : α ≠ 0 := by
    intro hα
    simp [hα] at alpha
    exact ((_root_.map_ne_zero (algebraMap K F)).mpr ha) alpha.symm
  have hs' : s ≠ 0 := by
    intro h₀
    exact off_branch hs root (by rw [← sq, h₀]; norm_num)
  apply div_ne_zero _ (mul_ne_zero ha' hs')
  intro hz
  have lo := natDegree_le_of_dvd (minpoly.dvd K r hz) (nonzero ha hb hr)
  have hi := affine (Cubic.natDegree_of_a_ne_zero ha) hr
  omega

/-- Put the generic hypotheses together for the specific cubic of equation (3). -/
theorem input {F : Type} [Field F] [CharZero F] [Algebra K F]
    (b : F) (hb : Transcendental K b) (c l : K) (hc : 1 + c^6 ≠ 0)
    (hl : 1 + l^6 ≠ 0) (hl' : l ≠ 0) :
    let p := pencil b (algebraMap K F c) (algebraMap K F l)
    p.toPoly.natDegree = 3 ∧ p.toPoly.Separable ∧ (Q p).natDegree = 4 ∧ (Q p).Separable ∧
    ∃! z : F[X] × F[X], Reduces p.toPoly z.1 z.2 ∧
      (R z.1 z.2).natDegree ≤ 1 ∧ R z.1 z.2 ≠ 0 := by
  obtain ⟨ha, hd⟩ := generic b hb c l hc hl
  have hb' := second_coefficient b hb c l hl'
  have hs := separable ha hd
  have hdeg := Cubic.natDegree_of_a_ne_zero ha
  obtain ⟨z, hz, hu⟩ := reduce_unique hdeg hs
  exact ⟨hdeg, hs, degree_Q ha, separable_Q ha hs, z,
    ⟨hz, affine hdeg hz, nonzero ha hb' hz⟩, fun w hw => hu w hw.1⟩

end Nonvanishing

section Differential

variable {F : Type} [Field F] [CharZero F] [Algebra K F]

/-- The t-derivative in (9). The derivation is relative to the parameter field.
Wedging by the base volume form retains exactly this coefficient. -/
theorem differential {p h q : K[X]} (hr : Reduces p h q) (D : Derivation K F F)
    {t z : F} (ht : D t = 1) (hz : z ≠ 0) (curve : z^6 = aeval t p) :
    (5/6 : F) * t^2 / z^11 =
      D (aeval t h / z^5) + aeval t (R h q) / z^5 := by
  have he := congrArg (aeval t) hr.2
  simp only [map_add, map_mul, aeval_X_pow, ← curve] at he
  have dz := congrArg D curve
  rw [D.leibniz_pow, D.map_aeval, ht, smul_eq_mul, smul_eq_mul, mul_one,
    nsmul_eq_mul] at dz
  norm_num at dz
  rw [D.leibniz_div, D.map_aeval, D.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul, ht, mul_one, R, map_sub, map_mul, aeval_C,
    map_div₀, map_ofNat]
  norm_num
  field_simp
  linear_combination 5 * he + 5 * aeval t h * dz

/-- The density conversion in (9), using the Jacobian of (t, λ) with respect to (d,e). -/
theorem density (d w : F) (hd : d ≠ 0) (hw : w ≠ 0) :
    (5/6 : F) * d^3 / w^11 * (-(d^4)/2) =
      -(1/2 : F) * ((5/6 : F) * (1/d^2)^2 / (w/d)^11) := by
  field_simp

theorem jacobian (U V : Derivation ℚ F F) (d e : F)
    (hd : d ≠ 0) (u₁ : U d = 1) (u₂ : U e = 0) (v₁ : V d = 0) (v₂ : V e = 1) :
    (U (1/d^2) * V (e/d) - V (1/d^2) * U (e/d)) * (-(d^4)/2) = 1 := by
  simp only [Derivation.leibniz_div, Derivation.leibniz_pow, Derivation.map_one_eq_zero,
    u₁, u₂, v₁, v₂, smul_eq_mul, nsmul_eq_mul]
  norm_num
  field_simp

/-- Equation (9), in the coordinate basis dt ∧ db ∧ dc ∧ dλ. -/
theorem cyclic_reduction {p h q : K[X]} (hr : Reduces p h q) (D : Derivation K F F)
    {d w : F} (hd : d ≠ 0) (hw : w ≠ 0)
    (ht : D (1/d^2) = 1) (curve : (w/d)^6 = aeval (1/d^2) p) :
    (5/6 : F) * d^3 / w^11 * (-(d^4)/2) =
    -(1/2 : F) * (D (aeval (1/d^2) h / (w/d)^5) + aeval (1/d^2) (R h q) / (w/d)^5) := by
  rw [density d w hd hw, differential hr D ht (div_ne_zero hw hd) curve]

/-- The scalar identity on the actual cover w⁶ = G, with e = λd. -/
theorem skew_reduction (b c l : K) {h q : K[X]}
    (hr : Reduces (pencil b c l).toPoly h q) (D : Derivation K F F)
    {d e w : F} (hd : d ≠ 0) (hw : w ≠ 0) (ht : D (1/d^2) = 1)
    (hl : e/d = algebraMap K F l)
    (cover : w^6 = G (algebraMap K F b) (algebraMap K F c) d e) :
    (5/6 : F) * d^3 / w^11 * (-(d^4)/2) =
    -(1/2 : F) * (D (aeval (1/d^2) h / (w/d)^5) + aeval (1/d^2) (R h q) / (w/d)^5) := by
  apply cyclic_reduction hr D hd hw ht
  rw [div_pow, cover, regroup _ _ _ _ hd, hl, mul_div_cancel_left₀ _ (pow_ne_zero 6 hd)]
  simp only [pencil, Cubic.toPoly, eval_one, eval_add, eval_mul, eval_C, eval_X, eval_pow, map_add,
    map_mul, map_pow, map_div₀, map_one, map_sub, map_ofNat, aeval_C, aeval_X]

end Differential

/-- The arithmetic example of §11, with its actual polynomial identities. -/
theorem specialization [CharZero K] :
    let P := pencil (1:K) 0 1
    let h := C (1/110:K) * (-6*X^2 - X - 18)
    let q := C (-18/110:K) * X
    P.toPoly = 2*X^3 + X^2 + 2 ∧ Q P = 12*X^4 + 8*X^3 + 48*X + 8 ∧
      Reduces P.toPoly h q ∧ R h q = C (1/110:K) * (1 - 3*X) := by
  dsimp only
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · norm_num [pencil, Cubic.toPoly, C_ofNat]
  · rw [quartic]
    norm_num [pencil, C_ofNat]
  · compute_degree!
  · apply Polynomial.funext
    intro t
    norm_num [pencil, Cubic.toPoly, derivative_mul, derivative_pow]
    ring
  · apply Polynomial.funext
    intro t
    norm_num [R, derivative_mul, derivative_pow]
    ring

end EllipticPoints.Pencil

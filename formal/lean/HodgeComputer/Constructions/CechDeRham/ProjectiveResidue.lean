import HodgeComputer.Constructions.CechDeRham.CurveTrace
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Projective two-open residues and Artinian reduction

The algebraic two-open Čech module is constructed with fractions: its ambient
module is the direct limit of `A / (x^m,y^m)` under multiplication by `x*y`.
The degree `d` part is spanned by homogeneous numerators of degree `d+2*m`.
All statements are characteristic-free. Regularity is expressed by injectivity
of multiplication by `x` and by `y` modulo `x`.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeComputer.CechDeRham

universe u v

section Cancellation

variable {A : Type u} [CommRing A]

/-- The two nonzerodivisor conditions for a weak regular sequence of length two.
No properness assumption on the generated ideal is needed for cancellation. -/
structure ProjectiveRegularPair (x y : A) : Prop where
  first : Function.Injective (fun q : A ↦ x * q)
  second : ∀ q : A, x ∣ y * q → x ∣ q

namespace ProjectiveRegularPair

variable {x y : A} (h : ProjectiveRegularPair x y)

/-- Construct the elementary cancellation interface from module regularity. -/
theorem of_isSMulRegular (hx : IsSMulRegular A x)
    (hy : IsSMulRegular (A ⧸ Ideal.span {x}) y) : ProjectiveRegularPair x y where
  first := hx
  second q hq := by
    apply Ideal.mem_span_singleton.mp
    apply mem_of_isSMulRegular_quotient_of_smul_mem hy
    exact Ideal.mem_span_singleton.mpr hq

include h

/-- Regularity modulo `x` implies regularity modulo every power of `x`. -/
theorem cancel_left_power (a : ℕ) (q : A) (hq : x ^ a ∣ y * q) : x ^ a ∣ q := by
  induction a generalizing q with
  | zero => simp
  | succ a ih =>
    obtain ⟨r, hr⟩ := hq
    obtain ⟨t, rfl⟩ := h.second q ⟨x ^ a * r, by rw [hr, pow_succ]; ring⟩
    have ht : y * t = x ^ a * r := h.first (by dsimp; rw [pow_succ] at hr; linear_combination hr)
    obtain ⟨s, hs⟩ := ih t ⟨r, ht⟩
    exact ⟨s, by rw [hs, pow_succ]; ring⟩

/-- Every power of `y` can be cancelled modulo every power of `x`. -/
theorem cancel_powers (a b : ℕ) (q : A) (hq : x ^ a ∣ y ^ b * q) : x ^ a ∣ q := by
  induction b generalizing q with
  | zero => simpa using hq
  | succ b ih =>
    apply ih
    apply h.cancel_left_power a (y ^ b * q)
    simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hq

end ProjectiveRegularPair

/-- Numerators which are coboundaries at denominator `x^a*y^b`. -/
def twoPowerIdeal (x y : A) (a b : ℕ) : Ideal A := Ideal.span {x ^ a, y ^ b}

lemma mem_twoPowerIdeal {x y q : A} {a b : ℕ} :
    q ∈ twoPowerIdeal x y a b ↔ ∃ r s : A, q = x ^ a * r + y ^ b * s := by
  simp only [twoPowerIdeal, Ideal.mem_span_pair]
  constructor
  · rintro ⟨r, s, h⟩
    exact ⟨r, s, by rw [← h]; ring⟩
  · rintro ⟨r, s, h⟩
    exact ⟨r, s, by rw [h]; ring⟩

/-- The regular-sequence cancellation theorem for simultaneous denominator raising. -/
theorem twoPowerIdeal_cancel {x y : A} (h : ProjectiveRegularPair x y)
    (a b : ℕ) (q : A) :
    x * y * q ∈ twoPowerIdeal x y (a + 1) (b + 1) ↔
      q ∈ twoPowerIdeal x y a b := by
  constructor
  · intro hq
    obtain ⟨r, s, he⟩ := mem_twoPowerIdeal.mp hq
    have hs : x ∣ y ^ (b + 1) * s :=
      ⟨y * q - x ^ a * r, by rw [pow_succ] at he; linear_combination -he⟩
    obtain ⟨t, rfl⟩ := h.cancel_powers 1 (b + 1) s (by simpa using hs)
    have he' : y * (q - y ^ b * t) = x ^ a * r :=
      h.first (by rw [pow_succ, pow_succ] at he; linear_combination he)
    obtain ⟨w, hw⟩ := h.cancel_left_power a (q - y ^ b * t) ⟨r, he'⟩
    exact mem_twoPowerIdeal.mpr ⟨w, t, by linear_combination hw⟩
  · intro hq
    obtain ⟨r, s, rfl⟩ := mem_twoPowerIdeal.mp hq
    exact mem_twoPowerIdeal.mpr ⟨y * r, x * s, by simp only [pow_succ]; ring⟩

/-- Saturation by any further common denominator introduces no new coboundaries. -/
theorem twoPowerIdeal_cancel_iterate {x y : A} (h : ProjectiveRegularPair x y)
    (a b n : ℕ) (q : A) :
    (x * y) ^ n * q ∈ twoPowerIdeal x y (a + n) (b + n) ↔
      q ∈ twoPowerIdeal x y a b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show a + (n + 1) = (a + n) + 1 by omega,
      show b + (n + 1) = (b + n) + 1 by omega]
    rw [show (x * y) ^ (n + 1) * q = x * y * ((x * y) ^ n * q) by
      rw [pow_succ]; ring, twoPowerIdeal_cancel h, ih]

end Cancellation

section Fractions

variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]

/-- The Artinian numerator module at diagonal denominator level `m+1`. -/
abbrev ProjectivePowerQuotient (x y : A) (m : ℕ) :=
  A ⧸ (twoPowerIdeal x y (m + 1) (m + 1)).restrictScalars k

instance projectivePowerQuotientAddCommGroup (x y : A) (m : ℕ) :
    AddCommGroup (ProjectivePowerQuotient (k := k) x y m) :=
  inferInstanceAs (AddCommGroup
    (A ⧸ (twoPowerIdeal x y (m + 1) (m + 1)).restrictScalars k))

/-- Raising a denominator multiplies its numerator by the same power of `x*y`. -/
def projectivePowerMap (x y : A) (i j : ℕ) (hij : i ≤ j) :
    ProjectivePowerQuotient (k := k) x y i →ₗ[k] ProjectivePowerQuotient (k := k) x y j :=
  Submodule.mapQ _ _ (LinearMap.mulLeft k ((x * y) ^ (j - i))) (by
    intro q hq
    obtain ⟨r, s, hr⟩ := mem_twoPowerIdeal.mp hq
    apply mem_twoPowerIdeal.mpr
    refine ⟨y ^ (j - i) * r, x ^ (j - i) * s, ?_⟩
    have hj : j + 1 = (i + 1) + (j - i) := by omega
    change (x * y) ^ (j - i) * q = _
    rw [hr, hj, mul_pow, pow_add, pow_add]
    ring)

lemma projectivePowerMap_mk (x y q : A) (i j : ℕ) (hij : i ≤ j) :
    projectivePowerMap (k := k) x y i j hij (Submodule.Quotient.mk q) =
      Submodule.Quotient.mk ((x * y) ^ (j - i) * q) := rfl

instance projectivePowerSystem (x y : A) :
    DirectedSystem (ProjectivePowerQuotient (k := k) x y)
      (fun i j h ↦ projectivePowerMap x y i j h) where
  map_self {i} q := by
    induction q using Submodule.Quotient.induction_on with
    | _ q => simp [projectivePowerMap_mk]
  map_map {l j i} hij hjl q := by
    induction q using Submodule.Quotient.induction_on with
    | _ q =>
      simp only [projectivePowerMap_mk]
      congr 1
      rw [← mul_assoc, ← pow_add]
      congr 2
      omega

/-- Fractions modulo sections on either individual chart, before taking a degree part. -/
abbrev ProjectiveFractions (x y : A) :=
  DirectLimit (ProjectivePowerQuotient (k := k) x y)
    (fun i j h ↦ projectivePowerMap (k := k) x y i j h)

instance projectiveFractionsAddCommGroup (x y : A) :
    AddCommGroup (ProjectiveFractions (k := k) x y) := inferInstance

/-- The class of the fraction `q/(x^(m+1)*y^(m+1))`. -/
def projectiveFraction (x y : A) (m : ℕ) : A →ₗ[k] ProjectiveFractions (k := k) x y :=
  (DirectLimit.Module.of k ℕ _ _ m).comp
    ((twoPowerIdeal x y (m + 1) (m + 1)).restrictScalars k).mkQ

lemma projectiveFraction_raise (x y q : A) (i j : ℕ) (hij : i ≤ j) :
    projectiveFraction (k := k) x y j ((x * y) ^ (j - i) * q) =
      projectiveFraction x y i q := by
  change DirectLimit.Module.of k ℕ _ _ j
    (projectivePowerMap (k := k) x y i j hij (Submodule.Quotient.mk q)) =
      DirectLimit.Module.of k ℕ _ _ i (Submodule.Quotient.mk q)
  exact DirectLimit.Module.of_f

/-- A fraction vanishes precisely when a sufficiently high denominator clears it
into the sum of the two single-chart numerator ideals. -/
theorem projectiveFraction_eq_zero_iff (x y q : A) (m : ℕ) :
    projectiveFraction (k := k) x y m q = 0 ↔
      ∃ n : ℕ, (x * y) ^ n * q ∈ twoPowerIdeal x y (m + 1 + n) (m + 1 + n) := by
  change (⟦⟨m, Submodule.Quotient.mk q⟩⟧ : ProjectiveFractions (k := k) x y) = 0 ↔ _
  rw [DirectLimit.exists_eq_zero]
  change (∃ j, ∃ hj : m ≤ j,
    projectivePowerMap (k := k) x y m j hj (Submodule.Quotient.mk q) = 0) ↔ _
  constructor
  · rintro ⟨j, hj, he⟩
    refine ⟨j - m, ?_⟩
    rw [projectivePowerMap_mk, Submodule.Quotient.mk_eq_zero] at he
    change (x * y) ^ (j - m) * q ∈ twoPowerIdeal x y (j + 1) (j + 1) at he
    simpa only [show m + 1 + (j - m) = j + 1 by omega] using he
  · rintro ⟨n, hn⟩
    refine ⟨m + n, by omega, ?_⟩
    rw [projectivePowerMap_mk, Submodule.Quotient.mk_eq_zero]
    change (x * y) ^ (m + n - m) * q ∈
      twoPowerIdeal x y (m + n + 1) (m + n + 1)
    simpa only [Nat.add_sub_cancel_left,
      show m + n + 1 = m + 1 + n by omega] using hn

/-- Under regularity, nonmembership at the original level detects nonzero Čech classes. -/
theorem projectiveFraction_eq_zero_iff_of_regular {x y : A}
    (h : ProjectiveRegularPair x y) (q : A) (m : ℕ) :
    projectiveFraction (k := k) x y m q = 0 ↔
      q ∈ twoPowerIdeal x y (m + 1) (m + 1) := by
  rw [projectiveFraction_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    exact (twoPowerIdeal_cancel_iterate h _ _ n q).mp hn
  · intro hq
    exact ⟨0, by simpa using hq⟩

end Fractions

section GradedReduction

variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]

/-- Homogeneous pieces of a graded algebra and two degree-one operators.
An actual graded algebra supplies these fields by homogeneous multiplication. -/
structure ProjectiveGradedPieces (k : Type u) [Field k]
    (A : Type v) [CommRing A] [Algebra k A] (x y : A) where
  piece : ℕ → Submodule k A
  mul_x : ∀ n q, q ∈ piece n → x * q ∈ piece (n + 1)
  mul_y : ∀ n q, q ∈ piece n → y * q ∈ piece (n + 1)

variable {x y : A} (G : ProjectiveGradedPieces k A x y)

/-- High-degree vanishing in the Artinian reduction, in homogeneous division form.
It says `(A/(x,y))_n=0` for `n>s`, with homogeneous primitives. -/
def ProjectiveGradedPieces.ArtinianAbove (s : ℕ) : Prop :=
  ∀ n, s < n + 1 → ∀ q ∈ G.piece (n + 1),
    ∃ r ∈ G.piece n, ∃ t ∈ G.piece n, q = x * r + y * t

/-- Multiplication by a common denominator has the expected homogeneous degree. -/
theorem ProjectiveGradedPieces.mul_xy_pow (n m : ℕ) (q : A) (hq : q ∈ G.piece n) :
    (x * y) ^ m * q ∈ G.piece (n + 2 * m) := by
  induction m with
  | zero => simpa using hq
  | succ m ih =>
    have ht := G.mul_x _ _ (G.mul_y _ _ ih)
    have hn : n + 2 * (m + 1) = (n + 2 * m + 1) + 1 := by omega
    rw [hn]
    convert ht using 1
    rw [pow_succ]
    ring

lemma twoPowerIdeal_mul_x (a b : ℕ) {q : A} (hq : q ∈ twoPowerIdeal x y a b) :
    x * q ∈ twoPowerIdeal x y (a + 1) b := by
  obtain ⟨r, t, rfl⟩ := mem_twoPowerIdeal.mp hq
  exact mem_twoPowerIdeal.mpr ⟨r, x * t, by rw [pow_succ]; ring⟩

lemma twoPowerIdeal_mul_y (a b : ℕ) {q : A} (hq : q ∈ twoPowerIdeal x y a b) :
    y * q ∈ twoPowerIdeal x y a (b + 1) := by
  obtain ⟨r, t, rfl⟩ := mem_twoPowerIdeal.mp hq
  exact mem_twoPowerIdeal.mpr ⟨y * r, t, by rw [pow_succ]; ring⟩

/-- Cancellation when only the first denominator power is raised. -/
theorem twoPowerIdeal_cancel_x (h : ProjectiveRegularPair x y) (a b : ℕ) (q : A) :
    x * q ∈ twoPowerIdeal x y (a + 1) b ↔ q ∈ twoPowerIdeal x y a b := by
  constructor
  · intro hq
    apply (twoPowerIdeal_cancel h a b q).mp
    convert twoPowerIdeal_mul_y (a + 1) b hq using 1
    ring
  · exact twoPowerIdeal_mul_x a b

/-- Cancellation when only the second denominator power is raised. -/
theorem twoPowerIdeal_cancel_y (h : ProjectiveRegularPair x y) (a b : ℕ) (q : A) :
    y * q ∈ twoPowerIdeal x y a (b + 1) ↔ q ∈ twoPowerIdeal x y a b := by
  constructor
  · intro hq
    apply (twoPowerIdeal_cancel h a b q).mp
    convert twoPowerIdeal_mul_x a (b + 1) hq using 1
    ring
  · exact twoPowerIdeal_mul_y a b

/-- Independent increases of either denominator exponent are injective too. -/
theorem twoPowerIdeal_cancel_rectangular (h : ProjectiveRegularPair x y)
    (a b r t : ℕ) (q : A) :
    x ^ r * y ^ t * q ∈ twoPowerIdeal x y (a + r) (b + t) ↔
      q ∈ twoPowerIdeal x y a b := by
  have hxpow : ∀ n b q, x ^ n * q ∈ twoPowerIdeal x y (a + n) b ↔
      q ∈ twoPowerIdeal x y a b := by
    intro n b q
    induction n generalizing q with
    | zero => simp
    | succ n ih =>
      rw [show a + (n + 1) = (a + n) + 1 by omega,
        show x ^ (n + 1) * q = x * (x ^ n * q) by rw [pow_succ]; ring,
        twoPowerIdeal_cancel_x h, ih]
  have hypow : ∀ n q, y ^ n * q ∈ twoPowerIdeal x y a (b + n) ↔
      q ∈ twoPowerIdeal x y a b := by
    intro n q
    induction n generalizing q with
    | zero => simp
    | succ n ih =>
      rw [show b + (n + 1) = (b + n) + 1 by omega,
        show y ^ (n + 1) * q = y * (y ^ n * q) by rw [pow_succ]; ring,
        twoPowerIdeal_cancel_y h, ih]
  rw [mul_assoc, hxpow, hypow]

/-- An asymmetric fraction `q/(x^a*y^b)`, expressed at the cofinal diagonal
denominator level `a+b+1`. Exponent zero is permitted. -/
def projectiveFractionPair (x y : A) (a b : ℕ) :
    A →ₗ[k] ProjectiveFractions (k := k) x y :=
  (projectiveFraction x y (a + b)).comp (LinearMap.mulLeft k (x ^ (b + 1) * y ^ (a + 1)))

/-- The regular-sequence criterion for arbitrary, independently chosen exponents. -/
theorem projectiveFractionPair_eq_zero_iff (h : ProjectiveRegularPair x y)
    (a b : ℕ) (q : A) :
    projectiveFractionPair (k := k) x y a b q = 0 ↔ q ∈ twoPowerIdeal x y a b := by
  change projectiveFraction (k := k) x y (a + b)
    (x ^ (b + 1) * y ^ (a + 1) * q) = 0 ↔ _
  rw [projectiveFraction_eq_zero_iff_of_regular h]
  simpa only [show a + (b + 1) = a + b + 1 by omega,
    show b + (a + 1) = a + b + 1 by omega] using
    twoPowerIdeal_cancel_rectangular h a b (b + 1) (a + 1) q

/-- Raising only the first denominator exponent leaves the fraction unchanged. -/
theorem projectiveFractionPair_raise_x (a b : ℕ) (q : A) :
    projectiveFractionPair (k := k) x y (a + 1) b (x * q) =
      projectiveFractionPair x y a b q := by
  change projectiveFraction x y ((a + 1) + b)
    (x ^ (b + 1) * y ^ (a + 1 + 1) * (x * q)) =
      projectiveFraction x y (a + b) (x ^ (b + 1) * y ^ (a + 1) * q)
  have he : x ^ (b + 1) * y ^ (a + 1 + 1) * (x * q) =
      (x * y) ^ ((a + 1 + b) - (a + b)) * (x ^ (b + 1) * y ^ (a + 1) * q) := by
    rw [show (a + 1 + b) - (a + b) = 1 by omega, pow_one, pow_succ y (a + 1)]
    ring
  rw [he]
  exact projectiveFraction_raise x y _ _ _ (by omega)

/-- Raising only the second denominator exponent leaves the fraction unchanged. -/
theorem projectiveFractionPair_raise_y (a b : ℕ) (q : A) :
    projectiveFractionPair (k := k) x y a (b + 1) (y * q) =
      projectiveFractionPair x y a b q := by
  change projectiveFraction x y (a + (b + 1))
    (x ^ (b + 1 + 1) * y ^ (a + 1) * (y * q)) =
      projectiveFraction x y (a + b) (x ^ (b + 1) * y ^ (a + 1) * q)
  have he : x ^ (b + 1 + 1) * y ^ (a + 1) * (y * q) =
      (x * y) ^ ((a + (b + 1)) - (a + b)) * (x ^ (b + 1) * y ^ (a + 1) * q) := by
    rw [show (a + (b + 1)) - (a + b) = 1 by omega, pow_one, pow_succ x (b + 1)]
    ring
  rw [he]
  exact projectiveFraction_raise x y _ _ _ (by omega)

/-- Homogeneous division at the top degree of every power reduction.
This uses only high-degree vanishing, without regularity or a dimension assumption. -/
theorem ProjectiveGradedPieces.reduce_top {s : ℕ} (h : G.ArtinianAbove s)
    (a b : ℕ) (q : A) (hq : q ∈ G.piece (s + a + b)) :
    ∃ r ∈ G.piece s,
      q - x ^ a * y ^ b * r ∈ twoPowerIdeal x y (a + 1) (b + 1) := by
  induction a generalizing b q with
  | zero =>
    induction b generalizing q with
    | zero => exact ⟨q, by simpa using hq, by simp⟩
    | succ b ih =>
      obtain ⟨r, hr, t, ht, he⟩ := h (s + b) (by omega) q (by
        simpa only [Nat.add_zero, Nat.add_assoc] using hq)
      obtain ⟨w, hw, htw⟩ := ih t (by simpa using ht)
      refine ⟨w, hw, ?_⟩
      have hx : x * r ∈ twoPowerIdeal x y 1 (b + 1 + 1) :=
        mem_twoPowerIdeal.mpr ⟨r, 0, by simp⟩
      have hy := twoPowerIdeal_mul_y 1 (b + 1) htw
      convert (twoPowerIdeal x y 1 (b + 1 + 1)).add_mem hx hy using 1
      · simp only [he, pow_zero, pow_succ]
        ring
  | succ a iha =>
    induction b generalizing q with
    | zero =>
      obtain ⟨r, hr, t, ht, he⟩ := h (s + a) (by omega) q (by
        simpa only [Nat.add_zero, Nat.add_assoc] using hq)
      obtain ⟨w, hw, hrw⟩ := iha 0 r (by simpa using hr)
      refine ⟨w, hw, ?_⟩
      have hx := twoPowerIdeal_mul_x (a + 1) 1 hrw
      have hy : y * t ∈ twoPowerIdeal x y (a + 1 + 1) 1 :=
        mem_twoPowerIdeal.mpr ⟨0, t, by simp⟩
      convert (twoPowerIdeal x y (a + 1 + 1) 1).add_mem hx hy using 1
      · simp only [he, pow_zero, pow_succ]
        ring
    | succ b ihb =>
      obtain ⟨r, hr, t, ht, he⟩ := h (s + (a + 1) + b) (by omega) q (by
        simpa only [Nat.add_assoc] using hq)
      obtain ⟨w, hw, hrw⟩ := iha (b + 1) r (by
        simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hr)
      obtain ⟨z, hz, htz⟩ := ihb t ht
      refine ⟨w + z, (G.piece s).add_mem hw hz, ?_⟩
      have hx := twoPowerIdeal_mul_x (a + 1) (b + 1 + 1) hrw
      have hy := twoPowerIdeal_mul_y (a + 1 + 1) (b + 1) htz
      convert (twoPowerIdeal x y (a + 1 + 1) (b + 1 + 1)).add_mem hx hy using 1
      rw [he, pow_succ, pow_succ]
      ring

/-- The power reduction vanishes in every degree strictly above its shifted top. -/
theorem ProjectiveGradedPieces.vanish_above_power_top {s : ℕ} (h : G.ArtinianAbove s)
    (n a b : ℕ) (q : A) (hq : q ∈ G.piece (s + n + 1 + a + b)) :
    q ∈ twoPowerIdeal x y (a + 1) (b + 1) := by
  have h' : G.ArtinianAbove (s + n + 1) := fun t ht ↦ h t (by omega)
  obtain ⟨r, hr, hqr⟩ := G.reduce_top h' a b q hq
  obtain ⟨u, _, v, _, he⟩ := h (s + n) (by omega) r hr
  have hrt : x ^ a * y ^ b * r ∈ twoPowerIdeal x y (a + 1) (b + 1) := by
    apply mem_twoPowerIdeal.mpr
    refine ⟨y ^ b * u, x ^ a * v, ?_⟩
    rw [he, pow_succ, pow_succ]
    ring
  simpa only [sub_add_cancel] using (twoPowerIdeal x y (a + 1) (b + 1)).add_mem hqr hrt

/-- Algebraic degree-`d` two-open Čech cohomology, inside the fraction direct limit.
The generator indexed by `m` has numerator degree `d+2*(m+1)`. -/
abbrev ProjTwoOpenH1 (d : ℕ) : Submodule k (ProjectiveFractions (k := k) x y) :=
  Submodule.span k {z | ∃ m q, q ∈ G.piece (d + 2 * (m + 1)) ∧
    z = projectiveFraction x y m q}

/-- A homogeneous fraction as a class in the degree-`d` Čech module. -/
def projTwoOpenClass (d m : ℕ) (q : G.piece (d + 2 * (m + 1))) : ProjTwoOpenH1 G d :=
  ⟨projectiveFraction x y m q,
    Submodule.subset_span ⟨m, q, q.property, rfl⟩⟩

/-- The regular-sequence nonvanishing criterion for homogeneous projective fractions. -/
theorem projTwoOpenH1_injective_of_regular (h : ProjectiveRegularPair x y)
    (d m : ℕ) (q : G.piece (d + 2 * (m + 1))) :
    projTwoOpenClass G d m q ≠ 0 ↔
      (q : A) ∉ twoPowerIdeal x y (m + 1) (m + 1) := by
  rw [ne_eq, Subtype.ext_iff]
  exact not_congr (projectiveFraction_eq_zero_iff_of_regular h q m)

/-- The homogeneous numerator boundary submodule at a fixed denominator level. -/
def projectiveLevelBoundary (d m : ℕ) : Submodule k (G.piece (d + 2 * (m + 1))) :=
  ((twoPowerIdeal x y (m + 1) (m + 1)).restrictScalars k).comap
    (G.piece (d + 2 * (m + 1))).subtype

/-- A fixed-degree piece of the quotient by the two denominator powers. -/
abbrev ProjectiveLevel (d m : ℕ) :=
  G.piece (d + 2 * (m + 1)) ⧸ projectiveLevelBoundary G d m

instance projectiveLevelAddCommGroup (d m : ℕ) : AddCommGroup (ProjectiveLevel G d m) :=
  inferInstanceAs (AddCommGroup
    (G.piece (d + 2 * (m + 1)) ⧸ projectiveLevelBoundary G d m))

/-- Taking the Čech class of a homogeneous numerator is linear. -/
def projTwoOpenNumerator (d m : ℕ) :
    G.piece (d + 2 * (m + 1)) →ₗ[k] ProjTwoOpenH1 G d where
  toFun := projTwoOpenClass G d m
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- A numerator in the sum of the two power ideals is a Čech coboundary. -/
def projTwoOpenLevel (d m : ℕ) : ProjectiveLevel G d m →ₗ[k] ProjTwoOpenH1 G d :=
  by
    refine (projectiveLevelBoundary G d m).liftQ
      (M₂ := ProjTwoOpenH1 G d) (projTwoOpenNumerator G d m) ?_
    intro q hq
    change projTwoOpenClass G d m q = 0
    apply Subtype.ext
    change projectiveFraction (k := k) x y m q = 0
    apply (projectiveFraction_eq_zero_iff x y q m).mpr
    exact ⟨0, by simpa using (show (q : A) ∈ twoPowerIdeal x y (m + 1) (m + 1) from hq)⟩

/-- Each Artinian power quotient injects into Čech cohomology under regularity. -/
theorem projTwoOpenLevel_injective (h : ProjectiveRegularPair x y) (d m : ℕ) :
    Function.Injective (projTwoOpenLevel G d m) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro q hq
  induction q using Submodule.Quotient.induction_on with
  | _ q =>
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    apply (projectiveFraction_eq_zero_iff_of_regular (k := k) h q m).mp
    exact congrArg Subtype.val hq

/-- The actual homogeneous numerator map when both denominator powers are raised. -/
def projectiveNumeratorRaise (d i j : ℕ) (hij : i ≤ j) :
    G.piece (d + 2 * (i + 1)) →ₗ[k] G.piece (d + 2 * (j + 1)) where
  toFun q := ⟨(x * y) ^ (j - i) * q, by
    convert G.mul_xy_pow _ (j - i) q q.property using 1
    congr 1
    omega⟩
  map_add' q r := Subtype.ext (mul_add _ _ _)
  map_smul' c q := Subtype.ext (by simp only [SetLike.val_smul, mul_smul_comm, RingHom.id_apply])

/-- Denominator raising on the homogeneous power quotients. -/
def projectiveLevelRaise (d i j : ℕ) (hij : i ≤ j) :
    ProjectiveLevel G d i →ₗ[k] ProjectiveLevel G d j := by
  refine Submodule.mapQ _ _ (projectiveNumeratorRaise G d i j hij) ?_
  intro q hq
  change (x * y) ^ (j - i) * (q : A) ∈ twoPowerIdeal x y (j + 1) (j + 1)
  have hz : (Submodule.Quotient.mk (q : A) :
      ProjectivePowerQuotient (k := k) x y i) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hq
  have he := congrArg (projectivePowerMap (k := k) x y i j hij) hz
  rw [projectivePowerMap_mk, map_zero, Submodule.Quotient.mk_eq_zero] at he
  exact he

/-- Raising the denominator preserves the projective Čech class. -/
theorem projTwoOpenLevel_raise (d i j : ℕ) (hij : i ≤ j) (q : ProjectiveLevel G d i) :
    projTwoOpenLevel G d j (projectiveLevelRaise G d i j hij q) =
      projTwoOpenLevel G d i q := by
  induction q using Submodule.Quotient.induction_on with
  | _ q => exact Subtype.ext (projectiveFraction_raise x y q i j hij)

instance projectiveGradedSystem (d : ℕ) : DirectedSystem (ProjectiveLevel G d)
    (fun i j hij ↦ projectiveLevelRaise G d i j hij) where
  map_self {i} q := by
    induction q using Submodule.Quotient.induction_on with
    | _ q =>
      apply congrArg Submodule.Quotient.mk
      apply Subtype.ext
      change (x * y) ^ (i - i) * (q : A) = q
      simp
  map_map {l j i} hij hjl q := by
    induction q using Submodule.Quotient.induction_on with
    | _ q =>
      apply congrArg Submodule.Quotient.mk
      apply Subtype.ext
      change (x * y) ^ (l - j) * ((x * y) ^ (j - i) * (q : A)) =
        (x * y) ^ (l - i) * q
      rw [← mul_assoc, ← pow_add]
      congr 2
      omega

/-- The direct limit of the degree-`d+2*m` pieces of the power quotients. -/
abbrev ProjectiveGradedDirectLimit (d : ℕ) :=
  DirectLimit (ProjectiveLevel G d) (fun i j hij ↦ projectiveLevelRaise G d i j hij)

instance projectiveGradedDirectLimitAddCommGroup (d : ℕ) :
    AddCommGroup (ProjectiveGradedDirectLimit G d) := inferInstance

/-- The canonical map from the graded power-quotient direct limit to fractions. -/
def projectiveGradedLimitMap (d : ℕ) : ProjectiveGradedDirectLimit G d →ₗ[k] ProjTwoOpenH1 G d :=
  DirectLimit.Module.lift k ℕ _ _ (projTwoOpenLevel G d)
    (fun i j hij q ↦ projTwoOpenLevel_raise G d i j hij q)

/-- Every homogeneous projective class comes from a finite denominator level. -/
theorem projectiveGradedLimitMap_surjective (d : ℕ) :
    Function.Surjective (projectiveGradedLimitMap G d) := by
  let f := (ProjTwoOpenH1 G d).subtype.comp (projectiveGradedLimitMap G d)
  have hle : ProjTwoOpenH1 G d ≤ LinearMap.range f := by
    apply Submodule.span_le.mpr
    rintro z ⟨m, q, hq, rfl⟩
    exact ⟨DirectLimit.Module.of k ℕ _ _ m (Submodule.Quotient.mk ⟨q, hq⟩), rfl⟩
  intro z
  obtain ⟨q, hq⟩ := hle z.property
  exact ⟨q, Subtype.ext hq⟩

/-- Under regularity the homogeneous direct-limit description is a linear equivalence. -/
def projectiveGradedDirectLimitEquiv (hreg : ProjectiveRegularPair x y) (d : ℕ) :
    ProjectiveGradedDirectLimit G d ≃ₗ[k] ProjTwoOpenH1 G d := by
  refine LinearEquiv.ofBijective (projectiveGradedLimitMap G d)
    ⟨?_, projectiveGradedLimitMap_surjective G d⟩
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro z hz
  induction z using DirectLimit.induction with
  | _ m q =>
    have hq : q = 0 := (projTwoOpenLevel_injective G hreg d m) (by
      exact hz.trans (map_zero _).symm)
    change DirectLimit.Module.of k ℕ _ _ m q = 0
    rw [hq, map_zero]

/-- High-degree Artinian vanishing makes the first top piece generate all of `H¹`. -/
theorem projTwoOpenLevel_zero_surjective (d : ℕ) (h : G.ArtinianAbove (d + 2)) :
    Function.Surjective (projTwoOpenLevel G d 0) := by
  let f : G.piece (d + 2) →ₗ[k] ProjectiveFractions (k := k) x y :=
    (projectiveFraction x y 0).comp (G.piece (d + 2)).subtype
  have hle : ProjTwoOpenH1 G d ≤ LinearMap.range f := by
    apply Submodule.span_le.mpr
    rintro z ⟨m, q, hq, rfl⟩
    obtain ⟨r, hr, he⟩ := G.reduce_top h m m q (by
      convert hq using 1
      congr 1
      omega)
    refine ⟨⟨r, hr⟩, ?_⟩
    change projectiveFraction x y 0 r = projectiveFraction x y m q
    have hz : projectiveFraction (k := k) x y m
        (q - (x * y) ^ m * r) = 0 := by
      apply (projectiveFraction_eq_zero_iff x y _ m).mpr
      refine ⟨0, ?_⟩
      simpa only [pow_zero, one_mul, Nat.add_zero, mul_pow, mul_assoc] using he
    rw [map_sub, sub_eq_zero] at hz
    rw [hz]
    exact (projectiveFraction_raise x y r 0 m (by omega)).symm
  intro z
  obtain ⟨r, hr⟩ := hle z.property
  exact ⟨Submodule.Quotient.mk r, Subtype.ext hr⟩

/-- The Artinian top piece bounds projective Čech cohomology by one dimension. -/
theorem projTwoOpenH1_finrank_le_one (d : ℕ) (h : G.ArtinianAbove (d + 2))
    (hdim : Module.finrank k (ProjectiveLevel G d 0) = 1) :
    Module.finrank k (ProjTwoOpenH1 G d) ≤ 1 := by
  have : FiniteDimensional k (ProjectiveLevel G d 0) :=
    FiniteDimensional.of_finrank_eq_succ hdim
  simpa only [hdim] using
    (LinearMap.finrank_le_finrank_of_surjective (projTwoOpenLevel_zero_surjective G d h))

/-- Finiteness is also a consequence of Artinian top-degree vanishing and dimension. -/
theorem projTwoOpenH1_finiteDimensional (d : ℕ) (h : G.ArtinianAbove (d + 2))
    (hdim : Module.finrank k (ProjectiveLevel G d 0) = 1) :
    FiniteDimensional k (ProjTwoOpenH1 G d) := by
  have : FiniteDimensional k (ProjectiveLevel G d 0) :=
    FiniteDimensional.of_finrank_eq_succ hdim
  exact Module.Finite.of_surjective (projTwoOpenLevel G d 0)
    (projTwoOpenLevel_zero_surjective G d h)

/-- Under regularity the initial Artinian top piece is exactly projective `H¹`. -/
def projectiveTopEquiv (hreg : ProjectiveRegularPair x y) (d : ℕ)
    (h : G.ArtinianAbove (d + 2)) : ProjectiveLevel G d 0 ≃ₗ[k] ProjTwoOpenH1 G d :=
  LinearEquiv.ofBijective (projTwoOpenLevel G d 0)
    ⟨projTwoOpenLevel_injective G hreg d 0, projTwoOpenLevel_zero_surjective G d h⟩

/-- Every positive denominator level represents every projective class in the top degree. -/
theorem projTwoOpenLevel_surjective (d : ℕ) (h : G.ArtinianAbove (d + 2)) (m : ℕ) :
    Function.Surjective (projTwoOpenLevel G d m) := by
  intro z
  obtain ⟨q, rfl⟩ := projTwoOpenLevel_zero_surjective G d h z
  exact ⟨projectiveLevelRaise G d 0 m (by omega) q,
    projTwoOpenLevel_raise G d 0 m (by omega) q⟩

/-- The top piece of each power quotient is isomorphic to projective cohomology. -/
def projectiveLevelEquiv (hreg : ProjectiveRegularPair x y) (d : ℕ)
    (h : G.ArtinianAbove (d + 2)) (m : ℕ) :
    ProjectiveLevel G d m ≃ₗ[k] ProjTwoOpenH1 G d :=
  LinearEquiv.ofBijective (projTwoOpenLevel G d m)
    ⟨projTwoOpenLevel_injective G hreg d m, projTwoOpenLevel_surjective G d h m⟩

/-- The top-degree transition is an isomorphism; its map really multiplies by `x*y`. -/
def projectiveLevelRaiseEquiv (hreg : ProjectiveRegularPair x y) (d : ℕ)
    (h : G.ArtinianAbove (d + 2)) (i j : ℕ) (_hij : i ≤ j) :
    ProjectiveLevel G d i ≃ₗ[k] ProjectiveLevel G d j :=
  (projectiveLevelEquiv G hreg d h i).trans (projectiveLevelEquiv G hreg d h j).symm

theorem projectiveLevelRaiseEquiv_apply (hreg : ProjectiveRegularPair x y) (d : ℕ)
    (h : G.ArtinianAbove (d + 2)) (i j : ℕ) (hij : i ≤ j)
    (q : ProjectiveLevel G d i) :
    projectiveLevelRaiseEquiv G hreg d h i j hij q = projectiveLevelRaise G d i j hij q := by
  apply (projectiveLevelEquiv G hreg d h j).injective
  change projectiveLevelEquiv G hreg d h j
    ((projectiveLevelEquiv G hreg d h j).symm (projectiveLevelEquiv G hreg d h i q)) = _
  rw [LinearEquiv.apply_symm_apply]
  exact (projTwoOpenLevel_raise G d i j hij q).symm

/-- Regularity and a one-dimensional Artinian top give a one-dimensional `H¹`. -/
theorem projTwoOpenH1_finrank_eq_one (hreg : ProjectiveRegularPair x y) (d : ℕ)
    (h : G.ArtinianAbove (d + 2))
    (hdim : Module.finrank k (ProjectiveLevel G d 0) = 1) :
    Module.finrank k (ProjTwoOpenH1 G d) = 1 := by
  rw [← (projectiveTopEquiv G hreg d h).finrank_eq, hdim]

/-- Every power reduction has a one-dimensional top, with the shifted socle degree. -/
theorem projectiveLevel_finrank_eq_one (hreg : ProjectiveRegularPair x y) (d : ℕ)
    (h : G.ArtinianAbove (d + 2))
    (hdim : Module.finrank k (ProjectiveLevel G d 0) = 1) (m : ℕ) :
    Module.finrank k (ProjectiveLevel G d m) = 1 := by
  rw [(projectiveLevelEquiv G hreg d h m).finrank_eq]
  exact projTwoOpenH1_finrank_eq_one G hreg d h hdim

/-- An Artinian functional vanishing on the numerator boundary descends linearly. -/
def artinianLevelTrace (d m : ℕ)
    (lam : G.piece (d + 2 * (m + 1)) →ₗ[k] k)
    (hlam : projectiveLevelBoundary G d m ≤ LinearMap.ker lam) :
    ProjectiveLevel G d m →ₗ[k] k := (projectiveLevelBoundary G d m).liftQ lam hlam

/-- A socle functional defines a projective residue by the proved top-piece equivalence. -/
def artinianTrace (hreg : ProjectiveRegularPair x y) (d : ℕ)
    (h : G.ArtinianAbove (d + 2)) (lam : ProjectiveLevel G d 0 →ₗ[k] k) :
    ProjTwoOpenH1 G d →ₗ[k] k := lam.comp (projectiveTopEquiv G hreg d h).symm.toLinearMap

@[simp]
theorem artinianTrace_level_zero (hreg : ProjectiveRegularPair x y) (d : ℕ)
    (h : G.ArtinianAbove (d + 2)) (lam : ProjectiveLevel G d 0 →ₗ[k] k)
    (q : ProjectiveLevel G d 0) :
    artinianTrace G hreg d h lam (projTwoOpenLevel G d 0 q) = lam q :=
  congrArg lam ((projectiveTopEquiv G hreg d h).symm_apply_apply q)

/-- Socle traces at higher denominator powers are forced by the top-piece equivalences. -/
def artinianTraceAtLevel (hreg : ProjectiveRegularPair x y) (d : ℕ)
    (h : G.ArtinianAbove (d + 2)) (lam : ProjectiveLevel G d 0 →ₗ[k] k) (m : ℕ) :
    ProjectiveLevel G d m →ₗ[k] k :=
  (artinianTrace G hreg d h lam).comp (projTwoOpenLevel G d m)

/-- Compatibility of the socle trace with raising denominator powers. -/
theorem artinianTraceAtLevel_raise (hreg : ProjectiveRegularPair x y) (d : ℕ)
    (h : G.ArtinianAbove (d + 2)) (lam : ProjectiveLevel G d 0 →ₗ[k] k)
    (i j : ℕ) (hij : i ≤ j) (q : ProjectiveLevel G d i) :
    artinianTraceAtLevel G hreg d h lam j (projectiveLevelRaise G d i j hij q) =
      artinianTraceAtLevel G hreg d h lam i q :=
  congrArg (artinianTrace G hreg d h lam) (projTwoOpenLevel_raise G d i j hij q)

end GradedReduction

section OneDimensionalTrace

variable {k : Type u} [Field k] {H : Type v} [AddCommGroup H] [Module k H]

/-- A nonzero functional on a one-dimensional vector space detects every nonzero vector. -/
theorem nonzero_functional_ne_zero_of_finrank_one (hdim : Module.finrank k H = 1)
    (tau : H →ₗ[k] k) (htau : ∃ w, tau w ≠ 0) {z : H} (hz : z ≠ 0) : tau z ≠ 0 := by
  obtain ⟨w, hw⟩ := htau
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one hdim hz w
  intro he
  apply hw
  rw [map_smul, he, smul_zero]

/-- Such a trace is a linear isomorphism, without choosing a normalization. -/
def nonzeroFunctionalEquivOfFinrankOne (hdim : Module.finrank k H = 1)
    (tau : H →ₗ[k] k) (htau : ∃ w, tau w ≠ 0) : H ≃ₗ[k] k :=
  LinearEquiv.ofBijective tau ⟨by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro z hz
    by_contra h
    exact nonzero_functional_ne_zero_of_finrank_one hdim tau htau h hz,
    by
      obtain ⟨w, hw⟩ := htau
      intro c
      exact ⟨(c / tau w) • w, by simp [hw]⟩⟩

end OneDimensionalTrace

section CompatibleDescent

variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
variable {T : Type*} [AddCommGroup T] [Module k T]

/-- Universal descent of compatible numerator maps. The vanishing hypothesis is
exactly the finite-level coboundary condition; the compatibility hypothesis
identifies fractions after increasing their denominator powers. -/
def projectiveFractionsLift (x y : A) (f : ℕ → A →ₗ[k] T)
    (hzero : ∀ m q, q ∈ twoPowerIdeal x y (m + 1) (m + 1) → f m q = 0)
    (hraise : ∀ i j, i ≤ j → ∀ q, f j ((x * y) ^ (j - i) * q) = f i q) :
    ProjectiveFractions (k := k) x y →ₗ[k] T := by
  let g : ∀ m, ProjectivePowerQuotient (k := k) x y m →ₗ[k] T := fun m ↦
    ((twoPowerIdeal x y (m + 1) (m + 1)).restrictScalars k).liftQ (f m)
      (fun q hq ↦ hzero m q hq)
  refine DirectLimit.Module.lift k ℕ _ _ g ?_
  intro i j hij q
  induction q using Submodule.Quotient.induction_on with
  | _ q => exact hraise i j hij q

@[simp]
theorem projectiveFractionsLift_fraction (x y : A) (f : ℕ → A →ₗ[k] T)
    (hzero : ∀ m q, q ∈ twoPowerIdeal x y (m + 1) (m + 1) → f m q = 0)
    (hraise : ∀ i j, i ≤ j → ∀ q, f j ((x * y) ^ (j - i) * q) = f i q)
    (m : ℕ) (q : A) :
    projectiveFractionsLift x y f hzero hraise (projectiveFraction x y m q) = f m q :=
  rfl

end CompatibleDescent

section ResolutionComparison

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]
variable {x y : A} (G : ProjectiveGradedPieces k A x y) (d : ℕ)
variable {C : Scheme.{u}} (sC : C ⟶ Spec (CommRingCat.of k))
variable (V : FinAffineCover C) (p : ℕ)

/-- Chain-lift certificate for a resolution/adjunction comparison.

For a resolution ending in `S(-t)` over `k[x₀,…,x_N]`, adjunction supplies
degree `d=t-(N+1)`. The maps here must be constructed with that canonical
generator: a twist count alone does not identify a cocycle or normalize a trace.
The two identities are finite chain-lift identities, modulo actual boundaries.
In the six-variable, final-twist-twelve case the required degree is `6`.
-/
structure ProjectiveResolutionComparison where
  toProjective : (cechFormComplex sC V p).cycles 1 →ₗ[k] ProjTwoOpenH1 G d
  boundary : (cechFormComplex sC V p).boundariesInCycles 1 ≤ LinearMap.ker toProjective
  lift : ProjTwoOpenH1 G d →ₗ[k] (cechFormComplex sC V p).cycles 1
  toProjective_lift : ∀ z, toProjective (lift z) = z
  lift_toProjective : ∀ c, c - lift (toProjective c) ∈
    (cechFormComplex sC V p).boundariesInCycles 1

namespace ProjectiveResolutionComparison

variable {G d sC V p}
variable (E : ProjectiveResolutionComparison G d sC V p)

/-- Descend the chain-level resolution comparison to the existing coherent Čech module. -/
def toH : H_cech sC V p 1 →ₗ[k] ProjTwoOpenH1 G d :=
  ((cechFormComplex sC V p).boundariesInCycles 1).liftQ E.toProjective E.boundary

/-- The inverse sends a projective class to its chain lift and then takes its Čech class. -/
def fromH : ProjTwoOpenH1 G d →ₗ[k] H_cech sC V p 1 :=
  ((cechFormComplex sC V p).boundariesInCycles 1).mkQ.comp E.lift

/-- The certified resolution comparison is an actual linear equivalence. -/
def equiv : H_cech sC V p 1 ≃ₗ[k] ProjTwoOpenH1 G d where
  __ := E.toH
  invFun := E.fromH
  left_inv c := by
    induction c using Submodule.Quotient.induction_on with
    | _ c =>
      apply (Submodule.Quotient.eq _).mpr
      change E.lift (E.toProjective c) - c ∈ _
      simpa only [neg_sub] using
        ((cechFormComplex sC V p).boundariesInCycles 1).neg_mem
          (E.lift_toProjective c)
  right_inv := E.toProjective_lift

@[simp]
theorem equiv_mkH (c : cechObj sC V.open_ p 1)
    (hc : cechDiff sC V.open_ p 1 c = 0) :
    E.equiv ((cechFormComplex sC V p).mkH 1 c hc) = E.toProjective ⟨c, hc⟩ := rfl

end ProjectiveResolutionComparison

end ResolutionComparison

section TraceDetection

variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
variable {x y : A} (G : ProjectiveGradedPieces k A x y)

/-- A nonzero trace detects precisely the nonzero Artinian numerator classes. -/
theorem projective_trace_ne_zero_iff (hreg : ProjectiveRegularPair x y) (d : ℕ)
    (h : G.ArtinianAbove (d + 2))
    (hdim : Module.finrank k (ProjectiveLevel G d 0) = 1)
    (tau : ProjTwoOpenH1 G d →ₗ[k] k) (htau : ∃ z, tau z ≠ 0)
    (m : ℕ) (q : G.piece (d + 2 * (m + 1))) :
    tau (projTwoOpenClass G d m q) ≠ 0 ↔
      (q : A) ∉ twoPowerIdeal x y (m + 1) (m + 1) := by
  rw [← projTwoOpenH1_injective_of_regular G hreg d m q]
  constructor
  · intro hz he
    exact hz (by rw [he, map_zero])
  · exact nonzero_functional_ne_zero_of_finrank_one
      (projTwoOpenH1_finrank_eq_one G hreg d h hdim) tau htau

end TraceDetection

section LaurentCoefficient

variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
variable {x y : A} (G : ProjectiveGradedPieces k A x y)

/-- Laurent expansions of denominator-cleared numerators, with the exact
coefficient identities needed for projective residue descent.
The identities concern the actual coefficient of the supplied expansions. -/
structure ProjectiveLaurentCertificate (x y : A) where
  expand : ℕ → A →ₗ[k] LaurentSeries k
  regular_x : ∀ m q, (expand m (x ^ (m + 1) * q)).coeff (-1) = 0
  regular_y : ∀ m q, (expand m (y ^ (m + 1) * q)).coeff (-1) = 0
  raise : ∀ i j, i ≤ j → ∀ q,
    (expand j ((x * y) ^ (j - i) * q)).coeff (-1) = (expand i q).coeff (-1)

namespace ProjectiveLaurentCertificate

variable {G} (P : ProjectiveLaurentCertificate (k := k) x y)

/-- Extracting the Laurent residue is compatible with both chart coboundaries. -/
theorem residue_boundary (m : ℕ) (q : A) (hq : q ∈ twoPowerIdeal x y (m + 1) (m + 1)) :
    laurentRes k (P.expand m q) = 0 := by
  obtain ⟨r, t, rfl⟩ := mem_twoPowerIdeal.mp hq
  rw [map_add, map_add, laurentRes_apply, laurentRes_apply,
    P.regular_x, P.regular_y, add_zero]

/-- The projective Laurent coefficient residue, descended through actual fractions. -/
def fractionTrace : ProjectiveFractions (k := k) x y →ₗ[k] k :=
  projectiveFractionsLift x y (fun m ↦ (laurentRes k).comp (P.expand m))
    P.residue_boundary P.raise

/-- Restrict the Laurent coefficient trace to the prescribed homogeneous degree. -/
def trace (G : ProjectiveGradedPieces k A x y) (d : ℕ) : ProjTwoOpenH1 G d →ₗ[k] k :=
  P.fractionTrace.comp (ProjTwoOpenH1 G d).subtype

@[simp]
theorem trace_class (d m : ℕ) (q : G.piece (d + 2 * (m + 1))) :
    P.trace G d (projTwoOpenClass G d m q) = (P.expand m q).coeff (-1) := rfl

/-- High-degree vanishing identifies the Laurent trace with the Artinian trace
whose initial functional is its actual Laurent coefficient. -/
theorem trace_eq_artinianTrace (hreg : ProjectiveRegularPair x y) (d : ℕ)
    (h : G.ArtinianAbove (d + 2)) :
    P.trace G d = artinianTrace G hreg d h
      ((P.trace G d).comp (projTwoOpenLevel G d 0)) := by
  apply LinearMap.ext
  intro z
  obtain ⟨q, rfl⟩ := projTwoOpenLevel_zero_surjective G d h z
  exact (artinianTrace_level_zero G hreg d h
    ((P.trace G d).comp (projTwoOpenLevel G d 0)) q).symm

end ProjectiveLaurentCertificate

end LaurentCoefficient

section GenuineGrading

variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
variable (G : ℕ → Submodule k A) [GradedAlgebra G]
variable {x y : A} (hx : x ∈ G 1) (hy : y ∈ G 1)

/-- An internally graded algebra supplies the projective homogeneous-piece interface. -/
def ProjectiveGradedPieces.ofGrading : ProjectiveGradedPieces k A x y where
  piece := G
  mul_x n q hq := by
    simpa only [Nat.add_comm 1 n] using SetLike.mul_mem_graded hx hq
  mul_y n q hq := by
    simpa only [Nat.add_comm 1 n] using SetLike.mul_mem_graded hy hq

include hx hy

/-- For a genuine grading, ideal membership has homogeneous primitives of exactly
the required degrees. This identifies numerator coboundaries with the usual
graded Artinian quotient, rather than with an ungraded replacement. -/
theorem mem_twoPowerIdeal_homogeneous (d a b : ℕ) (q : A) (hq : q ∈ G (d + a + b)) :
    q ∈ twoPowerIdeal x y a b ↔
      ∃ r ∈ G (d + b), ∃ t ∈ G (d + a), q = x ^ a * r + y ^ b * t := by
  constructor
  · intro hmem
    obtain ⟨r, t, he⟩ := mem_twoPowerIdeal.mp hmem
    refine ⟨DirectSum.decompose G r (d + b), (DirectSum.decompose G r (d + b)).property,
      DirectSum.decompose G t (d + a), (DirectSum.decompose G t (d + a)).property, ?_⟩
    have hxa : x ^ a ∈ G a := by simpa using SetLike.pow_mem_graded a hx
    have hyb : y ^ b ∈ G b := by simpa using SetLike.pow_mem_graded b hy
    have hr : (DirectSum.decompose G (x ^ a * r) (d + a + b) : A) =
        x ^ a * DirectSum.decompose G r (d + b) := by
      rw [show d + a + b = a + (d + b) by omega]
      exact DirectSum.coe_decompose_mul_add_of_left_mem G hxa
    have ht : (DirectSum.decompose G (y ^ b * t) (d + a + b) : A) =
        y ^ b * DirectSum.decompose G t (d + a) := by
      rw [show d + a + b = b + (d + a) by omega]
      exact DirectSum.coe_decompose_mul_add_of_left_mem G hyb
    have hp := congrArg (GradedAlgebra.proj G (d + a + b)) he
    simpa only [map_add, GradedAlgebra.proj_apply,
      DirectSum.decompose_of_mem_same G hq, hr, ht] using hp
  · rintro ⟨r, _, t, _, he⟩
    exact mem_twoPowerIdeal.mpr ⟨r, t, he⟩

/-- The degree-`n` component of the Artinian reduction by the two linear forms. -/
abbrev ProjectiveArtinianPiece (n : ℕ) :=
  G n ⧸ ((twoPowerIdeal x y 1 1).restrictScalars k).comap (G n).subtype

/-- Actual homogeneous-component vanishing implies the division hypothesis used
in the projective dimension theorem. -/
theorem artinianAbove_of_graded_vanishing (s : ℕ)
    (hvanish : ∀ n, s < n → Subsingleton (ProjectiveArtinianPiece G (x := x) (y := y) n)) :
    (ProjectiveGradedPieces.ofGrading G hx hy).ArtinianAbove s := by
  intro n hn q hq
  have : Subsingleton (ProjectiveArtinianPiece G (x := x) (y := y) (n + 1)) :=
    hvanish (n + 1) hn
  have hz : (Submodule.Quotient.mk ⟨q, hq⟩ :
      ProjectiveArtinianPiece G (x := x) (y := y) (n + 1)) = 0 := Subsingleton.elim _ _
  have hmem : q ∈ twoPowerIdeal x y 1 1 := by
    have hm := (Submodule.Quotient.mk_eq_zero
      (((twoPowerIdeal x y 1 1).restrictScalars k).comap (G (n + 1)).subtype)).mp hz
    exact hm
  obtain ⟨r, t, he⟩ := mem_twoPowerIdeal.mp hmem
  refine ⟨DirectSum.decompose G r n, (DirectSum.decompose G r n).property,
    DirectSum.decompose G t n, (DirectSum.decompose G t n).property, ?_⟩
  have hr : (DirectSum.decompose G (x * r) (n + 1) : A) =
      x * DirectSum.decompose G r n := by
    rw [Nat.add_comm n 1]
    exact DirectSum.coe_decompose_mul_add_of_left_mem G hx
  have ht : (DirectSum.decompose G (y * t) (n + 1) : A) =
      y * DirectSum.decompose G t n := by
    rw [Nat.add_comm n 1]
    exact DirectSum.coe_decompose_mul_add_of_left_mem G hy
  have hp := congrArg (GradedAlgebra.proj G (n + 1)) he
  simpa only [pow_one, map_add, GradedAlgebra.proj_apply,
    DirectSum.decompose_of_mem_same G hq, hr, ht] using hp

/-- A one-dimensional Artinian top and vanishing above it give one-dimensional
projective Čech cohomology for an actual internally graded algebra. -/
theorem projTwoOpenH1_finrank_eq_one_of_graded_vanishing
    (hreg : ProjectiveRegularPair x y) (d : ℕ)
    (hvanish : ∀ n, d + 2 < n →
      Subsingleton (ProjectiveArtinianPiece G (x := x) (y := y) n))
    (hdim : Module.finrank k (ProjectiveArtinianPiece G (x := x) (y := y) (d + 2)) = 1) :
    Module.finrank k (ProjTwoOpenH1 (ProjectiveGradedPieces.ofGrading G hx hy) d) = 1 :=
  projTwoOpenH1_finrank_eq_one (ProjectiveGradedPieces.ofGrading G hx hy) hreg d
    (artinianAbove_of_graded_vanishing G hx hy (d + 2) hvanish) hdim

end GenuineGrading

section ScalarLinearity

variable {K L : Type u} [CommRing K] [Field L] [Algebra K L]
variable {C : Scheme.{u}} [C.IsSeparated]
variable {sC : C ⟶ Spec (CommRingCat.of K)} {U₀ Uinf : C.Opens}
variable {V : FinAffineCover C} {p : ℕ}
variable {T : Type u} [AddCommGroup T] [Module K T] [Module L T]
variable [Module L ((cechFormComplex sC V p).cycles 1)]
variable [Module L (H_cech sC V p 1)] [Module L (deRhamSec sC (U₀ ⊓ Uinf) p)]

/-- Extend the existing trace to the parameter field using local scalar identities.

The three hypotheses are, respectively, the action on cocycle classes, scalar
linearity of the overlap residue, and scalar compatibility of affine splittings.
They can be checked on local constants without changing `CurveTrace.lean`.
No scalar linearity of the descended trace is assumed.
-/
def TwoOpenResidue.mapHL (R : TwoOpenResidue sC U₀ Uinf p T)
    (hU₀ : IsAffineOpen U₀) (hUinf : IsAffineOpen Uinf)
    (hclass : ∀ (a : L) (c : (cechFormComplex sC V p).cycles 1),
      (Submodule.Quotient.mk (a • c) : H_cech sC V p 1) = a • Submodule.Quotient.mk c)
    (hres : ∀ (a : L) θ, R.residue (a • θ) = a • R.residue θ)
    (hlift : ∀ (a : L) (c : (cechFormComplex sC V p).cycles 1)
      (b : TwoOpenLift sC U₀ Uinf V.open_ p c.1),
      ∃ b' : TwoOpenLift sC U₀ Uinf V.open_ p (a • c).1, b'.θ₀inf = a • b.θ₀inf) :
    H_cech sC V p 1 →ₗ[L] T where
  toFun := R.mapH hU₀ hUinf V
  map_add' := map_add _
  map_smul' a z := by
    induction z using Submodule.Quotient.induction_on with
    | _ c =>
      let b := Classical.choice (exists_twoOpen_overlap_form sC hU₀ hUinf
        V.open_ V.isAffine V.covers p c.1 c.2)
      obtain ⟨b', hb'⟩ := hlift a c b
      change R.mapH hU₀ hUinf V (a • Submodule.Quotient.mk c) =
        a • R.mapH hU₀ hUinf V (Submodule.Quotient.mk c)
      rw [← hclass]
      calc
        R.mapH hU₀ hUinf V (Submodule.Quotient.mk (a • c)) = R.residue b'.θ₀inf :=
          R.onCycles_eq hU₀ hUinf V (a • c) b'
        _ = a • R.residue b.θ₀inf := by rw [hb', hres]
        _ = a • R.mapH hU₀ hUinf V (Submodule.Quotient.mk c) :=
          congrArg (a • ·) (R.onCycles_eq hU₀ hUinf V c b).symm

/-- Restricting the parameter-linear trace recovers the original base-linear trace. -/
theorem TwoOpenResidue.mapHL_restrictScalars
    [IsScalarTower K L T] [IsScalarTower K L (H_cech sC V p 1)]
    (R : TwoOpenResidue sC U₀ Uinf p T)
    (hU₀ : IsAffineOpen U₀) (hUinf : IsAffineOpen Uinf)
    (hclass : ∀ (a : L) (c : (cechFormComplex sC V p).cycles 1),
      (Submodule.Quotient.mk (a • c) : H_cech sC V p 1) = a • Submodule.Quotient.mk c)
    (hres : ∀ (a : L) θ, R.residue (a • θ) = a • R.residue θ)
    (hlift : ∀ (a : L) (c : (cechFormComplex sC V p).cycles 1)
      (b : TwoOpenLift sC U₀ Uinf V.open_ p c.1),
      ∃ b' : TwoOpenLift sC U₀ Uinf V.open_ p (a • c).1, b'.θ₀inf = a • b.θ₀inf) :
    (R.mapHL hU₀ hUinf hclass hres hlift).restrictScalars K = R.mapH hU₀ hUinf V := rfl

end ScalarLinearity

/-- The parameter-field-linear extension of the overlap construction underlying `curveTrace`. -/
abbrev curveTraceL := @TwoOpenResidue.mapHL

section CurveBaseChange

variable {K : Type u} [CommRing K]
variable {L L' : Type u} [Field L] [Field L'] [Algebra K L] [Algebra K L']
variable {C C' : Scheme.{u}} [C.IsSeparated] [C'.IsSeparated]
variable {sC : C ⟶ Spec (CommRingCat.of K)} {sC' : C' ⟶ Spec (CommRingCat.of K)}
variable {U₀ Uinf : C.Opens}

/-- Parameter-field base change for the actual curve trace. The required local
square compares finite differential trace followed by Laurent expansion; this
theorem passes it to global Čech classes on the pulled-back affine cover. -/
theorem curveTrace_baseChange {f : C' ⟶ C} (hf : f ≫ sC = sC')
    (hU₀ : IsAffineOpen U₀) (hUinf : IsAffineOpen Uinf) (V : FinAffineCover C)
    (h₀ : IsAffineOpen (f ⁻¹ᵁ U₀)) (hinf : IsAffineOpen (f ⁻¹ᵁ Uinf))
    (hV : ∀ i, IsAffineOpen (f ⁻¹ᵁ V.open_ i)) (r : ℕ) (j : L →ₐ[K] L')
    (R : TwoOpenResidue sC U₀ Uinf (r + 1) (deRhamModule K L r))
    (R' : TwoOpenResidue sC' (f ⁻¹ᵁ U₀) (f ⁻¹ᵁ Uinf) (r + 1) (deRhamModule K L' r))
    (hj : ∀ θ, R'.residue (deRhamMap (secPullback hf
      (U := U₀ ⊓ Uinf) (V := f ⁻¹ᵁ U₀ ⊓ f ⁻¹ᵁ Uinf) (fun _ hx ↦ hx)) (r + 1) θ) =
        deRhamMap j r (R.residue θ))
    (c : cechObj sC V.open_ (r + 1) 1) (hc : cechDiff sC V.open_ (r + 1) 1 c = 0) :
    let W := V.pullbackOfAffine f hV
    let c' := cechPullback hf (V := W.open_) (W := V.open_) (fun _ ↦ le_rfl) (r + 1) 1 c
    ∃ hc' : cechDiff sC' W.open_ (r + 1) 1 c' = 0,
      curveTrace sC' h₀ hinf W r R' ((cechFormComplex sC' W (r + 1)).mkH 1 c' hc') =
        deRhamMap j r (curveTrace sC hU₀ hUinf V r R
          ((cechFormComplex sC V (r + 1)).mkH 1 c hc)) :=
  R.mapH_pullback hU₀ hUinf V hf h₀ hinf hV R' (deRhamMap j r) hj c hc

end CurveBaseChange

section ScalarExtension

open scoped TensorProduct

variable {k k' : Type u} [Field k] [Field k'] [Algebra k k']
variable {H : Type v} [AddCommGroup H] [Module k H]

/-- Extension of a scalar-valued residue functional to a new coefficient field. -/
def projectiveTraceBaseChange (tau : H →ₗ[k] k) : k' ⊗[k] H →ₗ[k'] k' :=
  ((Algebra.linearMap k k').comp tau).liftBaseChange k'

@[simp]
theorem projectiveTraceBaseChange_tmul (tau : H →ₗ[k] k) (a : k') (z : H) :
    projectiveTraceBaseChange (k' := k') tau (a ⊗ₜ[k] z) = a * algebraMap k k' (tau z) := by
  simp [projectiveTraceBaseChange]

/-- Nonzero residue values persist under every extension of fields. -/
theorem projectiveTraceBaseChange_ne_zero (tau : H →ₗ[k] k) {z : H} (hz : tau z ≠ 0) :
    projectiveTraceBaseChange (k' := k') tau (1 ⊗ₜ[k] z) ≠ 0 := by
  rw [projectiveTraceBaseChange_tmul, one_mul]
  intro he
  apply hz
  apply (RingHom.injective (algebraMap k k'))
  simpa only [map_zero] using he

end ScalarExtension

section CurveTraceDetection

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]
variable {x y : A} (G : ProjectiveGradedPieces k A x y)
variable {C : Scheme.{u}} [C.IsSeparated] (sC : C ⟶ Spec (CommRingCat.of k))
variable {U₀ Uinf : C.Opens}

/-- The scalar-valued version of `curveTrace`, using the canonical degree-zero
exterior-power equivalence, with no arbitrary socle normalization. -/
def curveScalarTrace (hU₀ : IsAffineOpen U₀) (hUinf : IsAffineOpen Uinf)
    (V : FinAffineCover C)
    (R : TwoOpenResidue sC U₀ Uinf 1 (deRhamModule k k 0)) : H_cech sC V 1 1 →ₗ[k] k :=
  (exteriorPower.zeroEquiv k (KaehlerDifferential k k)).toLinearMap.comp
    (curveTrace sC hU₀ hUinf V 0 R)

/-- Binding nonmembership to the actual curve trace after certified adjunction.
The nonzero trace witness is independent of the tested numerator; for example,
a separately verified finite-projection residue can supply it. -/
theorem curveTrace_ne_zero_iff_artinian (hreg : ProjectiveRegularPair x y) (d : ℕ)
    (h : G.ArtinianAbove (d + 2))
    (hdim : Module.finrank k (ProjectiveLevel G d 0) = 1)
    (hU₀ : IsAffineOpen U₀) (hUinf : IsAffineOpen Uinf) (V : FinAffineCover C)
    (R : TwoOpenResidue sC U₀ Uinf 1 (deRhamModule k k 0))
    (E : ProjectiveResolutionComparison G d sC V 1)
    (htrace : ∃ z, curveTrace sC hU₀ hUinf V 0 R z ≠ 0)
    (m : ℕ) (q : G.piece (d + 2 * (m + 1))) :
    curveTrace sC hU₀ hUinf V 0 R (E.equiv.symm (projTwoOpenClass G d m q)) ≠ 0 ↔
      (q : A) ∉ twoPowerIdeal x y (m + 1) (m + 1) := by
  let e0 := exteriorPower.zeroEquiv k (KaehlerDifferential k k)
  let tau : ProjTwoOpenH1 G d →ₗ[k] k :=
    (curveScalarTrace sC hU₀ hUinf V R).comp E.equiv.symm.toLinearMap
  have htau : ∃ z, tau z ≠ 0 := by
    obtain ⟨z, hz⟩ := htrace
    refine ⟨E.equiv z, ?_⟩
    change e0 (curveTrace sC hU₀ hUinf V 0 R (E.equiv.symm (E.equiv z))) ≠ 0
    simpa only [LinearEquiv.symm_apply_apply, ne_eq, EmbeddingLike.map_eq_zero_iff] using hz
  have ht := projective_trace_ne_zero_iff G hreg d h hdim tau htau m q
  change e0 (curveTrace sC hU₀ hUinf V 0 R
    (E.equiv.symm (projTwoOpenClass G d m q))) ≠ 0 ↔ _ at ht
  simpa only [ne_eq, EmbeddingLike.map_eq_zero_iff] using ht

/-- The seed-certificate form of the trace criterion: a chain-lift identity for
the actual Čech cocycle binds its trace to an explicit Artinian numerator. -/
theorem curveTrace_cocycle_ne_zero_iff_artinian
    (hreg : ProjectiveRegularPair x y) (d : ℕ) (h : G.ArtinianAbove (d + 2))
    (hdim : Module.finrank k (ProjectiveLevel G d 0) = 1)
    (hU₀ : IsAffineOpen U₀) (hUinf : IsAffineOpen Uinf) (V : FinAffineCover C)
    (R : TwoOpenResidue sC U₀ Uinf 1 (deRhamModule k k 0))
    (E : ProjectiveResolutionComparison G d sC V 1)
    (htrace : ∃ z, curveTrace sC hU₀ hUinf V 0 R z ≠ 0)
    (m : ℕ) (q : G.piece (d + 2 * (m + 1)))
    (c : cechObj sC V.open_ 1 1) (hc : cechDiff sC V.open_ 1 1 c = 0)
    (hbind : E.toProjective ⟨c, hc⟩ = projTwoOpenClass G d m q) :
    curveTrace sC hU₀ hUinf V 0 R ((cechFormComplex sC V 1).mkH 1 c hc) ≠ 0 ↔
      (q : A) ∉ twoPowerIdeal x y (m + 1) (m + 1) := by
  have he : E.equiv.symm (projTwoOpenClass G d m q) =
      (cechFormComplex sC V 1).mkH 1 c hc := by
    apply E.equiv.injective
    rw [LinearEquiv.apply_symm_apply, E.equiv_mkH, hbind]
  rw [← he]
  exact curveTrace_ne_zero_iff_artinian G sC hreg d h hdim hU₀ hUinf V R E htrace m q

end CurveTraceDetection

end HodgeComputer.CechDeRham

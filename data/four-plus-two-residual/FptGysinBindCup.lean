import Proposal.FptGysinBindChart
import Proposal.FptCechOmegaLift

/-!
# Cup Product Pairing of the Local Complete-Intersection Gysin Class with `ω_R`

Constructs the 80-open affine common refinement `cov80` of the 20-open Gysin cover `cov20`
on `U₁ ×_K T_K` and the pullback of the 16-open smooth affine cover `cov16_TK` of `T_K`.
On `cov80`, computes the explicit Čech–de Rham cup product of the 4-cocycle `gysinDataU1xTK.cocycle`
with the pullback of the Carlson–Griffiths 3-cocycle `omegaR_cochain`, constructs the explicit
`(4, 2)` coboundary primitive `beta80`, and proves the exact cohomology identity

  `[M'] ⌣ π₂^* [ω_R] = [bridge6Cocycle]` in `H^7_{dR}(U₁ ×_K T_K / K)`.
-/

set_option autoImplicit false

noncomputable section

namespace FptGysinBindCup

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open FptSymbols FptMonomials FptNormContactSeed FptNormContactMap
open HodgeComputer.CechDeRham FptCech FptGysinClass FptGysinBindAlg FptGysinBindChart
open FptCechOmegaLift hiding wt5 wt5_le_two
open scoped BigOperators

/-! ## Part 1: Homogeneous Scaling of `cGysinA`, `fzRect`, and Form Compatibility -/

section ScalingAndFormCompat

private lemma wt5_compat (s : Fin 5) : FptCechOmegaLift.wt5 s = wt5 s := by
  fin_cases s <;> rfl

private lemma wt5_le_two (s : Fin 5) : wt5 s ≤ 2 := by
  fin_cases s <;> decide

private lemma isUnit_scale_inv_cup {A : Type*} [CommRing A] {a : A} (ua : IsUnit a)
    (L : Aˣ) (m : ℕ) (u' : IsUnit (L.1 ^ m * a)) :
    u'.unit⁻¹.1 = (L⁻¹.1) ^ m * ua.unit⁻¹.1 := by
  have hL : L.1 ^ m * (L⁻¹.1) ^ m = 1 := by rw [← mul_pow, L.mul_inv, one_pow]
  have h1 : (L⁻¹.1) ^ m * ua.unit⁻¹.1 * (L.1 ^ m * a) = 1 := by
    calc (L⁻¹.1) ^ m * ua.unit⁻¹.1 * (L.1 ^ m * a)
        = (L.1 ^ m * (L⁻¹.1) ^ m) * (ua.unit⁻¹.1 * a) := by ring
      _ = 1 * 1 := by rw [hL, ua.val_inv_mul]
      _ = 1 := one_mul 1
  exact u'.mul_right_cancel (u'.val_inv_mul.trans h1.symm)

private lemma covT_scale {L A : Type*} [Field L] [CommRing A] [Algebra L A]
    (u : Aˣ) (f4 : A) (u4 : IsUnit f4) (u4' : IsUnit (u.1 ^ 4 * f4))
    (m : ℕ) (x xt f4t : A) :
    covT (K := L) (u.1 ^ 4 * f4) u4' (m : ℤ) (u.1 ^ m * x) (u.1 ^ m * xt) (u.1 ^ 4 * f4t) =
      u.1 ^ m * covT (K := L) f4 u4 (m : ℤ) x xt f4t := by
  dsimp only [covT]
  rw [isUnit_scale_inv_cup u4 u 4 u4', Algebra.smul_def, Algebra.smul_def]
  have hu : u.1 ^ 4 * (u⁻¹.1) ^ 4 = 1 := by rw [← mul_pow, u.mul_inv, one_pow]
  rw [Int.cast_natCast]
  linear_combination -(algebraMap L A ((m : L) / 4) * (u.1 ^ m * x * u4.unit⁻¹.1 * f4t)) * hu

private lemma covS_scale {L A : Type*} [Field L] [CommRing A] [Algebra L A]
    (u : Aˣ) (f4 : A) (u4 : IsUnit f4) (u4' : IsUnit (u.1 ^ 4 * f4))
    (m : ℕ) (x : A) (xz f4z : Fin 5 → A) (s : Fin 5) (hm : wt5 s ≤ m) :
    covS (K := L) (u.1 ^ 4 * f4) u4' (m : ℤ) (u.1 ^ m * x)
        (fun r => u.1 ^ (m - wt5 r) * xz r) (fun r => u.1 ^ (4 - wt5 r) * f4z r) s =
      u.1 ^ (m - wt5 s) * covS (K := L) f4 u4 (m : ℤ) x xz f4z s := by
  dsimp only [covS]
  rw [isUnit_scale_inv_cup u4 u 4 u4', Algebra.smul_def, Algebra.smul_def, Int.cast_natCast]
  have hws : wt5 s ≤ 4 := le_trans (wt5_le_two s) (by decide)
  have hexp : m + (4 - wt5 s) = (m - wt5 s) + 4 := by omega
  have hpow : u.1 ^ m * u.1 ^ (4 - wt5 s) * (u⁻¹.1) ^ 4 = u.1 ^ (m - wt5 s) := by
    rw [← pow_add, hexp, pow_add, mul_assoc, ← mul_pow, u.mul_inv, one_pow, mul_one]
  linear_combination -(algebraMap L A ((m : L) / 4) * (x * u4.unit⁻¹.1 * f4z s)) * hpow

private lemma wedgeTS_scale {L A : Type*} [Field L] [CommRing A] [Algebra L A]
    (u : Aˣ) (f4 : A) (u4 : IsUnit f4) (u4' : IsUnit (u.1 ^ 4 * f4))
    (a : ℕ) (x xt : A) (xz : Fin 5 → A)
    (b : ℕ) (y yt : A) (yz : Fin 5 → A)
    (f4t : A) (f4z : Fin 5 → A) (s : Fin 5) (ha : wt5 s ≤ a) (hb : wt5 s ≤ b) :
    wedgeTS (K := L) (u.1 ^ 4 * f4) u4' (a : ℤ) (u.1 ^ a * x) (u.1 ^ a * xt)
        (fun r => u.1 ^ (a - wt5 r) * xz r)
        (b : ℤ) (u.1 ^ b * y) (u.1 ^ b * yt)
        (fun r => u.1 ^ (b - wt5 r) * yz r)
        (u.1 ^ 4 * f4t) (fun r => u.1 ^ (4 - wt5 r) * f4z r) s =
      u.1 ^ (a + b - wt5 s) * wedgeTS (K := L) f4 u4 (a : ℤ) x xt xz (b : ℤ) y yt yz f4t f4z s := by
  dsimp only [wedgeTS]
  rw [covT_scale u f4 u4 u4' a x xt f4t, covT_scale u f4 u4 u4' b y yt f4t,
    covS_scale u f4 u4 u4' a x xz f4z s ha, covS_scale u f4 u4 u4' b y yz f4z s hb]
  have h1 : a + (b - wt5 s) = a + b - wt5 s := by omega
  have h2 : b + (a - wt5 s) = a + b - wt5 s := by omega
  have hp1 : u.1 ^ a * u.1 ^ (b - wt5 s) = u.1 ^ (a + b - wt5 s) := by rw [← pow_add, h1]
  have hp2 : u.1 ^ b * u.1 ^ (a - wt5 s) = u.1 ^ (a + b - wt5 s) := by rw [← pow_add, h2]
  linear_combination
    (covT (K := L) f4 u4 (a : ℤ) x xt f4t * covS (K := L) f4 u4 (b : ℤ) y yz f4z s) * hp1 -
    (covT (K := L) f4 u4 (b : ℤ) y yt f4t * covS (K := L) f4 u4 (a : ℤ) x xz f4z s) * hp2

private lemma wt5_le_gysinWt (m : Fin 6) (s : Fin 5) : wt5 s ≤ gysinWt m := by
  fin_cases m <;> fin_cases s <;> decide

/-- Homogeneous scaling of `cGysinA` (weight `-wt5 s`): scaling `f m ↦ u^{w_m} f m`,
`ft m ↦ u^{w_m} ft m`, `fz m s ↦ u^{w_m - wt5 s} fz m s` multiplies `cGysinA` by `(u⁻¹)^{wt5 s}`. -/
lemma cGysinA_scale {L A : Type*} [Field L] [CommRing A] [Algebra L A]
    (u : Aˣ) (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A) (i j k s : Fin 5) :
    cGysinA (K := L) (fun m => u.1 ^ gysinWt m * f m) (fun m => u.1 ^ gysinWt m * ft m)
        (fun m r => u.1 ^ (gysinWt m - wt5 r) * fz m r) i j k s =
      (u⁻¹.1) ^ wt5 s * cGysinA (K := L) f ft fz i j k s := by
  have hunit : ∀ m : Fin 6, IsUnit (u.1 ^ gysinWt m * f m) ↔ IsUnit (f m) := fun m =>
    ⟨fun h => (IsUnit.mul_iff.mp h).2, fun h => (u.isUnit.pow (gysinWt m)).mul h⟩
  have hws2 : wt5 s ≤ 2 := wt5_le_two s
  have hws3 : wt5 s ≤ 3 := le_trans hws2 (by decide)
  have hws4 : wt5 s ≤ 4 := le_trans hws2 (by decide)
  have hpow_cancel : ∀ n : ℕ, wt5 s ≤ n →
      u.1 ^ (n - wt5 s) * (u⁻¹.1) ^ n = (u⁻¹.1) ^ wt5 s := fun n hn => by
    calc u.1 ^ (n - wt5 s) * (u⁻¹.1) ^ n
        = u.1 ^ (n - wt5 s) * (u⁻¹.1) ^ ((n - wt5 s) + wt5 s) := by rw [Nat.sub_add_cancel hn]
      _ = (u.1 ^ (n - wt5 s) * (u⁻¹.1) ^ (n - wt5 s)) * (u⁻¹.1) ^ wt5 s := by rw [pow_add, mul_assoc]
      _ = (u⁻¹.1) ^ wt5 s := by rw [← mul_pow, u.mul_inv, one_pow, one_mul]
  have hraw013 : ∀ (f' ft' : Fin 6 → A) (fz' : Fin 6 → Fin 5 → A)
      (u0 : IsUnit (f' 0)) (u1 : IsUnit (f' 1)) (u3 : IsUnit (f' 3))
      (u0' : IsUnit (u.1 ^ gysinWt 0 * f' 0)) (u1' : IsUnit (u.1 ^ gysinWt 1 * f' 1))
      (u3' : IsUnit (u.1 ^ gysinWt 3 * f' 3)),
      rawCA013 (K := L) (fun m => u.1 ^ gysinWt m * f' m) (fun m => u.1 ^ gysinWt m * ft' m)
          (fun m r => u.1 ^ (gysinWt m - wt5 r) * fz' m r) u0' u1' u3' s =
        (u⁻¹.1) ^ wt5 s * rawCA013 (K := L) f' ft' fz' u0 u1 u3 s := by
    intro f' ft' fz' u0 u1 u3 u0' u1' u3'
    dsimp only [rawCA013]
    have hw := wedgeTS_scale (L := L) u (f' 3) u3 (by simpa [gysinWt] using u3')
      2 (f' 0) (ft' 0) (fz' 0) 3 (f' 1) (ft' 1) (fz' 1) (ft' 3) (fz' 3) s hws2 hws3
    change u0'.unit⁻¹.1 * u1'.unit⁻¹.1 * _ = _
    rw [isUnit_scale_inv_cup u0 u (gysinWt 0) u0', isUnit_scale_inv_cup u1 u (gysinWt 1) u1']
    have hweq : wedgeTS (K := L) (u.1 ^ gysinWt 3 * f' 3) u3' 2
          (u.1 ^ gysinWt 0 * f' 0) (u.1 ^ gysinWt 0 * ft' 0)
          (fun r => u.1 ^ (gysinWt 0 - wt5 r) * fz' 0 r) 3
          (u.1 ^ gysinWt 1 * f' 1) (u.1 ^ gysinWt 1 * ft' 1)
          (fun r => u.1 ^ (gysinWt 1 - wt5 r) * fz' 1 r)
          (u.1 ^ gysinWt 3 * ft' 3) (fun r => u.1 ^ (gysinWt 3 - wt5 r) * fz' 3 r) s =
        u.1 ^ (5 - wt5 s) * wedgeTS (K := L) (f' 3) u3 2 (f' 0) (ft' 0) (fz' 0) 3
          (f' 1) (ft' 1) (fz' 1) (ft' 3) (fz' 3) s := hw
    rw [hweq]
    have h5 := hpow_cancel 5 (le_trans hws4 (by decide))
    have hmul : (u⁻¹.1) ^ 2 * (u⁻¹.1) ^ 3 * u.1 ^ (5 - wt5 s) = (u⁻¹.1) ^ wt5 s := by
      rw [← pow_add, mul_comm]; exact h5
    change ((u⁻¹.1) ^ 2 * u0.unit⁻¹.1) * ((u⁻¹.1) ^ 3 * u1.unit⁻¹.1) * _ = _
    linear_combination (u0.unit⁻¹.1 * u1.unit⁻¹.1 *
      wedgeTS (K := L) (f' 3) u3 2 (f' 0) (ft' 0) (fz' 0) 3 (f' 1) (ft' 1) (fz' 1) (ft' 3) (fz' 3) s) * hmul
  have hraw023 : ∀ (f' ft' : Fin 6 → A) (fz' : Fin 6 → Fin 5 → A)
      (u0 : IsUnit (f' 0)) (u2 : IsUnit (f' 2)) (u3 : IsUnit (f' 3))
      (u0' : IsUnit (u.1 ^ gysinWt 0 * f' 0)) (u2' : IsUnit (u.1 ^ gysinWt 2 * f' 2))
      (u3' : IsUnit (u.1 ^ gysinWt 3 * f' 3)),
      rawCA023 (K := L) (fun m => u.1 ^ gysinWt m * f' m) (fun m => u.1 ^ gysinWt m * ft' m)
          (fun m r => u.1 ^ (gysinWt m - wt5 r) * fz' m r) u0' u2' u3' s =
        (u⁻¹.1) ^ wt5 s * rawCA023 (K := L) f' ft' fz' u0 u2 u3 s := by
    intro f' ft' fz' u0 u2 u3 u0' u2' u3'
    dsimp only [rawCA023]
    have hw := wedgeTS_scale (L := L) u (f' 3) u3 (by simpa [gysinWt] using u3')
      2 (f' 0) (ft' 0) (fz' 0) 3 (f' 1) (ft' 1) (fz' 1) (ft' 3) (fz' 3) s hws2 hws3
    rw [isUnit_scale_inv_cup u0 u (gysinWt 0) u0', isUnit_scale_inv_cup u2 u (gysinWt 2) u2',
      isUnit_scale_inv_cup u3 u (gysinWt 3) u3']
    have hweq : wedgeTS (K := L) (u.1 ^ gysinWt 3 * f' 3) u3' 2
          (u.1 ^ gysinWt 0 * f' 0) (u.1 ^ gysinWt 0 * ft' 0)
          (fun r => u.1 ^ (gysinWt 0 - wt5 r) * fz' 0 r) 3
          (u.1 ^ gysinWt 1 * f' 1) (u.1 ^ gysinWt 1 * ft' 1)
          (fun r => u.1 ^ (gysinWt 1 - wt5 r) * fz' 1 r)
          (u.1 ^ gysinWt 3 * ft' 3) (fun r => u.1 ^ (gysinWt 3 - wt5 r) * fz' 3 r) s =
        u.1 ^ (5 - wt5 s) * wedgeTS (K := L) (f' 3) u3 2 (f' 0) (ft' 0) (fz' 0) 3
          (f' 1) (ft' 1) (fz' 1) (ft' 3) (fz' 3) s := hw
    rw [hweq]
    have h8 : u.1 ^ 3 * (u⁻¹.1) ^ 2 * (u⁻¹.1) ^ 2 * (u⁻¹.1) ^ 4 * u.1 ^ (5 - wt5 s) = (u⁻¹.1) ^ wt5 s := by
      have he : 3 + (5 - wt5 s) = 8 - wt5 s := by omega
      calc u.1 ^ 3 * (u⁻¹.1) ^ 2 * (u⁻¹.1) ^ 2 * (u⁻¹.1) ^ 4 * u.1 ^ (5 - wt5 s)
          = (u.1 ^ 3 * u.1 ^ (5 - wt5 s)) * ((u⁻¹.1) ^ 2 * (u⁻¹.1) ^ 2 * (u⁻¹.1) ^ 4) := by ring
        _ = u.1 ^ (8 - wt5 s) * (u⁻¹.1) ^ 8 := by rw [← pow_add, he, ← pow_add, ← pow_add]
        _ = (u⁻¹.1) ^ wt5 s := hpow_cancel 8 (by omega)
    change -(u.1 ^ 3 * f' 5 * ((u⁻¹.1) ^ 2 * u0.unit⁻¹.1) * ((u⁻¹.1) ^ 2 * u2.unit⁻¹.1) *
        ((u⁻¹.1) ^ 4 * u3.unit⁻¹.1)) * _ = _
    linear_combination -(f' 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 *
      wedgeTS (K := L) (f' 3) u3 2 (f' 0) (ft' 0) (fz' 0) 3 (f' 1) (ft' 1) (fz' 1) (ft' 3) (fz' 3) s) * h8
  have hraw123 : ∀ (f' ft' : Fin 6 → A) (fz' : Fin 6 → Fin 5 → A)
      (u1 : IsUnit (f' 1)) (u2 : IsUnit (f' 2)) (u3 : IsUnit (f' 3))
      (u1' : IsUnit (u.1 ^ gysinWt 1 * f' 1)) (u2' : IsUnit (u.1 ^ gysinWt 2 * f' 2))
      (u3' : IsUnit (u.1 ^ gysinWt 3 * f' 3)),
      rawCA123 (K := L) (fun m => u.1 ^ gysinWt m * f' m) (fun m => u.1 ^ gysinWt m * ft' m)
          (fun m r => u.1 ^ (gysinWt m - wt5 r) * fz' m r) u1' u2' u3' s =
        (u⁻¹.1) ^ wt5 s * rawCA123 (K := L) f' ft' fz' u1 u2 u3 s := by
    intro f' ft' fz' u1 u2 u3 u1' u2' u3'
    dsimp only [rawCA123]
    have hw := wedgeTS_scale (L := L) u (f' 3) u3 (by simpa [gysinWt] using u3')
      2 (f' 0) (ft' 0) (fz' 0) 3 (f' 1) (ft' 1) (fz' 1) (ft' 3) (fz' 3) s hws2 hws3
    rw [isUnit_scale_inv_cup u1 u (gysinWt 1) u1', isUnit_scale_inv_cup u2 u (gysinWt 2) u2',
      isUnit_scale_inv_cup u3 u (gysinWt 3) u3']
    have hweq : wedgeTS (K := L) (u.1 ^ gysinWt 3 * f' 3) u3' 2
          (u.1 ^ gysinWt 0 * f' 0) (u.1 ^ gysinWt 0 * ft' 0)
          (fun r => u.1 ^ (gysinWt 0 - wt5 r) * fz' 0 r) 3
          (u.1 ^ gysinWt 1 * f' 1) (u.1 ^ gysinWt 1 * ft' 1)
          (fun r => u.1 ^ (gysinWt 1 - wt5 r) * fz' 1 r)
          (u.1 ^ gysinWt 3 * ft' 3) (fun r => u.1 ^ (gysinWt 3 - wt5 r) * fz' 3 r) s =
        u.1 ^ (5 - wt5 s) * wedgeTS (K := L) (f' 3) u3 2 (f' 0) (ft' 0) (fz' 0) 3
          (f' 1) (ft' 1) (fz' 1) (ft' 3) (fz' 3) s := hw
    rw [hweq]
    have h9 : u.1 ^ 4 * (u⁻¹.1) ^ 3 * (u⁻¹.1) ^ 2 * (u⁻¹.1) ^ 4 * u.1 ^ (5 - wt5 s) = (u⁻¹.1) ^ wt5 s := by
      have he : 4 + (5 - wt5 s) = 9 - wt5 s := by omega
      calc u.1 ^ 4 * (u⁻¹.1) ^ 3 * (u⁻¹.1) ^ 2 * (u⁻¹.1) ^ 4 * u.1 ^ (5 - wt5 s)
          = (u.1 ^ 4 * u.1 ^ (5 - wt5 s)) * ((u⁻¹.1) ^ 3 * (u⁻¹.1) ^ 2 * (u⁻¹.1) ^ 4) := by ring
        _ = u.1 ^ (9 - wt5 s) * (u⁻¹.1) ^ 9 := by rw [← pow_add, he, ← pow_add, ← pow_add]
        _ = (u⁻¹.1) ^ wt5 s := hpow_cancel 9 (by omega)
    change (u.1 ^ 4 * f' 4 * ((u⁻¹.1) ^ 3 * u1.unit⁻¹.1) * ((u⁻¹.1) ^ 2 * u2.unit⁻¹.1) *
        ((u⁻¹.1) ^ 4 * u3.unit⁻¹.1)) * _ = _
    linear_combination (f' 4 * u1.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 *
      wedgeTS (K := L) (f' 3) u3 2 (f' 0) (ft' 0) (fz' 0) 3 (f' 1) (ft' 1) (fz' 1) (ft' 3) (fz' 3) s) * h9
  have hraw134 : ∀ (u1 : IsUnit (f 1)) (u3 : IsUnit (f 3)) (u4 : IsUnit (f 4))
      (u1' : IsUnit (u.1 ^ gysinWt 1 * f 1)) (u3' : IsUnit (u.1 ^ gysinWt 3 * f 3))
      (u4' : IsUnit (u.1 ^ gysinWt 4 * f 4)),
      rawCA134 (K := L) (fun m => u.1 ^ gysinWt m * f m) (fun m => u.1 ^ gysinWt m * ft m)
          (fun m r => u.1 ^ (gysinWt m - wt5 r) * fz m r) u1' u3' u4' s =
        (u⁻¹.1) ^ wt5 s * rawCA134 (K := L) f ft fz u1 u3 u4 s := by
    intro u1 u3 u4 u1' u3' u4'
    dsimp only [rawCA134]
    have hw := wedgeTS_scale (L := L) u (f 4) u4 (by simpa [gysinWt] using u4')
      3 (f 1) (ft 1) (fz 1) 4 (f 3) (ft 3) (fz 3) (ft 4) (fz 4) s hws3 hws4
    rw [isUnit_scale_inv_cup u1 u (gysinWt 1) u1', isUnit_scale_inv_cup u3 u (gysinWt 3) u3',
      Algebra.smul_def, Algebra.smul_def]
    have hweq : wedgeTS (K := L) (u.1 ^ gysinWt 4 * f 4) u4' 3
          (u.1 ^ gysinWt 1 * f 1) (u.1 ^ gysinWt 1 * ft 1)
          (fun r => u.1 ^ (gysinWt 1 - wt5 r) * fz 1 r) 4
          (u.1 ^ gysinWt 3 * f 3) (u.1 ^ gysinWt 3 * ft 3)
          (fun r => u.1 ^ (gysinWt 3 - wt5 r) * fz 3 r)
          (u.1 ^ gysinWt 4 * ft 4) (fun r => u.1 ^ (gysinWt 4 - wt5 r) * fz 4 r) s =
        u.1 ^ (7 - wt5 s) * wedgeTS (K := L) (f 4) u4 3 (f 1) (ft 1) (fz 1) 4
          (f 3) (ft 3) (fz 3) (ft 4) (fz 4) s := hw
    rw [hweq]
    have h7 : (u⁻¹.1) ^ 3 * (u⁻¹.1) ^ 4 * u.1 ^ (7 - wt5 s) = (u⁻¹.1) ^ wt5 s := by
      rw [← pow_add, mul_comm]; exact hpow_cancel 7 (by omega)
    change algebraMap L A (-(1 / 2 : L)) * (((u⁻¹.1) ^ 3 * u1.unit⁻¹.1) * ((u⁻¹.1) ^ 4 * u3.unit⁻¹.1) * _) = _
    linear_combination (algebraMap L A (-(1 / 2 : L)) * (u1.unit⁻¹.1 * u3.unit⁻¹.1 *
      wedgeTS (K := L) (f 4) u4 3 (f 1) (ft 1) (fz 1) 4 (f 3) (ft 3) (fz 3) (ft 4) (fz 4) s)) * h7
  have hraw034 : ∀ (f' ft' : Fin 6 → A) (fz' : Fin 6 → Fin 5 → A)
      (u0 : IsUnit (f' 0)) (u3 : IsUnit (f' 3)) (u4 : IsUnit (f' 4))
      (u0' : IsUnit (u.1 ^ gysinWt 0 * f' 0)) (u3' : IsUnit (u.1 ^ gysinWt 3 * f' 3))
      (u4' : IsUnit (u.1 ^ gysinWt 4 * f' 4)),
      rawCA034 (K := L) (fun m => u.1 ^ gysinWt m * f' m) (fun m => u.1 ^ gysinWt m * ft' m)
          (fun m r => u.1 ^ (gysinWt m - wt5 r) * fz' m r) u0' u3' u4' s =
        (u⁻¹.1) ^ wt5 s * rawCA034 (K := L) f' ft' fz' u0 u3 u4 s := by
    intro f' ft' fz' u0 u3 u4 u0' u3' u4'
    dsimp only [rawCA034]
    have hw1 := wedgeTS_scale (L := L) u (f' 4) u4 (by simpa [gysinWt] using u4')
      2 (f' 0) (ft' 0) (fz' 0) 4 (f' 3) (ft' 3) (fz' 3) (ft' 4) (fz' 4) s hws2 hws4
    have hw2 := wedgeTS_scale (L := L) u (f' 4) u4 (by simpa [gysinWt] using u4')
      3 (f' 1) (ft' 1) (fz' 1) 4 (f' 3) (ft' 3) (fz' 3) (ft' 4) (fz' 4) s hws3 hws4
    have hw3 := wedgeTS_scale (L := L) u (f' 4) u4 (by simpa [gysinWt] using u4')
      3 (f' 1) (ft' 1) (fz' 1) 3 (f' 5) (ft' 5) (fz' 5) (ft' 4) (fz' 4) s hws3 hws3
    rw [isUnit_scale_inv_cup u0 u (gysinWt 0) u0', isUnit_scale_inv_cup u3 u (gysinWt 3) u3',
      isUnit_scale_inv_cup u4 u (gysinWt 4) u4', Algebra.smul_def, Algebra.smul_def]
    have hw1' : wedgeTS (K := L) (u.1 ^ gysinWt 4 * f' 4) u4' 2
          (u.1 ^ gysinWt 0 * f' 0) (u.1 ^ gysinWt 0 * ft' 0)
          (fun r => u.1 ^ (gysinWt 0 - wt5 r) * fz' 0 r) 4
          (u.1 ^ gysinWt 3 * f' 3) (u.1 ^ gysinWt 3 * ft' 3)
          (fun r => u.1 ^ (gysinWt 3 - wt5 r) * fz' 3 r)
          (u.1 ^ gysinWt 4 * ft' 4) (fun r => u.1 ^ (gysinWt 4 - wt5 r) * fz' 4 r) s =
        u.1 ^ (6 - wt5 s) * wedgeTS (K := L) (f' 4) u4 2 (f' 0) (ft' 0) (fz' 0) 4
          (f' 3) (ft' 3) (fz' 3) (ft' 4) (fz' 4) s := hw1
    have hw2' : wedgeTS (K := L) (u.1 ^ gysinWt 4 * f' 4) u4' 3
          (u.1 ^ gysinWt 1 * f' 1) (u.1 ^ gysinWt 1 * ft' 1)
          (fun r => u.1 ^ (gysinWt 1 - wt5 r) * fz' 1 r) 4
          (u.1 ^ gysinWt 3 * f' 3) (u.1 ^ gysinWt 3 * ft' 3)
          (fun r => u.1 ^ (gysinWt 3 - wt5 r) * fz' 3 r)
          (u.1 ^ gysinWt 4 * ft' 4) (fun r => u.1 ^ (gysinWt 4 - wt5 r) * fz' 4 r) s =
        u.1 ^ (7 - wt5 s) * wedgeTS (K := L) (f' 4) u4 3 (f' 1) (ft' 1) (fz' 1) 4
          (f' 3) (ft' 3) (fz' 3) (ft' 4) (fz' 4) s := hw2
    have hw3' : wedgeTS (K := L) (u.1 ^ gysinWt 4 * f' 4) u4' 3
          (u.1 ^ gysinWt 1 * f' 1) (u.1 ^ gysinWt 1 * ft' 1)
          (fun r => u.1 ^ (gysinWt 1 - wt5 r) * fz' 1 r) 3
          (u.1 ^ gysinWt 5 * f' 5) (u.1 ^ gysinWt 5 * ft' 5)
          (fun r => u.1 ^ (gysinWt 5 - wt5 r) * fz' 5 r)
          (u.1 ^ gysinWt 4 * ft' 4) (fun r => u.1 ^ (gysinWt 4 - wt5 r) * fz' 4 r) s =
        u.1 ^ (6 - wt5 s) * wedgeTS (K := L) (f' 4) u4 3 (f' 1) (ft' 1) (fz' 1) 3
          (f' 5) (ft' 5) (fz' 5) (ft' 4) (fz' 4) s := hw3
    rw [hw1', hw2', hw3']
    have h6 : (u⁻¹.1) ^ 2 * (u⁻¹.1) ^ 4 * u.1 ^ (6 - wt5 s) = (u⁻¹.1) ^ wt5 s := by
      rw [← pow_add, mul_comm]; exact hpow_cancel 6 (by omega)
    have h10 : u.1 ^ 3 * (u⁻¹.1) ^ 2 * (u⁻¹.1) ^ 4 * (u⁻¹.1) ^ 4 * u.1 ^ (7 - wt5 s) = (u⁻¹.1) ^ wt5 s := by
      have he : 3 + (7 - wt5 s) = 10 - wt5 s := by omega
      calc u.1 ^ 3 * (u⁻¹.1) ^ 2 * (u⁻¹.1) ^ 4 * (u⁻¹.1) ^ 4 * u.1 ^ (7 - wt5 s)
          = (u.1 ^ 3 * u.1 ^ (7 - wt5 s)) * ((u⁻¹.1) ^ 2 * (u⁻¹.1) ^ 4 * (u⁻¹.1) ^ 4) := by ring
        _ = u.1 ^ (10 - wt5 s) * (u⁻¹.1) ^ 10 := by rw [← pow_add, he, ← pow_add, ← pow_add]
        _ = (u⁻¹.1) ^ wt5 s := hpow_cancel 10 (by omega)
    change algebraMap L A (3 / 4 : L) * (((u⁻¹.1) ^ 2 * u0.unit⁻¹.1) * ((u⁻¹.1) ^ 4 * u3.unit⁻¹.1) * _) +
      u.1 ^ 3 * f' 5 * ((u⁻¹.1) ^ 2 * u0.unit⁻¹.1) * ((u⁻¹.1) ^ 4 * u3.unit⁻¹.1) * ((u⁻¹.1) ^ 4 * u4.unit⁻¹.1) * _ -
      ((u⁻¹.1) ^ 2 * u0.unit⁻¹.1) * ((u⁻¹.1) ^ 4 * u4.unit⁻¹.1) * _ = _
    linear_combination
      (algebraMap L A (3 / 4 : L) * u0.unit⁻¹.1 * u3.unit⁻¹.1 *
        wedgeTS (K := L) (f' 4) u4 2 (f' 0) (ft' 0) (fz' 0) 4 (f' 3) (ft' 3) (fz' 3) (ft' 4) (fz' 4) s) * h6 +
      (f' 5 * u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1 *
        wedgeTS (K := L) (f' 4) u4 3 (f' 1) (ft' 1) (fz' 1) 4 (f' 3) (ft' 3) (fz' 3) (ft' 4) (fz' 4) s) * h10 -
      (u0.unit⁻¹.1 * u4.unit⁻¹.1 *
        wedgeTS (K := L) (f' 4) u4 3 (f' 1) (ft' 1) (fz' 1) 3 (f' 5) (ft' 5) (fz' 5) (ft' 4) (fz' 4) s) * h6
  have hswap_f : swapF (fun m => u.1 ^ gysinWt m * f m) = fun m => u.1 ^ gysinWt m * swapF f m := by
    funext m; fin_cases m <;> rfl
  have hswap_ft : swapF (fun m => u.1 ^ gysinWt m * ft m) = fun m => u.1 ^ gysinWt m * swapF ft m := by
    funext m; fin_cases m <;> rfl
  have hswap_fz : swapF (fun m r => u.1 ^ (gysinWt m - wt5 r) * fz m r) =
      fun m r => u.1 ^ (gysinWt m - wt5 r) * swapF fz m r := by
    funext m r; fin_cases m <;> rfl
  have hord : ∀ a b c : Fin 5,
      cGysinAOrd (K := L) (fun m => u.1 ^ gysinWt m * f m) (fun m => u.1 ^ gysinWt m * ft m)
          (fun m r => u.1 ^ (gysinWt m - wt5 r) * fz m r) a b c s =
        (u⁻¹.1) ^ wt5 s * cGysinAOrd (K := L) f ft fz a b c s := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩
    unfold cGysinAOrd; dsimp only
    split
    · by_cases h : IsUnit (f 0) ∧ IsUnit (f 1) ∧ IsUnit (f 3)
      · have h' : IsUnit (u.1 ^ gysinWt 0 * f 0) ∧ IsUnit (u.1 ^ gysinWt 1 * f 1) ∧
            IsUnit (u.1 ^ gysinWt 3 * f 3) := ⟨(hunit 0).mpr h.1, (hunit 1).mpr h.2.1, (hunit 3).mpr h.2.2⟩
        simp only [dite_eq_left h', dite_eq_left h]
        exact hraw013 f ft fz h.1 h.2.1 h.2.2 h'.1 h'.2.1 h'.2.2
      · have h' : ¬ (IsUnit (u.1 ^ gysinWt 0 * f 0) ∧ IsUnit (u.1 ^ gysinWt 1 * f 1) ∧
            IsUnit (u.1 ^ gysinWt 3 * f 3)) := fun hh =>
          h ⟨(hunit 0).mp hh.1, (hunit 1).mp hh.2.1, (hunit 3).mp hh.2.2⟩
        simp only [dite_eq_right h', dite_eq_right h, mul_zero]
    · by_cases h : IsUnit (f 0) ∧ IsUnit (f 2) ∧ IsUnit (f 3)
      · have h' : IsUnit (u.1 ^ gysinWt 0 * f 0) ∧ IsUnit (u.1 ^ gysinWt 2 * f 2) ∧
            IsUnit (u.1 ^ gysinWt 3 * f 3) := ⟨(hunit 0).mpr h.1, (hunit 2).mpr h.2.1, (hunit 3).mpr h.2.2⟩
        simp only [dite_eq_left h', dite_eq_left h]
        exact hraw023 f ft fz h.1 h.2.1 h.2.2 h'.1 h'.2.1 h'.2.2
      · have h' : ¬ (IsUnit (u.1 ^ gysinWt 0 * f 0) ∧ IsUnit (u.1 ^ gysinWt 2 * f 2) ∧
            IsUnit (u.1 ^ gysinWt 3 * f 3)) := fun hh =>
          h ⟨(hunit 0).mp hh.1, (hunit 2).mp hh.2.1, (hunit 3).mp hh.2.2⟩
        simp only [dite_eq_right h', dite_eq_right h, mul_zero]
    · by_cases h : IsUnit (f 1) ∧ IsUnit (f 2) ∧ IsUnit (f 3)
      · have h' : IsUnit (u.1 ^ gysinWt 1 * f 1) ∧ IsUnit (u.1 ^ gysinWt 2 * f 2) ∧
            IsUnit (u.1 ^ gysinWt 3 * f 3) := ⟨(hunit 1).mpr h.1, (hunit 2).mpr h.2.1, (hunit 3).mpr h.2.2⟩
        simp only [dite_eq_left h', dite_eq_left h]
        exact hraw123 f ft fz h.1 h.2.1 h.2.2 h'.1 h'.2.1 h'.2.2
      · have h' : ¬ (IsUnit (u.1 ^ gysinWt 1 * f 1) ∧ IsUnit (u.1 ^ gysinWt 2 * f 2) ∧
            IsUnit (u.1 ^ gysinWt 3 * f 3)) := fun hh =>
          h ⟨(hunit 1).mp hh.1, (hunit 2).mp hh.2.1, (hunit 3).mp hh.2.2⟩
        simp only [dite_eq_right h', dite_eq_right h, mul_zero]
    · by_cases h : IsUnit (f 1) ∧ IsUnit (f 2) ∧ IsUnit (f 4)
      · have h' : IsUnit (u.1 ^ gysinWt 1 * f 1) ∧ IsUnit (u.1 ^ gysinWt 2 * f 2) ∧
            IsUnit (u.1 ^ gysinWt 4 * f 4) := ⟨(hunit 1).mpr h.1, (hunit 2).mpr h.2.1, (hunit 4).mpr h.2.2⟩
        simp only [dite_eq_left h', dite_eq_left h, rawCA124, hswap_f, hswap_ft, hswap_fz, mul_neg]
        exact congrArg Neg.neg (hraw013 (swapF f) (swapF ft) (swapF fz) h.2.1 h.1 h.2.2 h'.2.1 h'.1 h'.2.2)
      · have h' : ¬ (IsUnit (u.1 ^ gysinWt 1 * f 1) ∧ IsUnit (u.1 ^ gysinWt 2 * f 2) ∧
            IsUnit (u.1 ^ gysinWt 4 * f 4)) := fun hh =>
          h ⟨(hunit 1).mp hh.1, (hunit 2).mp hh.2.1, (hunit 4).mp hh.2.2⟩
        simp only [dite_eq_right h', dite_eq_right h, mul_zero]
    · by_cases h : IsUnit (f 0) ∧ IsUnit (f 1) ∧ IsUnit (f 4)
      · have h' : IsUnit (u.1 ^ gysinWt 0 * f 0) ∧ IsUnit (u.1 ^ gysinWt 1 * f 1) ∧
            IsUnit (u.1 ^ gysinWt 4 * f 4) := ⟨(hunit 0).mpr h.1, (hunit 1).mpr h.2.1, (hunit 4).mpr h.2.2⟩
        simp only [dite_eq_left h', dite_eq_left h, rawCA014, hswap_f, hswap_ft, hswap_fz, mul_neg]
        exact congrArg Neg.neg (hraw123 (swapF f) (swapF ft) (swapF fz) h.2.1 h.1 h.2.2 h'.2.1 h'.1 h'.2.2)
      · have h' : ¬ (IsUnit (u.1 ^ gysinWt 0 * f 0) ∧ IsUnit (u.1 ^ gysinWt 1 * f 1) ∧
            IsUnit (u.1 ^ gysinWt 4 * f 4)) := fun hh =>
          h ⟨(hunit 0).mp hh.1, (hunit 1).mp hh.2.1, (hunit 4).mp hh.2.2⟩
        simp only [dite_eq_right h', dite_eq_right h, mul_zero]
    · by_cases h : IsUnit (f 0) ∧ IsUnit (f 2) ∧ IsUnit (f 4)
      · have h' : IsUnit (u.1 ^ gysinWt 0 * f 0) ∧ IsUnit (u.1 ^ gysinWt 2 * f 2) ∧
            IsUnit (u.1 ^ gysinWt 4 * f 4) := ⟨(hunit 0).mpr h.1, (hunit 2).mpr h.2.1, (hunit 4).mpr h.2.2⟩
        simp only [dite_eq_left h', dite_eq_left h, rawCA024, hswap_f, hswap_ft, hswap_fz, mul_neg]
        exact congrArg Neg.neg (hraw023 (swapF f) (swapF ft) (swapF fz) h.2.1 h.1 h.2.2 h'.2.1 h'.1 h'.2.2)
      · have h' : ¬ (IsUnit (u.1 ^ gysinWt 0 * f 0) ∧ IsUnit (u.1 ^ gysinWt 2 * f 2) ∧
            IsUnit (u.1 ^ gysinWt 4 * f 4)) := fun hh =>
          h ⟨(hunit 0).mp hh.1, (hunit 2).mp hh.2.1, (hunit 4).mp hh.2.2⟩
        simp only [dite_eq_right h', dite_eq_right h, mul_zero]
    · by_cases h : IsUnit (f 1) ∧ IsUnit (f 3) ∧ IsUnit (f 4)
      · have h' : IsUnit (u.1 ^ gysinWt 1 * f 1) ∧ IsUnit (u.1 ^ gysinWt 3 * f 3) ∧
            IsUnit (u.1 ^ gysinWt 4 * f 4) := ⟨(hunit 1).mpr h.1, (hunit 3).mpr h.2.1, (hunit 4).mpr h.2.2⟩
        simp only [dite_eq_left h', dite_eq_left h]
        exact hraw134 h.1 h.2.1 h.2.2 h'.1 h'.2.1 h'.2.2
      · have h' : ¬ (IsUnit (u.1 ^ gysinWt 1 * f 1) ∧ IsUnit (u.1 ^ gysinWt 3 * f 3) ∧
            IsUnit (u.1 ^ gysinWt 4 * f 4)) := fun hh =>
          h ⟨(hunit 1).mp hh.1, (hunit 3).mp hh.2.1, (hunit 4).mp hh.2.2⟩
        simp only [dite_eq_right h', dite_eq_right h, mul_zero]
    · by_cases h : IsUnit (f 0) ∧ IsUnit (f 3) ∧ IsUnit (f 4)
      · have h' : IsUnit (u.1 ^ gysinWt 0 * f 0) ∧ IsUnit (u.1 ^ gysinWt 3 * f 3) ∧
            IsUnit (u.1 ^ gysinWt 4 * f 4) := ⟨(hunit 0).mpr h.1, (hunit 3).mpr h.2.1, (hunit 4).mpr h.2.2⟩
        simp only [dite_eq_left h', dite_eq_left h]
        exact hraw034 f ft fz h.1 h.2.1 h.2.2 h'.1 h'.2.1 h'.2.2
      · have h' : ¬ (IsUnit (u.1 ^ gysinWt 0 * f 0) ∧ IsUnit (u.1 ^ gysinWt 3 * f 3) ∧
            IsUnit (u.1 ^ gysinWt 4 * f 4)) := fun hh =>
          h ⟨(hunit 0).mp hh.1, (hunit 3).mp hh.2.1, (hunit 4).mp hh.2.2⟩
        simp only [dite_eq_right h', dite_eq_right h, mul_zero]
    · by_cases h : IsUnit (f 2) ∧ IsUnit (f 3) ∧ IsUnit (f 4)
      · have h' : IsUnit (u.1 ^ gysinWt 2 * f 2) ∧ IsUnit (u.1 ^ gysinWt 3 * f 3) ∧
            IsUnit (u.1 ^ gysinWt 4 * f 4) := ⟨(hunit 2).mpr h.1, (hunit 3).mpr h.2.1, (hunit 4).mpr h.2.2⟩
        simp only [dite_eq_left h', dite_eq_left h, rawCA234, hswap_f, hswap_ft, hswap_fz, mul_neg]
        exact congrArg Neg.neg (hraw034 (swapF f) (swapF ft) (swapF fz) h.1 h.2.2 h.2.1 h'.1 h'.2.2 h'.2.1)
      · have h' : ¬ (IsUnit (u.1 ^ gysinWt 2 * f 2) ∧ IsUnit (u.1 ^ gysinWt 3 * f 3) ∧
            IsUnit (u.1 ^ gysinWt 4 * f 4)) := fun hh =>
          h ⟨(hunit 2).mp hh.1, (hunit 3).mp hh.2.1, (hunit 4).mp hh.2.2⟩
        simp only [dite_eq_right h', dite_eq_right h, mul_zero]
    · rw [mul_zero]
  unfold cGysinA
  split_ifs
  · exact hord i j k
  · rw [hord i k j, mul_neg]
  · rw [hord j i k, mul_neg]
  · exact hord j k i
  · exact hord k i j
  · rw [hord k j i, mul_neg]
  · rw [mul_zero]

private lemma mv_pderiv_homog {R : Type*} [CommRing R] {P : MvPolynomial (Fin 4) R} {d : ℕ}
    (hP : P.IsHomogeneous d) (j : Fin 4) : (MvPolynomial.pderiv j P).IsHomogeneous (d - 1) := by
  intro m hm
  have hne : (MvPolynomial.pderiv j P).coeff m ≠ 0 := hm
  rw [MvPolynomial.coeff_pderiv] at hne
  have hpne : P.coeff (m + Finsupp.single j 1) ≠ 0 := fun h0 => hne (by rw [h0, zero_mul])
  have hdeg := hP hpne
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hdeg ⊢
  simp only [Pi.one_apply, smul_eq_mul, mul_one, Finsupp.add_apply, Finsupp.single_apply] at hdeg ⊢
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq] at hdeg
  simp only [Finset.mem_univ, ↓reduceIte] at hdeg
  omega

/-- Transition scaling of `fzRect` across `RectTransData`:
`fzRect ℓ m s = T.L ^ (gysinWt m - wt5 s) * fzRect k m s`. -/
lemma fzRect_trans {k ℓ : Fin 4} {W : U1_x_TK.Opens} {hk : W ≤ rectOpen k} {hℓ : W ≤ rectOpen ℓ}
    (T : RectTransData k ℓ hk hℓ) (m : Fin 6) (s : Fin 5) :
    secRes sU1xTK hℓ (fzRect ℓ m s) =
      T.L.1 ^ (gysinWt m - wt5 s) * secRes sU1xTK hk (fzRect k m s) := by
  have hpd : ∀ {d : ℕ} (P : MvPolynomial (Fin 4) R1), P.IsHomogeneous d → 1 ≤ d →
      ∀ j : Fin 4, secRes sU1xTK hℓ (dehom ℓ (MvPolynomial.pderiv j P)) =
        T.L.1 ^ (d - 1) * secRes sU1xTK hk (dehom k (MvPolynomial.pderiv j P)) := fun P hP _ j =>
    T.dehom_eq (MvPolynomial.pderiv j P) (mv_pderiv_homog hP j)
  have hQ1 : Q1_R1.IsHomogeneous 2 := polyQ1_isHomogeneous zVarsR1
  have hQ2 : Q2_R1.IsHomogeneous 2 := polyQ2_isHomogeneous zVarsR1
  have hh : h_R1.IsHomogeneous 3 := polyCurveH_isHomogeneous zVarsR1
  have hg2 : g2_R1.IsHomogeneous 4 := polyG2_isHomogeneous zVarsR1
  have hAB : (A_R1 - B_R1).IsHomogeneous 3 :=
    (polyA_isHomogeneous zVarsR1).sub (polyB_isHomogeneous zVarsR1)
  have hwj : ∀ j : Fin 4, wt5 j.castSucc = 1 := fun j => by fin_cases j <;> decide
  fin_cases m
  · refine Fin.lastCases ?_ (fun j => ?_) s
    · dsimp only [fzRect]; simp only [Fin.lastCases_last, map_zero, mul_zero]
    · dsimp only [fzRect]; simp only [Fin.lastCases_castSucc, hwj]
      exact hpd Q2_R1 hQ2 (by decide) j
  · refine Fin.lastCases ?_ (fun j => ?_) s
    · dsimp only [fzRect]; simp only [Fin.lastCases_last, map_zero, mul_zero]
    · dsimp only [fzRect]; simp only [Fin.lastCases_castSucc, hwj]
      exact hpd h_R1 hh (by decide) j
  · refine Fin.lastCases ?_ (fun j => ?_) s
    · dsimp only [fzRect]; simp only [Fin.lastCases_last, map_one]
      change (1 : Sec sU1xTK W) = T.L.1 ^ (2 - 2) * 1
      simp
    · dsimp only [fzRect]; simp only [Fin.lastCases_castSucc, hwj]
      exact hpd Q1_R1 hQ1 (by decide) j
  · refine Fin.lastCases ?_ (fun j => ?_) s
    · dsimp only [fzRect]; simp only [Fin.lastCases_last, map_sub, map_mul, map_ofNat]
      rw [T.u_eq, T.dehom_eq Q1_R1 hQ1]
      change 2 * (T.L.1 ^ 2 * secRes sU1xTK hk (uRect k)) - T.L.1 ^ 2 * secRes sU1xTK hk (dehom k Q1_R1) =
        T.L.1 ^ (4 - 2) * (2 * secRes sU1xTK hk (uRect k) - secRes sU1xTK hk (dehom k Q1_R1))
      ring
    · dsimp only [fzRect]; simp only [Fin.lastCases_castSucc, map_mul, map_sub, map_ofNat, hwj]
      rw [T.u_eq, T.dehom_eq Q1_R1 hQ1, hpd Q1_R1 hQ1 (by decide) j]
      change _ = T.L.1 ^ (4 - 1) * _
      ring
  · refine Fin.lastCases ?_ (fun j => ?_) s
    · dsimp only [fzRect]; simp only [Fin.lastCases_last, map_zero, mul_zero]
    · dsimp only [fzRect]; simp only [Fin.lastCases_castSucc, hwj]
      exact hpd g2_R1 hg2 (by decide) j
  · refine Fin.lastCases ?_ (fun j => ?_) s
    · dsimp only [fzRect]; simp only [Fin.lastCases_last, map_zero, mul_zero]
    · dsimp only [fzRect]; simp only [Fin.lastCases_castSucc, hwj]
      exact hpd (A_R1 - B_R1) hAB (by decide) j

/-- Compatibility between `FptCechOmegaLift.PhiForm` and `FptGysinBindAlg.phiFormVal`. -/
lemma PhiForm_val_eq_phiFormVal {L A : Type*} [Field L] [CommRing A] [Algebra L A]
    (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential L A) (i : Fin 5) :
    (FptCechOmegaLift.PhiForm z ω i).1 =
      FptGysinBindAlg.phiFormVal (fun s => (FptCechOmegaLift.wt5 s : A) * z s) ω i := rfl

/-- Compatibility between `FptCechOmegaLift.ThetaForm` and `FptGysinBindAlg.thetaFormVal`. -/
lemma ThetaForm_val_eq_thetaFormVal {L A : Type*} [Field L] [CommRing A] [Algebra L A]
    (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential L A) (i j : Fin 5) :
    (FptCechOmegaLift.ThetaForm z ω i j).1 =
      FptGysinBindAlg.thetaFormVal (fun s => (FptCechOmegaLift.wt5 s : A) * z s) ω i j := rfl

end ScalingAndFormCompat

/-! ## Part 2: Pulling Back `FptCechOmegaLift` Sections and Forms to `U₁ ×_K T_K` -/

section PullbackOmegaRToU1xTK

private lemma thGrad_eq : CyclicGradRing.grade K FptSymbols.genericH = TKGrad := rfl

/-- The second projection `U₁ ×_K T_K ⟶ THScheme genericH_isHomogeneous` over `sTH`. -/
def π₂TH : U1_x_TK ⟶ THScheme genericH_isHomogeneous :=
  prodDataU1xTK.π₂ ≫ idTK_to_TH

lemma π₂TH_eq_π₂ : (π₂TH : U1_x_TK ⟶ T_K) = prodDataU1xTK.π₂ :=
  Category.comp_id prodDataU1xTK.π₂

lemma π₂TH_comp_sTH : π₂TH ≫ sTH genericH_isHomogeneous = sU1xTK := by
  rw [π₂TH, Category.assoc, idTK_to_TH_comp, prodDataU1xTK.h₂]

private lemma secPullback_secRes_cup {X Y : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {sY : Y ⟶ Spec (CommRingCat.of K)} {f : X ⟶ Y} (hf : f ≫ sY = sX)
    {U V : Y.Opens} (hUV : V ≤ U) {W : X.Opens} (hWV : W ≤ f ⁻¹ᵁ V) (x : Sec sY U) :
    secPullback hf hWV (secRes sY hUV x) =
      secPullback hf (hWV.trans (Scheme.Hom.preimage_mono f hUV)) x := by
  change (Y.presheaf.map (homOfLE hUV).op ≫ f.appLE V W hWV).hom x =
    (f.appLE U W (hWV.trans (Scheme.Hom.preimage_mono f hUV))).hom x
  rw [Scheme.Hom.map_appLE]

private lemma secRes_secPullback_cup {X Y : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {sY : Y ⟶ Spec (CommRingCat.of K)} {f : X ⟶ Y} (hf : f ≫ sY = sX)
    {U : Y.Opens} {W V : X.Opens} (hWU : W ≤ f ⁻¹ᵁ U) (hVW : V ≤ W) (x : Sec sY U) :
    secRes sX hVW (secPullback hf hWU x) = secPullback hf (hVW.trans hWU) x := by
  change (f.appLE U W hWU ≫ X.presheaf.map (homOfLE hVW).op).hom x =
    (f.appLE U V (hVW.trans hWU)).hom x
  rw [Scheme.Hom.appLE_map]

lemma tkOpen4_eq_basicOpen_Z (k : Fin 4) :
    (tkOpen4 k : (THScheme genericH_isHomogeneous).Opens) =
      letI := CyclicGradRing.gradedRing genericH_isHomogeneous
      Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
        (Z_hom FptSymbols.genericH k.castSucc) := by
  fin_cases k <;> rfl

/-- `Proj.awayToSection` on `tkOpen4 k` agrees with `tkChartSecEquiv k`. -/
lemma awayToSection_eq_tkChartSecEquiv (k : Fin 4) (a : TKChartRing k) :
    (Proj.awayToSection TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))).hom a =
      tkChartSecEquiv k a := by
  apply (tkChartSecEquiv k).symm.injective
  rw [AlgEquiv.symm_apply_apply]
  let f := CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)
  have hf : f ∈ TKGrad 1 := ofBase_X_mem_TKGrad k
  have hle : ⊤ ≤ (Proj.awayι TKGrad f hf Nat.zero_lt_one) ⁻¹ᵁ Proj.basicOpen TKGrad f := by
    rw [← Proj.opensRange_awayι TKGrad f hf Nat.zero_lt_one]
    exact (Proj.awayι TKGrad f hf Nat.zero_lt_one).preimage_opensRange.ge
  let U := Proj.basicOpen TKGrad f
  let iso := Proj.basicOpenIsoSpec TKGrad f hf Nat.zero_lt_one
  change (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away TKGrad f))).hom.hom
    (((Proj.awayι TKGrad f hf Nat.zero_lt_one).appLE U ⊤ hle).hom
      ((Proj.awayToSection TKGrad f).hom a)) = a
  have hcomp : Proj.awayToSection TKGrad f ≫
      (Proj.awayι TKGrad f hf Nat.zero_lt_one).appLE U ⊤ hle ≫
      (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away TKGrad f))).hom = 𝟙 _ := by
    have h1 : (Proj.awayι TKGrad f hf Nat.zero_lt_one).appLE U ⊤ hle =
        U.topIso.inv ≫ iso.inv.appTop := by
      have hle' : (⊤ : (Spec (CommRingCat.of (HomogeneousLocalization.Away TKGrad f))).Opens) ≤
          (iso.inv ≫ U.ι) ⁻¹ᵁ U := hle
      change (iso.inv ≫ U.ι).appLE U ⊤ hle' = _
      rw [← Scheme.Hom.appLE_comp_appLE (f := iso.inv) (g := U.ι) (U := U) (V := ⊤) (W := ⊤)
        (e₁ := fun x _ => x.2) (e₂ := fun _ _ => trivial)]
      congr 1
    rw [h1]
    have h2 : (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away TKGrad f))).hom ≫
        Proj.awayToSection TKGrad f ≫ U.topIso.inv = iso.hom.appTop := by
      rw [Proj.basicOpenIsoSpec_hom, ← Proj.basicOpenToSpec_app_top TKGrad f]
    have h3 : (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away TKGrad f))).hom ≫
        Proj.awayToSection TKGrad f ≫ U.topIso.inv ≫ iso.inv.appTop = 𝟙 _ := by
      rw [← Category.assoc (Proj.awayToSection TKGrad f), ← Category.assoc, h2,
        ← Scheme.Hom.comp_appTop, Iso.inv_hom_id]
      simp
    rw [← cancel_epi (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away TKGrad f))).hom,
      Category.comp_id, ← Category.assoc, ← Category.assoc, ← Category.assoc]
    have h4 : (((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away TKGrad f))).hom ≫
        Proj.awayToSection TKGrad f) ≫ U.topIso.inv) ≫ iso.inv.appTop = 𝟙 _ := by
      simpa only [Category.assoc] using h3
    rw [h4, Category.id_comp]
  exact congrArg (fun φ : CommRingCat.of (HomogeneousLocalization.Away TKGrad f) ⟶
    CommRingCat.of (HomogeneousLocalization.Away TKGrad f) => φ.hom a) hcomp

/-- Pulling back `zSec` along `π₂TH` recovers `z5Rect`. -/
lemma secPullback_zSec (k : Fin 4) {U : (THScheme genericH_isHomogeneous).Opens}
    (hU : letI := CyclicGradRing.gradedRing genericH_isHomogeneous
      U ≤ Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
        (Z_hom FptSymbols.genericH k.castSucc))
    {W : U1_x_TK.Opens} (hWU : W ≤ π₂TH ⁻¹ᵁ U) (hk : W ≤ rectOpen k) (s : Fin 5) :
    secPullback π₂TH_comp_sTH hWU (zSec genericH_isHomogeneous k hU s) =
      secRes sU1xTK hk (z5Rect k s) := by
  let _ : GradedRing (CyclicGradRing.grade K FptSymbols.genericH) :=
    CyclicGradRing.gradedRing genericH_isHomogeneous
  have hUk : U ≤ tkOpen4 k := by rw [tkOpen4_eq_basicOpen_Z k]; exact hU
  let zAlg : TKChartRing k :=
    HomogeneousLocalization.Away.mk TKGrad (ofBase_X_mem_TKGrad k) (wt5 s)
      (Z_hom FptSymbols.genericH s)
      (by rw [smul_eq_mul, mul_one, ← wt5_compat s]; exact Z_hom_mem FptSymbols.genericH s)
  let zTK : Sec (sTH genericH_isHomogeneous) (tkOpen4 k) := tkChartSecEquiv k zAlg
  have hsec_eq : zSec genericH_isHomogeneous k hU s = secRes (sTH genericH_isHomogeneous) hUk zTK := by
    dsimp only [zTK]
    rw [← awayToSection_eq_tkChartSecEquiv]
    have hZ : Z_hom FptSymbols.genericH k.castSucc =
        CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k) :=
      Z_hom_castSucc FptSymbols.genericH k
    have hmk : ∀ (f : CyclicGradRing K FptSymbols.genericH) (hf : f = CyclicGradRing.ofBase (MvPolynomial.X k))
        (hfm : f ∈ TKGrad 1) (hUf : U ≤ Proj.basicOpen TKGrad f) (n : ℕ) (hn : n = wt5 s)
        (x : CyclicGradRing K FptSymbols.genericH) (hx1 : x ∈ TKGrad (n • 1)) (hx2 : x ∈ TKGrad (wt5 s • 1)),
        (Proj.awayToSection TKGrad f ≫ (THScheme genericH_isHomogeneous).presheaf.map (homOfLE hUf).op).hom
            (HomogeneousLocalization.Away.mk TKGrad hfm n x hx1) =
          secRes (sTH genericH_isHomogeneous) hUk
            ((Proj.awayToSection TKGrad (CyclicGradRing.ofBase (MvPolynomial.X k))).hom
              (HomogeneousLocalization.Away.mk TKGrad (ofBase_X_mem_TKGrad k) (wt5 s) x hx2)) := by
      intro f hf hfm hUf n hn x hx1 hx2; subst hf; subst hn; rfl
    exact hmk (Z_hom FptSymbols.genericH k.castSucc) hZ _ hU (FptCechOmegaLift.wt5 s) (wt5_compat s)
      (Z_hom FptSymbols.genericH s) _ _
  rw [hsec_eq, secPullback_secRes_cup]
  have hcomm : secPullback π₂TH_comp_sTH (hWU.trans (Scheme.Hom.preimage_mono π₂TH hUk)) zTK =
      secRes sU1xTK hk (fromTK k zAlg) := by
    have hrect : rectOpen k ≤ prodDataU1xTK.π₂ ⁻¹ᵁ tkOpen4 k :=
      prodRect_le_snd prodDataU1xTK.π₁ prodDataU1xTK.π₂ ⊤ (tkOpen4 k)
    have h1 := secRes_secPullback_cup prodDataU1xTK.h₂ hrect hk (tkChartSecEquiv k zAlg)
    change secPullback π₂TH_comp_sTH (hWU.trans (Scheme.Hom.preimage_mono π₂TH hUk)) zTK =
      secRes sU1xTK hk (secPullback prodDataU1xTK.h₂ hrect (tkChartSecEquiv k zAlg))
    rw [h1]
    have hcongr : ∀ (f g : U1_x_TK ⟶ T_K) (hfg : f = g)
        (s1 s2 : T_K ⟶ Spec (CommRingCat.of K)) (hs : s1 = s2)
        (sf : f ≫ s1 = sU1xTK) (sg : g ≫ s2 = sU1xTK)
        (hle1 : W ≤ f ⁻¹ᵁ tkOpen4 k) (hle2 : W ≤ g ⁻¹ᵁ tkOpen4 k) (x : Sec s1 (tkOpen4 k)),
        secPullback sf hle1 x = secPullback sg hle2 (hs ▸ x) := by
      intro f g hfg s1 s2 hs sf sg; subst hfg; subst hs; intro _ _ _; rfl
    exact hcongr π₂TH prodDataU1xTK.π₂ π₂TH_eq_π₂ (sTH genericH_isHomogeneous) sTK
      FptCechOmegaLift.sTH_genericH_eq_sTK π₂TH_comp_sTH prodDataU1xTK.h₂ _ _ zTK
  rw [hcomm]
  congr 1
  fin_cases s
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

/-- Pulling back `GSec` along `π₂TH` recovers `GRect`. -/
lemma secPullback_GSec (k : Fin 4) {U : (THScheme genericH_isHomogeneous).Opens}
    (hU : letI := CyclicGradRing.gradedRing genericH_isHomogeneous
      U ≤ Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
        (Z_hom FptSymbols.genericH k.castSucc))
    {W : U1_x_TK.Opens} (hWU : W ≤ π₂TH ⁻¹ᵁ U) (hk : W ≤ rectOpen k) (s : Fin 5) :
    secPullback π₂TH_comp_sTH hWU (GSec genericH_isHomogeneous k hU s) =
      secRes sU1xTK hk (GRect k s) := by
  refine Fin.lastCases ?_ (fun j => ?_) s
  · change secPullback π₂TH_comp_sTH hWU (GSec genericH_isHomogeneous k hU 4) =
      secRes sU1xTK hk (GRect k 4)
    rw [GSec_last, map_smul, map_pow, secPullback_zSec k hU hWU hk 4, z5Rect_last]
    change (3 : K) • secRes sU1xTK hk (uRect k) ^ 2 = secRes sU1xTK hk (3 * uRect k ^ 2)
    rw [Algebra.smul_def, map_mul, map_pow, map_ofNat, map_ofNat]
  · rw [GSec_castSucc, GRect_castSucc]
    have hcomp : ∀ Q : MvPolynomial (Fin 4) K,
        secPullback π₂TH_comp_sTH hWU (MvPolynomial.aeval (fun i : Fin 4 => zSec genericH_isHomogeneous k hU i.castSucc) Q) =
          secRes sU1xTK hk (dehom k (MvPolynomial.map (algebraMap K R1) Q)) := fun Q => by
      induction Q using MvPolynomial.induction_on with
      | C c =>
        simp only [MvPolynomial.aeval_C, MvPolynomial.map_C, dehom_C, AlgHom.commutes]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i hp =>
        simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.map_X, dehom_X, hp]
        rw [secPullback_zSec k hU hWU hk i.castSucc, z5Rect_castSucc]
    exact hcomp (MvPolynomial.pderiv j FptSymbols.genericH)

/-- Pulling back `RSec` along `π₂TH` recovers `RRect`. -/
lemma secPullback_RSec (k : Fin 4) {U : (THScheme genericH_isHomogeneous).Opens}
    (hU : letI := CyclicGradRing.gradedRing genericH_isHomogeneous
      U ≤ Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
        (Z_hom FptSymbols.genericH k.castSucc))
    {W : U1_x_TK.Opens} (hWU : W ≤ π₂TH ⁻¹ᵁ U) (hk : W ≤ rectOpen k) :
    secPullback π₂TH_comp_sTH hWU (RSec genericH_isHomogeneous P4_test_isHomogeneous k hU) =
      secRes sU1xTK hk (RRect k) := by
  rw [RSec_eq_aeval_mul, map_mul, secPullback_zSec k hU hWU hk 4, z5Rect_last,
    P4_test, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
    map_mul, map_pow,
    show Fin.castSucc (0 : Fin 4) = (0 : Fin 5) from rfl,
    show Fin.castSucc (2 : Fin 4) = (2 : Fin 5) from rfl,
    secPullback_zSec k hU hWU hk 0, secPullback_zSec k hU hWU hk 2]
  dsimp only [RRect]
  simp only [show (0 : Fin 5) = Fin.castSucc (0 : Fin 4) from rfl,
    show (2 : Fin 5) = Fin.castSucc (2 : Fin 4) from rfl,
    z5Rect_castSucc, map_mul, map_pow, dehom_X]
  ring

/-- Pulling back `GInvSec` along `π₂TH` gives a two-sided inverse to `secRes (GRect k i)`. -/
lemma secPullback_GInvSec_mul_GRect (i : Fin 5) (k : Fin 4)
    {U : (THScheme genericH_isHomogeneous).Opens}
    (hU : letI := CyclicGradRing.gradedRing genericH_isHomogeneous
      U ≤ Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
        (G_hom FptSymbols.genericH i * Z_hom FptSymbols.genericH k.castSucc))
    {W : U1_x_TK.Opens} (hWU : W ≤ π₂TH ⁻¹ᵁ U) (hk : W ≤ rectOpen k) :
    secPullback π₂TH_comp_sTH hWU (GInvSec genericH_isHomogeneous i k hU) *
        secRes sU1xTK hk (GRect k i) = 1 := by
  have hUZ := hU.trans (basicOpen_gk_le_Z genericH_isHomogeneous i k)
  rw [← secPullback_GSec k hUZ hWU hk i, ← map_mul, GInvSec_mul_GSec, map_one]

/-- Pulling back `PhiForm` on `T_K` recovers `phiFormVal` on `U₁ ×_K T_K`. -/
lemma deRhamMap_secPullback_PhiForm (k : Fin 4) {U : (THScheme genericH_isHomogeneous).Opens}
    (hU : letI := CyclicGradRing.gradedRing genericH_isHomogeneous
      U ≤ Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
        (Z_hom FptSymbols.genericH k.castSucc))
    {W : U1_x_TK.Opens} (hWU : W ≤ π₂TH ⁻¹ᵁ U) (hk : W ≤ rectOpen k) (i : Fin 5) :
    (deRhamMap (secPullback π₂TH_comp_sTH hWU) 3
        (FptCechOmegaLift.PhiForm (zSec genericH_isHomogeneous k hU)
          (fun s => KaehlerDifferential.D K _ (zSec genericH_isHomogeneous k hU s)) i)).1 =
      phiFormVal (secRes sU1xTK hk ∘ v5Rect k)
        (fun s => KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk (z5Rect k s))) i := by
  rw [deRhamMap_PhiForm, PhiForm_val_eq_phiFormVal]
  have hz : (secPullback π₂TH_comp_sTH hWU ∘ zSec genericH_isHomogeneous k hU) =
      secRes sU1xTK hk ∘ z5Rect k :=
    funext fun s => secPullback_zSec k hU hWU hk s
  have hDz : (kaehlerMap (secPullback π₂TH_comp_sTH hWU) ∘
        fun s => KaehlerDifferential.D K _ (zSec genericH_isHomogeneous k hU s)) =
      fun s => KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk (z5Rect k s)) :=
    funext fun s => by simp only [Function.comp_apply, kaehlerMap_D, secPullback_zSec k hU hWU hk s]
  have hv : (fun s => (FptCechOmegaLift.wt5 s : Sec sU1xTK W) * (secRes sU1xTK hk ∘ z5Rect k) s) =
      secRes sU1xTK hk ∘ v5Rect k :=
    funext fun s => by simp only [Function.comp_apply, v5Rect, map_mul, map_natCast, wt5_compat]
  rw [hz, hDz, hv]

/-- Pulling back `ThetaForm` on `T_K` recovers `thetaFormVal` on `U₁ ×_K T_K`. -/
lemma deRhamMap_secPullback_ThetaForm (k : Fin 4) {U : (THScheme genericH_isHomogeneous).Opens}
    (hU : letI := CyclicGradRing.gradedRing genericH_isHomogeneous
      U ≤ Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
        (Z_hom FptSymbols.genericH k.castSucc))
    {W : U1_x_TK.Opens} (hWU : W ≤ π₂TH ⁻¹ᵁ U) (hk : W ≤ rectOpen k) (i j : Fin 5) :
    (deRhamMap (secPullback π₂TH_comp_sTH hWU) 2
        (FptCechOmegaLift.ThetaForm (zSec genericH_isHomogeneous k hU)
          (fun s => KaehlerDifferential.D K _ (zSec genericH_isHomogeneous k hU s)) i j)).1 =
      thetaFormVal (secRes sU1xTK hk ∘ v5Rect k)
        (fun s => KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk (z5Rect k s))) i j := by
  rw [deRhamMap_ThetaForm, ThetaForm_val_eq_thetaFormVal]
  have hz : (secPullback π₂TH_comp_sTH hWU ∘ zSec genericH_isHomogeneous k hU) =
      secRes sU1xTK hk ∘ z5Rect k :=
    funext fun s => secPullback_zSec k hU hWU hk s
  have hDz : (kaehlerMap (secPullback π₂TH_comp_sTH hWU) ∘
        fun s => KaehlerDifferential.D K _ (zSec genericH_isHomogeneous k hU s)) =
      fun s => KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk (z5Rect k s)) :=
    funext fun s => by simp only [Function.comp_apply, kaehlerMap_D, secPullback_zSec k hU hWU hk s]
  have hv : (fun s => (FptCechOmegaLift.wt5 s : Sec sU1xTK W) * (secRes sU1xTK hk ∘ z5Rect k) s) =
      secRes sU1xTK hk ∘ v5Rect k :=
    funext fun s => by simp only [Function.comp_apply, v5Rect, map_mul, map_natCast, wt5_compat]
  rw [hz, hDz, hv]

/-- `π₂TH⁻¹(D_+(G_i · x_k))` equals the basic open `D_+(GRect k i)` inside `rectOpen k`. -/
lemma preimage_basicOpen_gk_eq_basicOpen (i : Fin 5) (k : Fin 4) :
    letI := CyclicGradRing.gradedRing genericH_isHomogeneous
    π₂TH ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
        (G_hom FptSymbols.genericH i * Z_hom FptSymbols.genericH k.castSucc) =
      U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k) (GRect k i)) := by
  let _ : GradedRing (CyclicGradRing.grade K FptSymbols.genericH) :=
    CyclicGradRing.gradedRing genericH_isHomogeneous
  let xk := CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)
  let gi := G_hom FptSymbols.genericH i
  have hgi_mem : gi ∈ TKGrad (6 - wt5 i) := by
    rw [← wt5_compat i]; exact G_hom_mem genericH_isHomogeneous i
  have hgi_pos : 0 < 6 - wt5 i := by fin_cases i <;> decide
  let gAlg : TKChartRing k :=
    HomogeneousLocalization.Away.mk TKGrad (ofBase_X_mem_TKGrad k) (6 - wt5 i) gi
      (by rw [smul_eq_mul, mul_one]; exact hgi_mem)
  have hDgk_tk : Proj.basicOpen TKGrad (gi * Z_hom FptSymbols.genericH k.castSucc) =
      T_K.basicOpen (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k gAlg)) := by
    let ιk := Proj.awayι TKGrad xk (ofBase_X_mem_TKGrad k) Nat.zero_lt_one
    have hrk : ιk.opensRange = tkOpen4 k :=
      Proj.opensRange_awayι TKGrad xk (ofBase_X_mem_TKGrad k) Nat.zero_lt_one
    have hle : ⊤ ≤ ιk ⁻¹ᵁ tkOpen4 k := by rw [← hrk]; exact ιk.preimage_opensRange.ge
    have hmul_eq : Proj.basicOpen TKGrad (gi * Z_hom FptSymbols.genericH k.castSucc) =
        Proj.basicOpen TKGrad gi ⊓ tkOpen4 k := by
      rw [Z_hom_castSucc]; apply Opens.ext; ext p
      change gi * xk ∉ p.asHomogeneousIdeal ↔ gi ∉ p.asHomogeneousIdeal ∧ xk ∉ p.asHomogeneousIdeal
      constructor
      · intro h; exact ⟨fun h1 => h (Ideal.mul_mem_right _ _ h1), fun h2 => h (Ideal.mul_mem_left _ _ h2)⟩
      · rintro ⟨h1, h2⟩ hm; exact (p.isPrime.mem_or_mem hm).elim h1 h2
    have helem : HomogeneousLocalization.Away.isLocalizationElem (ofBase_X_mem_TKGrad k) hgi_mem = gAlg := by
      apply HomogeneousLocalization.val_injective
      simp only [HomogeneousLocalization.Away.isLocalizationElem, gAlg,
        HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk, pow_one]
    have hpre_LHS : ιk ⁻¹ᵁ Proj.basicOpen TKGrad (gi * Z_hom FptSymbols.genericH k.castSucc) =
        PrimeSpectrum.basicOpen gAlg := by
      rw [hmul_eq, Scheme.Hom.preimage_inf, eq_top_iff.mpr hle, inf_top_eq, ← helem]
      exact Proj.awayι_preimage_basicOpen TKGrad (ofBase_X_mem_TKGrad k) Nat.zero_lt_one hgi_mem hgi_pos
    have hpre_RHS : ιk ⁻¹ᵁ T_K.basicOpen (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k gAlg)) =
        PrimeSpectrum.basicOpen gAlg := by
      rw [Scheme.preimage_basicOpen]
      have hres_top := Scheme.basicOpen_res (Spec (CommRingCat.of (TKChartRing k)))
        ((ιk.app (tkOpen4 k)).hom (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k gAlg)))
        (homOfLE hle).op
      rw [top_inf_eq] at hres_top
      rw [← hres_top]
      change (Spec (CommRingCat.of (TKChartRing k))).basicOpen
        ((ιk.appLE (tkOpen4 k) ⊤ hle).hom (tkChartSecEquiv k gAlg)) = _
      rw [basicOpen_eq_of_affine']
      have hinv : (Scheme.ΓSpecIso (CommRingCat.of (TKChartRing k))).hom
          ((ιk.appLE (tkOpen4 k) ⊤ hle).hom (tkChartSecEquiv k gAlg)) = gAlg :=
        (tkChartSecEquiv k).symm_apply_apply gAlg
      rw [hinv]
    have hpre_eq := hpre_LHS.trans hpre_RHS.symm
    apply Opens.ext; ext p; constructor
    · intro hp
      have hpk : p ∈ tkOpen4 k := (hmul_eq ▸ hp).2
      obtain ⟨q, hqp⟩ := hrk.symm ▸ hpk
      have hq : q ∈ ιk ⁻¹ᵁ Proj.basicOpen TKGrad (gi * Z_hom FptSymbols.genericH k.castSucc) := by
        rw [Scheme.Hom.mem_preimage, hqp]; exact hp
      rw [hpre_eq, Scheme.Hom.mem_preimage, hqp] at hq
      exact hq
    · intro hp
      obtain ⟨q, hqp⟩ := hrk.symm ▸ T_K.basicOpen_le _ hp
      have hq : q ∈ ιk ⁻¹ᵁ T_K.basicOpen (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k gAlg)) := by
        rw [Scheme.Hom.mem_preimage, hqp]; exact hp
      rw [← hpre_eq, Scheme.Hom.mem_preimage, hqp] at hq
      exact hq
  -- Identify `secPullback π₂TH (tkChartSecEquiv k gAlg) = GRect k i`!
  have hGSec_eq : GSec genericH_isHomogeneous k (tkOpen4_eq_basicOpen_Z k).le i =
      tkChartSecEquiv k gAlg := by
    rw [← awayToSection_eq_tkChartSecEquiv]
    have hZ : Z_hom FptSymbols.genericH k.castSucc = xk := Z_hom_castSucc FptSymbols.genericH k
    have hmk : ∀ (f : CyclicGradRing K FptSymbols.genericH) (hf : f = xk)
        (hfm : f ∈ TKGrad 1) (hUf : tkOpen4 k ≤ Proj.basicOpen TKGrad f) (n : ℕ) (hn : n = 6 - wt5 i)
        (x : CyclicGradRing K FptSymbols.genericH) (hx1 : x ∈ TKGrad (n • 1)) (hx2 : x ∈ TKGrad ((6 - wt5 i) • 1)),
        (Proj.awayToSection TKGrad f ≫ (THScheme genericH_isHomogeneous).presheaf.map (homOfLE hUf).op).hom
            (HomogeneousLocalization.Away.mk TKGrad hfm n x hx1) =
          (Proj.awayToSection TKGrad xk).hom
            (HomogeneousLocalization.Away.mk TKGrad (ofBase_X_mem_TKGrad k) (6 - wt5 i) x hx2) := by
      intro f hf hfm hUf n hn x hx1 hx2; subst hf; subst hn
      change (Proj.awayToSection TKGrad xk ≫ T_K.presheaf.map (𝟙 _)).hom _ = _
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact hmk (Z_hom FptSymbols.genericH k.castSucc) hZ _ (tkOpen4_eq_basicOpen_Z k).le
      (6 - FptCechOmegaLift.wt5 i) (by rw [wt5_compat]) gi _ _
  have hpb_G : secPullback prodDataU1xTK.h₂ (prodRect_le_snd prodDataU1xTK.π₁ prodDataU1xTK.π₂ ⊤ (tkOpen4 k))
      (tkChartSecEquiv k gAlg) = GRect k i := by
    have h1 := secPullback_GSec k (tkOpen4_eq_basicOpen_Z k).le
      (by rw [π₂TH_eq_π₂, ← rectOpen_eq_preimage]) (le_refl (rectOpen k)) i
    rw [secRes_id, AlgHom.id_apply, hGSec_eq] at h1
    have hcongr : ∀ (f g : U1_x_TK ⟶ T_K) (hfg : f = g)
        (s1 s2 : T_K ⟶ Spec (CommRingCat.of K)) (hs : s1 = s2)
        (sf : f ≫ s1 = sU1xTK) (sg : g ≫ s2 = sU1xTK)
        (hle1 : rectOpen k ≤ f ⁻¹ᵁ tkOpen4 k) (hle2 : rectOpen k ≤ g ⁻¹ᵁ tkOpen4 k) (x : Sec s1 (tkOpen4 k)),
        secPullback sf hle1 x = secPullback sg hle2 (hs ▸ x) := by
      intro f g hfg s1 s2 hs sf sg; subst hfg; subst hs; intro _ _ _; rfl
    exact (hcongr π₂TH prodDataU1xTK.π₂ π₂TH_eq_π₂ (sTH genericH_isHomogeneous) sTK
      FptCechOmegaLift.sTH_genericH_eq_sTK π₂TH_comp_sTH prodDataU1xTK.h₂ _ _
      (tkChartSecEquiv k gAlg)).symm.trans h1
  change π₂TH ⁻¹ᵁ Proj.basicOpen TKGrad (gi * Z_hom FptSymbols.genericH k.castSucc) = _
  rw [π₂TH_eq_π₂, hDgk_tk, Scheme.preimage_basicOpen]
  have hres := Scheme.basicOpen_res U1_x_TK
    ((prodDataU1xTK.π₂.app (tkOpen4 k)).hom (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k gAlg)))
    (homOfLE (prodRect_le_snd prodDataU1xTK.π₁ prodDataU1xTK.π₂ ⊤ (tkOpen4 k))).op
  have hle_bo : U1_x_TK.basicOpen
      ((prodDataU1xTK.π₂.app (tkOpen4 k)).hom (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k gAlg))) ≤
      prodRect prodDataU1xTK.π₁ prodDataU1xTK.π₂ ⊤ (tkOpen4 k) := by
    change _ ≤ rectOpen k
    rw [rectOpen_eq_preimage k]; exact U1_x_TK.basicOpen_le _
  rw [inf_eq_right.mpr hle_bo] at hres
  rw [← hres]
  exact congrArg U1_x_TK.basicOpen hpb_G

end PullbackOmegaRToU1xTK

/-! ## Part 3: 80-Open Common Refinement `cov80` and Exact Cup-Coboundary Identity -/

section Cover80AndCupIdentity

/-- Indexing equivalence `Fin 5 × Fin 16 ≃ Fin 80`. -/
def e80 : Fin 5 × Fin 16 ≃ Fin 80 := finProdFinEquiv

/-- The 80-open cover sets `open80 (r, b) := open20 (r, idxK b) ⊓ π₂TH⁻¹(cov16_TK.open_ b)`. -/
def open80 (rb : Fin 5 × Fin 16) : U1_x_TK.Opens :=
  open20 (rb.1, idxK rb.2) ⊓ (π₂TH ⁻¹ᵁ cov16_TK.open_ rb.2)

lemma open80_le_open20 (rb : Fin 5 × Fin 16) :
    open80 rb ≤ open20 (rb.1, idxK rb.2) := inf_le_left

lemma open80_le_preimage_cov16 (rb : Fin 5 × Fin 16) :
    open80 rb ≤ π₂TH ⁻¹ᵁ cov16_TK.open_ rb.2 := inf_le_right

lemma open80_le_rectOpen (rb : Fin 5 × Fin 16) :
    open80 rb ≤ rectOpen (idxK rb.2) :=
  (open80_le_open20 rb).trans (open20_le_rectOpen (rb.1, idxK rb.2))

private lemma rectOpen_inf_rectOpen_eq_basicOpen (ℓ k : Fin 4) :
    rectOpen ℓ ⊓ rectOpen k = U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k) (coordRect k ℓ)) := by
  have h1 : tkOpen4 ℓ ⊓ tkOpen4 k =
      T_K.basicOpen (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k (tkCoordAlg k ℓ))) := by
    let xk := CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)
    let ιk := Proj.awayι TKGrad xk (ofBase_X_mem_TKGrad k) Nat.zero_lt_one
    have hrk : ιk.opensRange = tkOpen4 k :=
      Proj.opensRange_awayι TKGrad xk (ofBase_X_mem_TKGrad k) Nat.zero_lt_one
    have hle : ⊤ ≤ ιk ⁻¹ᵁ tkOpen4 k := by rw [← hrk]; exact ιk.preimage_opensRange.ge
    have helem : HomogeneousLocalization.Away.isLocalizationElem
        (ofBase_X_mem_TKGrad k) (ofBase_X_mem_TKGrad ℓ) = tkCoordAlg k ℓ := by
      apply HomogeneousLocalization.val_injective
      simp only [HomogeneousLocalization.Away.isLocalizationElem, tkCoordAlg,
        HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk, pow_one]
    have hpre_LHS : ιk ⁻¹ᵁ (tkOpen4 ℓ ⊓ tkOpen4 k) = PrimeSpectrum.basicOpen (tkCoordAlg k ℓ) := by
      rw [Scheme.Hom.preimage_inf, eq_top_iff.mpr hle, inf_top_eq, ← helem]
      exact Proj.awayι_preimage_basicOpen TKGrad (ofBase_X_mem_TKGrad k) Nat.zero_lt_one
        (ofBase_X_mem_TKGrad ℓ) Nat.zero_lt_one
    have hpre_RHS : ιk ⁻¹ᵁ T_K.basicOpen (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k (tkCoordAlg k ℓ))) =
        PrimeSpectrum.basicOpen (tkCoordAlg k ℓ) := by
      rw [Scheme.preimage_basicOpen]
      have hres_top := Scheme.basicOpen_res (Spec (CommRingCat.of (TKChartRing k)))
        ((ιk.app (tkOpen4 k)).hom (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k (tkCoordAlg k ℓ))))
        (homOfLE hle).op
      rw [top_inf_eq] at hres_top
      rw [← hres_top]
      change (Spec (CommRingCat.of (TKChartRing k))).basicOpen
        ((ιk.appLE (tkOpen4 k) ⊤ hle).hom (tkChartSecEquiv k (tkCoordAlg k ℓ))) = _
      rw [basicOpen_eq_of_affine']
      have hinv : (Scheme.ΓSpecIso (CommRingCat.of (TKChartRing k))).hom
          ((ιk.appLE (tkOpen4 k) ⊤ hle).hom (tkChartSecEquiv k (tkCoordAlg k ℓ))) =
          tkCoordAlg k ℓ :=
        (tkChartSecEquiv k).symm_apply_apply (tkCoordAlg k ℓ)
      rw [hinv]
    have hpre_eq := hpre_LHS.trans hpre_RHS.symm
    apply Opens.ext; ext p; constructor
    · intro hp
      obtain ⟨q, hqp⟩ := hrk.symm ▸ hp.2
      have hq : q ∈ ιk ⁻¹ᵁ (tkOpen4 ℓ ⊓ tkOpen4 k) := by rw [Scheme.Hom.mem_preimage, hqp]; exact hp
      rw [hpre_eq, Scheme.Hom.mem_preimage, hqp] at hq; exact hq
    · intro hp
      obtain ⟨q, hqp⟩ := hrk.symm ▸ T_K.basicOpen_le _ hp
      have hq : q ∈ ιk ⁻¹ᵁ T_K.basicOpen (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k (tkCoordAlg k ℓ))) := by
        rw [Scheme.Hom.mem_preimage, hqp]; exact hp
      rw [← hpre_eq, Scheme.Hom.mem_preimage, hqp] at hq; exact hq
  have hpre := congrArg (prodDataU1xTK.π₂ ⁻¹ᵁ ·) h1
  rw [Scheme.Hom.preimage_inf, ← rectOpen_eq_preimage ℓ, ← rectOpen_eq_preimage k,
    Scheme.preimage_basicOpen] at hpre
  have hres_g1 := Scheme.basicOpen_res U1_x_TK
    ((prodDataU1xTK.π₂.app (tkOpen4 k)).hom (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k (tkCoordAlg k ℓ))))
    (homOfLE (prodRect_le_snd prodDataU1xTK.π₁ prodDataU1xTK.π₂ ⊤ (tkOpen4 k))).op
  have hle_bo : U1_x_TK.basicOpen
      ((prodDataU1xTK.π₂.app (tkOpen4 k)).hom (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k (tkCoordAlg k ℓ)))) ≤
      prodRect prodDataU1xTK.π₁ prodDataU1xTK.π₂ ⊤ (tkOpen4 k) := by
    change _ ≤ rectOpen k
    rw [rectOpen_eq_preimage k]; exact U1_x_TK.basicOpen_le _
  rw [inf_eq_right.mpr hle_bo] at hres_g1
  exact hpre.trans hres_g1.symm

private lemma basicOpen_inf_rectOpen_eq_basicOpen (ℓ k : Fin 4)
    (gℓ : Sec sU1xTK (rectOpen ℓ)) (gk : Sec sU1xTK (rectOpen k)) (w : ℕ)
    (hscale : secRes sU1xTK (inf_le_left : rectOpen ℓ ⊓ rectOpen k ≤ rectOpen ℓ) gℓ =
      (mkRectTransData k ℓ inf_le_right inf_le_left).L.1 ^ w *
        secRes sU1xTK (inf_le_right : rectOpen ℓ ⊓ rectOpen k ≤ rectOpen k) gk) :
    U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen ℓ) gℓ) ⊓ rectOpen k =
      U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k) (coordRect k ℓ * gk)) := by
  set W := rectOpen ℓ ⊓ rectOpen k
  have hWk : W ≤ rectOpen k := inf_le_right
  have hWℓ : W ≤ rectOpen ℓ := inf_le_left
  have hrect := rectOpen_inf_rectOpen_eq_basicOpen ℓ k
  have hres_ℓ : U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen ℓ) gℓ) ⊓ rectOpen k =
      U1_x_TK.basicOpen (secToΓ sU1xTK W (secRes sU1xTK hWℓ gℓ)) := by
    have h1 := Scheme.basicOpen_res U1_x_TK (secToΓ sU1xTK (rectOpen ℓ) gℓ) (homOfLE hWℓ).op
    change _ = U1_x_TK.basicOpen ((U1_x_TK.presheaf.map (homOfLE hWℓ).op).hom (secToΓ sU1xTK (rectOpen ℓ) gℓ))
    rw [h1]
    apply Opens.ext; ext x; constructor
    · rintro ⟨hx1, hx2⟩; exact ⟨⟨U1_x_TK.basicOpen_le _ hx1, hx2⟩, hx1⟩
    · rintro ⟨⟨_, hx2⟩, hx1⟩; exact ⟨hx1, hx2⟩
  have hres_k : U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k) (coordRect k ℓ * gk)) =
      U1_x_TK.basicOpen (secToΓ sU1xTK W (secRes sU1xTK hWk gk)) := by
    rw [map_mul, Scheme.basicOpen_mul, ← hrect]
    exact (Scheme.basicOpen_res U1_x_TK (secToΓ sU1xTK (rectOpen k) gk) (homOfLE hWk).op).symm
  rw [hres_ℓ, hres_k, hscale]
  change U1_x_TK.basicOpen (secToΓ sU1xTK W ((mkRectTransData k ℓ inf_le_right inf_le_left).L.1 ^ w) *
      secToΓ sU1xTK W (secRes sU1xTK hWk gk)) = _
  rw [Scheme.basicOpen_mul,
    Scheme.basicOpen_of_isUnit U1_x_TK (show IsUnit (secToΓ sU1xTK W ((mkRectTransData k ℓ inf_le_right inf_le_left).L.1 ^ w))
      from (mkRectTransData k ℓ inf_le_right inf_le_left).L.isUnit.pow w),
    inf_eq_right.mpr (U1_x_TK.basicOpen_le _)]

lemma open80_eq_basicOpen (rb : Fin 5 × Fin 16) :
    open80 rb = U1_x_TK.basicOpen
      (secToΓ sU1xTK (rectOpen (idxK rb.2))
        (fRect (idxK rb.2) rb.1.castSucc * GRect (idxK rb.2) (idxI rb.2))) := by
  dsimp only [open80]
  have h1 : open20 (rb.1, idxK rb.2) =
      U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen (idxK rb.2)) (fRect (idxK rb.2) rb.1.castSucc)) := rfl
  have h2 : π₂TH ⁻¹ᵁ cov16_TK.open_ rb.2 =
      U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen (idxK rb.2)) (GRect (idxK rb.2) (idxI rb.2))) :=
    preimage_basicOpen_gk_eq_basicOpen (idxI rb.2) (idxK rb.2)
  rw [h1, h2, ← U1_x_TK.basicOpen_mul, ← map_mul]

lemma open80_inf_rectOpen_eq_basicOpen (rb : Fin 5 × Fin 16) (k0 : Fin 4) :
    open80 rb ⊓ rectOpen k0 = U1_x_TK.basicOpen
      (secToΓ sU1xTK (rectOpen k0)
        (coordRect k0 (idxK rb.2) * fRect k0 rb.1.castSucc * GRect k0 (idxI rb.2))) := by
  let k := idxK rb.2
  have h20 : open20 (rb.1, k) ⊓ rectOpen k0 = U1_x_TK.basicOpen
      (secToΓ sU1xTK (rectOpen k0) (coordRect k0 k * fRect k0 rb.1.castSucc)) :=
    basicOpen_inf_rectOpen_eq_basicOpen k k0 (fRect k rb.1.castSucc) (fRect k0 rb.1.castSucc)
      (gysinWt rb.1.castSucc) ((mkRectTransData k0 k inf_le_right inf_le_left).f_eq rb.1.castSucc)
  have hG : (π₂TH ⁻¹ᵁ cov16_TK.open_ rb.2) ⊓ rectOpen k0 =
      U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k0) (coordRect k0 k * GRect k0 (idxI rb.2))) := by
    have hpre : π₂TH ⁻¹ᵁ cov16_TK.open_ rb.2 =
        U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k) (GRect k (idxI rb.2))) :=
      preimage_basicOpen_gk_eq_basicOpen (idxI rb.2) k
    rw [hpre]
    exact basicOpen_inf_rectOpen_eq_basicOpen k k0 (GRect k (idxI rb.2)) (GRect k0 (idxI rb.2))
      (6 - wt5 (idxI rb.2)) ((mkRectTransData k0 k inf_le_right inf_le_left).G_eq (idxI rb.2))
  calc open80 rb ⊓ rectOpen k0
      = (open20 (rb.1, k) ⊓ rectOpen k0) ⊓ ((π₂TH ⁻¹ᵁ cov16_TK.open_ rb.2) ⊓ rectOpen k0) := by
          apply Opens.ext; ext x
          change (x ∈ open20 (rb.1, k) ∧ x ∈ π₂TH ⁻¹ᵁ cov16_TK.open_ rb.2) ∧ x ∈ rectOpen k0 ↔
            (x ∈ open20 (rb.1, k) ∧ x ∈ rectOpen k0) ∧ (x ∈ π₂TH ⁻¹ᵁ cov16_TK.open_ rb.2 ∧ x ∈ rectOpen k0)
          tauto
    _ = U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k0) (coordRect k0 k * fRect k0 rb.1.castSucc)) ⊓
          U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k0) (coordRect k0 k * GRect k0 (idxI rb.2))) := by
          rw [h20, hG]
    _ = U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k0)
          ((coordRect k0 k * fRect k0 rb.1.castSucc) * (coordRect k0 k * GRect k0 (idxI rb.2)))) := by
          rw [← U1_x_TK.basicOpen_mul, ← map_mul]
    _ = U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k0)
          (coordRect k0 k * fRect k0 rb.1.castSucc * GRect k0 (idxI rb.2))) := by
          have hsq : coordRect k0 k * fRect k0 rb.1.castSucc * (coordRect k0 k * GRect k0 (idxI rb.2)) =
              coordRect k0 k * (coordRect k0 k * fRect k0 rb.1.castSucc * GRect k0 (idxI rb.2)) := by ring
          rw [hsq, map_mul, U1_x_TK.basicOpen_mul]
          apply Opens.ext; ext x; constructor
          · exact fun h => h.2
          · intro h
            refine ⟨?_, h⟩
            have h' : x ∈ U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k0) (coordRect k0 k)) ⊓
                U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen k0) (fRect k0 rb.1.castSucc * GRect k0 (idxI rb.2))) := by
              rwa [← U1_x_TK.basicOpen_mul, ← map_mul, ← mul_assoc]
            exact h'.1

/-- The 80-open affine cover of `U₁ ×_K T_K` refining both `cov20` and `π₂TH⁻¹(cov16_TK)`. -/
abbrev cov80 : FinAffineCover U1_x_TK where
  m := 80
  open_ a := open80 (e80.symm a)
  isAffine a := by
    rw [open80_eq_basicOpen]
    exact (isAffineOpen_rectOpen (idxK (e80.symm a).2)).basicOpen _
  covers := by
    refine top_le_iff.mp fun x _ => Opens.mem_iSup.mpr ?_
    have hx16 : π₂TH x ∈ ⨆ b : Fin cov16_TK.m, cov16_TK.open_ b := by
      rw [cov16_TK.covers]; trivial
    obtain ⟨b, hb⟩ := Opens.mem_iSup.mp hx16
    let b16 : Fin 16 := b
    have hb16 : π₂TH x ∈ cov16_TK.open_ b16 := hb
    have hxrect : x ∈ rectOpen (idxK b16) := by
      rw [rectOpen_eq_preimage, ← π₂TH_eq_π₂]
      change π₂TH x ∈ tkOpen4 (idxK b16)
      rw [tkOpen4_eq_basicOpen_Z]
      exact basicOpen_gk_le_Z genericH_isHomogeneous (idxI b16) (idxK b16) hb16
    have hx20 : x ∈ ⨆ a : Fin cov20.m, cov20.open_ a := by
      rw [cov20.covers]; trivial
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hx20
    let r := (e20.symm a).1
    let ℓ := (e20.symm a).2
    have hxr : x ∈ open20 (r, idxK b16) := by
      have ha' : x ∈ open20 (r, ℓ) := ha
      have h1 : x ∈ open20 (r, ℓ) ⊓ rectOpen (idxK b16) := ⟨ha', hxrect⟩
      have h2 := basicOpen_inf_rectOpen_eq_basicOpen ℓ (idxK b16)
        (fRect ℓ r.castSucc) (fRect (idxK b16) r.castSucc)
        (gysinWt r.castSucc) ((mkRectTransData (idxK b16) ℓ inf_le_right inf_le_left).f_eq r.castSucc)
      change x ∈ U1_x_TK.basicOpen (secToΓ sU1xTK (rectOpen ℓ) (fRect ℓ r.castSucc)) ⊓ rectOpen (idxK b16) at h1
      rw [h2, map_mul, U1_x_TK.basicOpen_mul] at h1
      exact h1.2
    refine ⟨e80 (r, b16), ?_⟩
    change x ∈ open80 (e80.symm (e80 (r, b16)))
    rw [Equiv.symm_apply_apply]
    exact ⟨hxr, hb16⟩

/-- Refinement index map `ρ80_20 : cov80 → cov20`. -/
def ρ80_20 (a : Fin 80) : Fin 20 :=
  e20 ((e80.symm a).1, idxK (e80.symm a).2)

lemma hρ80_20 (a : Fin 80) : cov80.open_ a ≤ cov20.open_ (ρ80_20 a) := by
  dsimp only [cov80, cov20, ρ80_20]
  rw [Equiv.symm_apply_apply]
  exact open80_le_open20 (e80.symm a)

/-- Refinement index map `ρ80_16 : cov80 → cov16_TK`. -/
def ρ80_16 (a : Fin 80) : Fin 16 := (e80.symm a).2

lemma hρ80_16 (a : Fin 80) : cov80.open_ a ≤ π₂TH ⁻¹ᵁ cov16_TK.open_ (ρ80_16 a) :=
  open80_le_preimage_cov16 (e80.symm a)

/-- Every intersection of opens in `cov80` is a basic localization of `rectOpen (idxK (e80.symm (α 0)).2)`. -/
lemma cov80_opensInter_isLocalization {q : ℕ} (α : Fin (q + 1) → Fin 80) :
    let k0 := idxK (e80.symm (α 0)).2
    ∃ g : Sec sU1xTK (rectOpen k0),
      letI : Algebra (Sec sU1xTK (rectOpen k0)) (Sec sU1xTK (opensInter cov80.open_ α)) :=
        (secRes sU1xTK ((opensInter_le cov80.open_ α 0).trans (open80_le_rectOpen _))).toRingHom.toAlgebra
      IsLocalization.Away g (Sec sU1xTK (opensInter cov80.open_ α)) :=
  isLocalization_away_basicOpen_inter (isAffineOpen_rectOpen (idxK (e80.symm (α 0)).2))
    (fun i => cov80.open_ (α i))
    (fun i => ⟨_, open80_inf_rectOpen_eq_basicOpen (e80.symm (α i)) (idxK (e80.symm (α 0)).2)⟩)
    (open80_le_rectOpen (e80.symm (α 0)))

private lemma isUnit_six_cup : IsUnit (6 : K) :=
  IsUnit.mk0 (6 : K) (by norm_num)

private lemma refinementMap_apply_80_20 (n p q : ℕ) (h : PLift (p + q = n))
    (c : (cechDeRhamBicomplex sU1xTK cov20).totObj n) (α : Fin (q + 1) → Fin 80) :
    (refinementMap sU1xTK cov20 cov80 ρ80_20 hρ80_20).f (Int.ofNat n) c p q h α =
      deRhamSecRes sU1xTK
        (show opensInter cov80.open_ α ≤ opensInter cov20.open_ (ρ80_20 ∘ α) from
          le_iInf fun k => (opensInter_le cov80.open_ α k).trans (hρ80_20 (α k)))
        p (c p q h (ρ80_20 ∘ α)) :=
  refinementMap_apply sU1xTK cov20 cov80 ρ80_20 hρ80_20 n p q h c α

/-- The restricted Gysin 4-cocycle on `cov80`. -/
def gysin80 : (cechDeRhamBicomplex sU1xTK cov80).totObj 4 :=
  (refinementMap sU1xTK cov20 cov80 ρ80_20 hρ80_20).f (Int.ofNat 4) gysinDataU1xTK.cocycle

/-- The pulled-back Carlson–Griffiths 3-cocycle on `cov80`. -/
def omega80 : (cechDeRhamBicomplex sU1xTK cov80).totObj 3 :=
  (pullbackChainMap π₂TH_comp_sTH cov80 cov16_TK ρ80_16 hρ80_16).f (Int.ofNat 3)
    (omegaR_cochain genericH_isHomogeneous P4_test_isHomogeneous isUnit_six_cup genericH_smooth)

lemma gysin80_eq_zero_of_ne {p q : ℕ} (hpq : PLift (p + q = 4))
    (h22 : ¬ (p = 2 ∧ q = 2)) (h31 : ¬ (p = 3 ∧ q = 1)) (α : Fin (q + 1) → Fin 80) :
    gysin80 p q hpq α = 0 := by
  change (refinementMap sU1xTK cov20 cov80 ρ80_20 hρ80_20).f (Int.ofNat 4)
    gysinDataU1xTK.cocycle p q hpq α = 0
  rw [refinementMap_apply_80_20]
  have h0 : gysinDataU1xTK.cocycle p q hpq (ρ80_20 ∘ α) = 0 := by
    unfold FiveOpenGysinData.cocycle
    split_ifs with hp2 hq2 hp3 hq1
    · exact (h22 ⟨hp2, hq2⟩).elim
    · rfl
    · exact (h31 ⟨hp3, hq1⟩).elim
    · rfl
    · rfl
  rw [h0, map_zero]

lemma omega80_eq_zero_of_ne {p q : ℕ} (hpq : PLift (p + q = 3))
    (h30 : ¬ (p = 3 ∧ q = 0)) (h21 : ¬ (p = 2 ∧ q = 1)) (α : Fin (q + 1) → Fin 80) :
    omega80 p q hpq α = 0 := by
  have h0 : omegaR_cochain genericH_isHomogeneous P4_test_isHomogeneous isUnit_six_cup genericH_smooth
      p q hpq (ρ80_16 ∘ α) = 0 := by
    unfold omegaR_cochain
    match p, q with
    | 3, 0 => exact (h30 ⟨rfl, rfl⟩).elim
    | 2, 1 => exact (h21 ⟨rfl, rfl⟩).elim
    | 0, _ | 1, _ | 2, 0 | 2, _ + 2 | 3, _ + 1 | _ + 4, _ => rfl
  change deRhamMap (secPullback π₂TH_comp_sTH _) p
    (omegaR_cochain genericH_isHomogeneous P4_test_isHomogeneous isUnit_six_cup genericH_smooth
      p q hpq (ρ80_16 ∘ α)) = 0
  rw [h0, map_zero]

/-- Explicit evaluation of `gysin80 2 2` in chart `k0 = idxK (e80.symm (α 0)).2`. -/
lemma gysin80_22_eq (α : Fin 3 → Fin 80) :
    let k0 := idxK (e80.symm (α 0)).2
    let hk0 : opensInter cov80.open_ α ≤ rectOpen k0 :=
      (opensInter_le cov80.open_ α 0).trans (open80_le_rectOpen _)
    gysin80 2 2 ⟨rfl⟩ α =
      gysinA (K := K) (secRes sU1xTK hk0 ∘ fRect k0)
        (e80.symm (α 0)).1 (e80.symm (α 1)).1 (e80.symm (α 2)).1 := by
  intro k0 hk0
  change (refinementMap sU1xTK cov20 cov80 ρ80_20 hρ80_20).f (Int.ofNat 4)
    gysinDataU1xTK.cocycle 2 2 ⟨rfl⟩ α = _
  rw [refinementMap_apply_80_20]
  have hc : gysinDataU1xTK.cocycle 2 2 ⟨rfl⟩ (ρ80_20 ∘ α) = gysinDataU1xTK.compA (ρ80_20 ∘ α) := rfl
  rw [hc]
  have htag : ∀ m : Fin 3, gysinDataU1xTK.tag ((ρ80_20 ∘ α) m) = (e80.symm (α m)).1 := fun m => by
    dsimp only [Function.comp_apply, gysinDataU1xTK, ρ80_20]
    rw [Equiv.symm_apply_apply]
  have hle : opensInter cov80.open_ α ≤ opensInter cov20.open_ (ρ80_20 ∘ α) :=
    le_iInf fun k => (opensInter_le cov80.open_ α k).trans (hρ80_20 (α k))
  have hmap := gysinA_map (K := K) (secRes sU1xTK hle) (gysinDataU1xTK.interF (ρ80_20 ∘ α))
    (gysinDataU1xTK.interF_unit (ρ80_20 ∘ α) 0)
    (gysinDataU1xTK.interF_unit (ρ80_20 ∘ α) 1)
    (gysinDataU1xTK.interF_unit (ρ80_20 ∘ α) 2)
  change deRhamMap (secRes sU1xTK hle) 2
      (gysinA (K := K) (gysinDataU1xTK.interF (ρ80_20 ∘ α))
        (gysinDataU1xTK.tag ((ρ80_20 ∘ α) 0)) (gysinDataU1xTK.tag ((ρ80_20 ∘ α) 1))
        (gysinDataU1xTK.tag ((ρ80_20 ∘ α) 2))) = _
  rw [hmap, htag 0, htag 1, htag 2]
  have hf_eq : (secRes sU1xTK hle ∘ gysinDataU1xTK.interF (ρ80_20 ∘ α)) =
      (secRes sU1xTK hk0 ∘ fRect k0) := by
    funext i
    have he : e20.symm ((ρ80_20 ∘ α) 0) = ((e80.symm (α 0)).1, k0) := Equiv.symm_apply_apply e20 _
    have haux : ∀ (p : Fin 5 × Fin 4) (hp : p = ((e80.symm (α 0)).1, k0))
        (h1 : opensInter cov20.open_ (ρ80_20 ∘ α) ≤ open20 p),
        secRes sU1xTK hle (secRes sU1xTK h1 (secRes sU1xTK (open20_le_rectOpen p) (fRect p.2 i))) =
          secRes sU1xTK hk0 (fRect k0 i) := by
      intro p hp h1; subst hp
      rw [← AlgHom.comp_apply, secRes_comp, ← AlgHom.comp_apply, secRes_comp]
    exact haux (e20.symm ((ρ80_20 ∘ α) 0)) he (opensInter_le cov20.open_ (ρ80_20 ∘ α) 0)
  rw [hf_eq]

/-- Explicit evaluation of `gysin80 3 1` in chart `k0 = idxK (e80.symm (α 0)).2`. -/
lemma gysin80_31_eq (α : Fin 2 → Fin 80) :
    let k0 := idxK (e80.symm (α 0)).2
    let hk0 : opensInter cov80.open_ α ≤ rectOpen k0 :=
      (opensInter_le cov80.open_ α 0).trans (open80_le_rectOpen _)
    gysin80 3 1 ⟨rfl⟩ α =
      gysinB (K := K) (secRes sU1xTK hk0 ∘ fRect k0)
        (e80.symm (α 0)).1 (e80.symm (α 1)).1 := by
  intro k0 hk0
  change (refinementMap sU1xTK cov20 cov80 ρ80_20 hρ80_20).f (Int.ofNat 4)
    gysinDataU1xTK.cocycle 3 1 ⟨rfl⟩ α = _
  rw [refinementMap_apply_80_20]
  have hc : gysinDataU1xTK.cocycle 3 1 ⟨rfl⟩ (ρ80_20 ∘ α) = gysinDataU1xTK.compB (ρ80_20 ∘ α) := rfl
  rw [hc]
  have htag : ∀ m : Fin 2, gysinDataU1xTK.tag ((ρ80_20 ∘ α) m) = (e80.symm (α m)).1 := fun m => by
    dsimp only [Function.comp_apply, gysinDataU1xTK, ρ80_20]
    rw [Equiv.symm_apply_apply]
  have hle : opensInter cov80.open_ α ≤ opensInter cov20.open_ (ρ80_20 ∘ α) :=
    le_iInf fun k => (opensInter_le cov80.open_ α k).trans (hρ80_20 (α k))
  have hmap := gysinB_map (K := K) (secRes sU1xTK hle) (gysinDataU1xTK.interF (ρ80_20 ∘ α))
    (gysinDataU1xTK.interF_unit (ρ80_20 ∘ α) 0)
    (gysinDataU1xTK.interF_unit (ρ80_20 ∘ α) 1)
  change deRhamMap (secRes sU1xTK hle) 3
      (gysinB (K := K) (gysinDataU1xTK.interF (ρ80_20 ∘ α))
        (gysinDataU1xTK.tag ((ρ80_20 ∘ α) 0)) (gysinDataU1xTK.tag ((ρ80_20 ∘ α) 1))) = _
  rw [hmap, htag 0, htag 1]
  have hf_eq : (secRes sU1xTK hle ∘ gysinDataU1xTK.interF (ρ80_20 ∘ α)) =
      (secRes sU1xTK hk0 ∘ fRect k0) := by
    funext i
    have he : e20.symm ((ρ80_20 ∘ α) 0) = ((e80.symm (α 0)).1, k0) := Equiv.symm_apply_apply e20 _
    have haux : ∀ (p : Fin 5 × Fin 4) (hp : p = ((e80.symm (α 0)).1, k0))
        (h1 : opensInter cov20.open_ (ρ80_20 ∘ α) ≤ open20 p),
        secRes sU1xTK hle (secRes sU1xTK h1 (secRes sU1xTK (open20_le_rectOpen p) (fRect p.2 i))) =
          secRes sU1xTK hk0 (fRect k0 i) := by
      intro p hp h1; subst hp
      rw [← AlgHom.comp_apply, secRes_comp, ← AlgHom.comp_apply, secRes_comp]
    exact haux (e20.symm ((ρ80_20 ∘ α) 0)) he (opensInter_le cov20.open_ (ρ80_20 ∘ α) 0)
  rw [hf_eq]

/-- Helper: unit witness for `secRes hk (GRect k (idxI b))` on any `W ≤ rectOpen k ⊓ π₂TH⁻¹(cov16_TK.open_ b)`. -/
lemma isUnit_GRect_on_cov80 {k : Fin 4} {W : U1_x_TK.Opens} (hk : W ≤ rectOpen k)
    {b : Fin 16} (hb : W ≤ π₂TH ⁻¹ᵁ cov16_TK.open_ b) :
    IsUnit (secRes sU1xTK hk (GRect k (idxI b))) := by
  let _ : GradedRing (CyclicGradRing.grade K FptSymbols.genericH) :=
    CyclicGradRing.gradedRing genericH_isHomogeneous
  let U : (THScheme genericH_isHomogeneous).Opens := cov16_TK.open_ b ⊓ tkOpen4 k
  have hU_Z : U ≤ Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
      (Z_hom FptSymbols.genericH k.castSucc) := by
    rw [← tkOpen4_eq_basicOpen_Z k]; exact inf_le_right
  have hU_gk : U ≤ Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
      (G_hom FptSymbols.genericH (idxI b) * Z_hom FptSymbols.genericH k.castSucc) :=
    le_basicOpen_gk_of_le genericH_isHomogeneous (idxI b) k (idxK b) inf_le_left hU_Z
  have hWU : W ≤ π₂TH ⁻¹ᵁ U := by
    change W ≤ π₂TH ⁻¹ᵁ (cov16_TK.open_ b ⊓ tkOpen4 k)
    rw [Scheme.Hom.preimage_inf]
    refine le_inf hb ?_
    change W ≤ π₂TH ⁻¹ᵁ tkOpen4 k
    rw [π₂TH_eq_π₂, ← rectOpen_eq_preimage]; exact hk
  have hmul := secPullback_GInvSec_mul_GRect (idxI b) k hU_gk hWU hk
  exact ⟨⟨_, _, by rw [mul_comm]; exact hmul, hmul⟩, rfl⟩

private lemma cov80_inter_le_preimage_cov16 {q : ℕ} (β : Fin (q + 1) → Fin 80) :
    opensInter cov80.open_ β ≤ π₂TH ⁻¹ᵁ opensInter cov16_TK.open_ (ρ80_16 ∘ β) := by
  intro x hx
  rw [Scheme.Hom.mem_preimage, mem_opensInter]
  rw [mem_opensInter] at hx
  intro m
  exact hρ80_16 (β m) (hx m)

/-- Explicit evaluation of `deRhamSecRes` of `omega80 2 1` in chart `k0`. -/
lemma omega80_21_res_val {W : U1_x_TK.Opens} {k0 : Fin 4} (hk0 : W ≤ rectOpen k0)
    (β : Fin 2 → Fin 80) (hWβ : W ≤ opensInter cov80.open_ β) :
    let a0 := idxI (e80.symm (β 0)).2
    let a1 := idxI (e80.symm (β 1)).2
    let u0 := isUnit_GRect_on_cov80 hk0 (hWβ.trans ((opensInter_le cov80.open_ β 0).trans (open80_le_preimage_cov16 _)))
    let u1 := isUnit_GRect_on_cov80 hk0 (hWβ.trans ((opensInter_le cov80.open_ β 1).trans (open80_le_preimage_cov16 _)))
    (deRhamSecRes sU1xTK hWβ 2 (omega80 2 1 ⟨rfl⟩ β)).1 =
      (-(secRes sU1xTK hk0 (RRect k0) * u0.unit⁻¹.1 * u1.unit⁻¹.1)) •
        thetaFormVal (secRes sU1xTK hk0 ∘ v5Rect k0)
          (fun s => KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk0 (z5Rect k0 s))) a0 a1 := by
  intro a0 a1 u0 u1
  let _ : GradedRing (CyclicGradRing.grade K FptSymbols.genericH) :=
    CyclicGradRing.gradedRing genericH_isHomogeneous
  let U0 : (THScheme genericH_isHomogeneous).Opens := opensInter cov16_TK.open_ (ρ80_16 ∘ β)
  let U : (THScheme genericH_isHomogeneous).Opens := U0 ⊓ tkOpen4 k0
  have hU_le_U0 : U ≤ U0 := inf_le_left
  have hU_k0 : U ≤ Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
      (Z_hom FptSymbols.genericH k0.castSucc) := by
    rw [← tkOpen4_eq_basicOpen_Z k0]; exact inf_le_right
  have hβ_U0 : opensInter cov80.open_ β ≤ π₂TH ⁻¹ᵁ U0 := cov80_inter_le_preimage_cov16 β
  have hW_U : W ≤ π₂TH ⁻¹ᵁ U := by
    change W ≤ π₂TH ⁻¹ᵁ (U0 ⊓ tkOpen4 k0)
    rw [Scheme.Hom.preimage_inf]
    refine le_inf (hWβ.trans hβ_U0) ?_
    change W ≤ π₂TH ⁻¹ᵁ tkOpen4 k0
    rw [π₂TH_eq_π₂, ← rectOpen_eq_preimage]; exact hk0
  have hU_0 : U ≤ Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
      (G_hom FptSymbols.genericH a0 * Z_hom FptSymbols.genericH k0.castSucc) :=
    le_basicOpen_gk_of_le genericH_isHomogeneous a0 k0 (idxK (e80.symm (β 0)).2)
      (hU_le_U0.trans (opensInter_le cov16_TK.open_ (ρ80_16 ∘ β) 0)) hU_k0
  have hU_1 : U ≤ Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
      (G_hom FptSymbols.genericH a1 * Z_hom FptSymbols.genericH k0.castSucc) :=
    le_basicOpen_gk_of_le genericH_isHomogeneous a1 k0 (idxK (e80.symm (β 1)).2)
      (hU_le_U0.trans (opensInter_le cov16_TK.open_ (ρ80_16 ∘ β) 1)) hU_k0
  let om0 : deRhamSec (sTH genericH_isHomogeneous) U0 2 :=
    omegaR_cochain genericH_isHomogeneous P4_test_isHomogeneous isUnit_six_cup genericH_smooth
      2 1 ⟨rfl⟩ (ρ80_16 ∘ β)
  have hpb_orig : omega80 2 1 ⟨rfl⟩ β = deRhamMap (secPullback π₂TH_comp_sTH hβ_U0) 2 om0 := rfl
  rw [hpb_orig]
  have hcomm : (secRes sU1xTK hWβ).comp (secPullback π₂TH_comp_sTH hβ_U0) =
      (secPullback π₂TH_comp_sTH hW_U).comp (secRes (sTH genericH_isHomogeneous) hU_le_U0) := by
    ext x
    exact (secRes_secPullback_cup π₂TH_comp_sTH hβ_U0 hWβ x).trans
      (secPullback_secRes_cup π₂TH_comp_sTH hU_le_U0 hW_U x).symm
  have h1 := LinearMap.congr_fun (deRhamMap_comp (secRes sU1xTK hWβ)
    (secPullback π₂TH_comp_sTH hβ_U0) 2) om0
  have h2 := LinearMap.congr_fun (deRhamMap_comp (secPullback π₂TH_comp_sTH hW_U)
    (secRes (sTH genericH_isHomogeneous) hU_le_U0) 2) om0
  change (((deRhamMap (secRes sU1xTK hWβ) 2).comp (deRhamMap (secPullback π₂TH_comp_sTH hβ_U0) 2)) om0).1 = _
  rw [← h1, hcomm, h2, LinearMap.comp_apply]
  have hres_om : deRhamSecRes (sTH genericH_isHomogeneous) hU_le_U0 2 om0 =
      omegaSec genericH_isHomogeneous P4_test_isHomogeneous a0 a1 k0 hU_0 hU_1 := by
    have h0 : U0 ≤ Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
        (G_hom FptSymbols.genericH a0 * Z_hom FptSymbols.genericH (idxK (e80.symm (β 0)).2).castSucc) :=
      opensInter_le cov16_TK.open_ (ρ80_16 ∘ β) 0
    have h1' : U0 ≤ Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
        (G_hom FptSymbols.genericH a1 * Z_hom FptSymbols.genericH (idxK (e80.symm (β 1)).2).castSucc) :=
      opensInter_le cov16_TK.open_ (ρ80_16 ∘ β) 1
    have h1k := le_basicOpen_gk_of_le genericH_isHomogeneous a1 (idxK (e80.symm (β 0)).2)
      (idxK (e80.symm (β 1)).2) h1' (h0.trans (basicOpen_gk_le_Z genericH_isHomogeneous a0 _))
    change deRhamSecRes (sTH genericH_isHomogeneous) hU_le_U0 2
      (omegaSec genericH_isHomogeneous P4_test_isHomogeneous a0 a1 (idxK (e80.symm (β 0)).2) h0 h1k) = _
    rw [omegaSec_res]
    exact omegaSec_chart_change genericH_isHomogeneous P4_test_isHomogeneous a0 a1
      k0 (idxK (e80.symm (β 0)).2) hU_0 hU_1 (hU_le_U0.trans h0) (hU_le_U0.trans h1k)
  change (deRhamMap (secPullback π₂TH_comp_sTH hW_U) 2
      (deRhamSecRes (sTH genericH_isHomogeneous) hU_le_U0 2 om0)).1 = _
  rw [hres_om, omegaSec_eq_with_hUZ genericH_isHomogeneous P4_test_isHomogeneous a0 a1 k0 hU_0 hU_1 hU_k0,
    deRhamMap_smul, SetLike.val_smul, deRhamMap_secPullback_ThetaForm k0 hU_k0 hW_U hk0 a0 a1]
  congr 1
  rw [map_neg, map_mul, map_mul, secPullback_RSec k0 hU_k0 hW_U hk0]
  have hu0_eq : secPullback π₂TH_comp_sTH hW_U (GInvSec genericH_isHomogeneous a0 k0 hU_0) = u0.unit⁻¹.1 :=
    u0.mul_right_cancel ((secPullback_GInvSec_mul_GRect a0 k0 hU_0 hW_U hk0).trans u0.val_inv_mul.symm)
  have hu1_eq : secPullback π₂TH_comp_sTH hW_U (GInvSec genericH_isHomogeneous a1 k0 hU_1) = u1.unit⁻¹.1 :=
    u1.mul_right_cancel ((secPullback_GInvSec_mul_GRect a1 k0 hU_1 hW_U hk0).trans u1.val_inv_mul.symm)
  rw [hu0_eq, hu1_eq]

/-- Explicit evaluation of `deRhamSecRes` of `omega80 3 0` in chart `k0` (a scalar multiple of `phiFormVal`). -/
lemma omega80_30_res_val {W : U1_x_TK.Opens} {k0 : Fin 4} (hk0 : W ≤ rectOpen k0)
    (β : Fin 1 → Fin 80) (hWβ : W ≤ opensInter cov80.open_ β) :
    ∃ c : Sec sU1xTK W,
      (deRhamSecRes sU1xTK hWβ 3 (omega80 3 0 ⟨rfl⟩ β)).1 =
        c • phiFormVal (secRes sU1xTK hk0 ∘ v5Rect k0)
          (fun s => KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk0 (z5Rect k0 s)))
          (idxI (e80.symm (β 0)).2) := by
  let _ : GradedRing (CyclicGradRing.grade K FptSymbols.genericH) :=
    CyclicGradRing.gradedRing genericH_isHomogeneous
  let a0 := idxI (e80.symm (β 0)).2
  let U0 : (THScheme genericH_isHomogeneous).Opens := opensInter cov16_TK.open_ (ρ80_16 ∘ β)
  let U : (THScheme genericH_isHomogeneous).Opens := U0 ⊓ tkOpen4 k0
  have hU_le_U0 : U ≤ U0 := inf_le_left
  have hU_k0 : U ≤ Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
      (Z_hom FptSymbols.genericH k0.castSucc) := by
    rw [← tkOpen4_eq_basicOpen_Z k0]; exact inf_le_right
  have hβ_U0 : opensInter cov80.open_ β ≤ π₂TH ⁻¹ᵁ U0 := cov80_inter_le_preimage_cov16 β
  have hW_U : W ≤ π₂TH ⁻¹ᵁ U := by
    change W ≤ π₂TH ⁻¹ᵁ (U0 ⊓ tkOpen4 k0)
    rw [Scheme.Hom.preimage_inf]
    refine le_inf (hWβ.trans hβ_U0) ?_
    change W ≤ π₂TH ⁻¹ᵁ tkOpen4 k0
    rw [π₂TH_eq_π₂, ← rectOpen_eq_preimage]; exact hk0
  have hU_0 : U ≤ Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
      (G_hom FptSymbols.genericH a0 * Z_hom FptSymbols.genericH k0.castSucc) :=
    le_basicOpen_gk_of_le genericH_isHomogeneous a0 k0 (idxK (e80.symm (β 0)).2)
      (hU_le_U0.trans (opensInter_le cov16_TK.open_ (ρ80_16 ∘ β) 0)) hU_k0
  let tau0 : deRhamSec (sTH genericH_isHomogeneous) U0 3 :=
    omegaR_cochain genericH_isHomogeneous P4_test_isHomogeneous isUnit_six_cup genericH_smooth
      3 0 ⟨rfl⟩ (ρ80_16 ∘ β)
  have hpb_orig : omega80 3 0 ⟨rfl⟩ β = deRhamMap (secPullback π₂TH_comp_sTH hβ_U0) 3 tau0 := rfl
  have hcomm : (secRes sU1xTK hWβ).comp (secPullback π₂TH_comp_sTH hβ_U0) =
      (secPullback π₂TH_comp_sTH hW_U).comp (secRes (sTH genericH_isHomogeneous) hU_le_U0) := by
    ext x
    exact (secRes_secPullback_cup π₂TH_comp_sTH hβ_U0 hWβ x).trans
      (secPullback_secRes_cup π₂TH_comp_sTH hU_le_U0 hW_U x).symm
  have h1 := LinearMap.congr_fun (deRhamMap_comp (secRes sU1xTK hWβ)
    (secPullback π₂TH_comp_sTH hβ_U0) 3) tau0
  have h2 := LinearMap.congr_fun (deRhamMap_comp (secPullback π₂TH_comp_sTH hW_U)
    (secRes (sTH genericH_isHomogeneous) hU_le_U0) 3) tau0
  have hres_tau : deRhamSecRes (sTH genericH_isHomogeneous) hU_le_U0 3 tau0 =
      tauSec genericH_isHomogeneous P4_test_isHomogeneous a0 k0 hU_0 := by
    have h0 : U0 ≤ Proj.basicOpen (CyclicGradRing.grade K FptSymbols.genericH)
        (G_hom FptSymbols.genericH a0 * Z_hom FptSymbols.genericH (idxK (e80.symm (β 0)).2).castSucc) :=
      opensInter_le cov16_TK.open_ (ρ80_16 ∘ β) 0
    change deRhamSecRes (sTH genericH_isHomogeneous) hU_le_U0 3
      (tauSec genericH_isHomogeneous P4_test_isHomogeneous a0 (idxK (e80.symm (β 0)).2) h0) = _
    rw [tauSec_res]
    exact tauSec_chart_change genericH_isHomogeneous P4_test_isHomogeneous a0
      k0 (idxK (e80.symm (β 0)).2) hU_0 (hU_le_U0.trans h0)
  refine ⟨secPullback π₂TH_comp_sTH hW_U
    (-(dRSec genericH_isHomogeneous P4_test_isHomogeneous k0 (hU_0.trans (basicOpen_gk_le_Z genericH_isHomogeneous a0 k0)) a0 *
        GInvSec genericH_isHomogeneous a0 k0 hU_0 ^ 2 -
      RSec genericH_isHomogeneous P4_test_isHomogeneous k0 (hU_0.trans (basicOpen_gk_le_Z genericH_isHomogeneous a0 k0)) *
        dGSec genericH_isHomogeneous k0 (hU_0.trans (basicOpen_gk_le_Z genericH_isHomogeneous a0 k0)) a0 a0 *
        GInvSec genericH_isHomogeneous a0 k0 hU_0 ^ 3)), ?_⟩
  rw [hpb_orig]
  change (((deRhamMap (secRes sU1xTK hWβ) 3).comp (deRhamMap (secPullback π₂TH_comp_sTH hβ_U0) 3)) tau0).1 = _
  rw [← h1, hcomm, h2, LinearMap.comp_apply]
  change (deRhamMap (secPullback π₂TH_comp_sTH hW_U) 3
      (deRhamSecRes (sTH genericH_isHomogeneous) hU_le_U0 3 tau0)).1 = _
  rw [hres_tau]
  unfold tauSec
  rw [deRhamMap_smul, SetLike.val_smul, deRhamMap_secPullback_PhiForm k0 _ hW_U hk0 a0]

private def castFormCup {L A : Type} [CommRing L] [CommRing A] [Algebra L A] {p₁ p₂ : ℕ} (h : p₁ = p₂) :
    deRhamModule L A p₁ →ₗ[L] deRhamModule L A p₂ :=
  h ▸ LinearMap.id

private lemma castFormCup_coe {L A : Type} [CommRing L] [CommRing A] [Algebra L A] {p₁ p₂ : ℕ} (h : p₁ = p₂)
    (ω : deRhamModule L A p₁) : (castFormCup h ω).1 = ω.1 := by
  subst h; rfl

private lemma opensInter_finCongr_cup {X : Scheme.{0}} {m q₁ q₂ : ℕ} (V : Fin m → X.Opens)
    (α : Fin (q₂ + 1) → Fin m) (h : q₁ + 1 = q₂ + 1) :
    opensInter V α = opensInter V (α ∘ finCongr h) := by
  apply Opens.ext; ext z
  change z ∈ opensInter V α ↔ z ∈ opensInter V (α ∘ finCongr h)
  simp only [mem_opensInter, Function.comp_apply]
  exact ⟨fun hz k => hz _, fun hz k => by
    have := hz ((finCongr h).symm k)
    simpa [Function.comp_apply] using this⟩

/-- Polymorphic cup-piece helper matching `cechCupPiece` definitionally without unfolding `cov80` or `K`. -/
private def cupPieceGen {L : Type} [CommRing L] {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of L)) (U : FinAffineCover X)
    {p₁ q₁ p₂ q₂ p q : ℕ} (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q)
    (x : (cechDeRhamBicomplex sX U).obj p₁ q₁) (y : (cechDeRhamBicomplex sX U).obj p₂ q₂)
    (α : Fin (q + 1) → Fin U.m) : deRhamSec sX (U.inter α) p :=
  let γ : Fin (q₁ + q₂ + 1) → Fin U.m := α ∘ finCongr (by omega)
  (-1 : ℤ) ^ (q₁ * p₂) •
    castFormCup hp
      (deRhamSecRes sX (le_of_eq (opensInter_finCongr_cup U.open_ α (by omega))) (p₁ + p₂)
        (deRhamWedge L (Sec sX (U.inter γ)) p₁ p₂
          (deRhamSecRes sX (opensInter_le_awFront (q₁ := q₁) (q₂ := q₂) U.open_ γ) p₁
            (x (γ ∘ awFront q₁ q₂)))
          (deRhamSecRes sX (opensInter_le_awBack (q₁ := q₁) (q₂ := q₂) U.open_ γ) p₂
            (y (γ ∘ awBack q₁ q₂)))))

private lemma cechCupGen_apply {L : Type} [CommRing L] {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of L)) (U : FinAffineCover X)
    (x : (cechDeRhamBicomplex sX U).totObj 4)
    (y : (cechDeRhamBicomplex sX U).totObj 3)
    (p q : ℕ) (h : PLift (p + q = 4 + 3)) (α : Fin (q + 1) → Fin U.m) :
    cechCup sX U 4 3 x y p q h α =
      ∑ p₁ : Fin (p + 1),
        if hq₁ : p₁.1 ≤ 4 ∧ 4 - p₁.1 ≤ q then
          cupPieceGen sX U (p₁ := p₁.1) (q₁ := 4 - p₁.1) (p₂ := p - p₁.1) (q₂ := q - (4 - p₁.1))
            (by omega) (by omega)
            (x p₁.1 (4 - p₁.1) ⟨by omega⟩)
            (y (p - p₁.1) (q - (4 - p₁.1)) ⟨by have := h.down; omega⟩) α
        else 0 := rfl

private lemma cupPieceGen_zero_left {L : Type} [CommRing L] {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of L)) (U : FinAffineCover X)
    {p₁ q₁ p₂ q₂ p q : ℕ} (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q)
    (x : (cechDeRhamBicomplex sX U).obj p₁ q₁) (y : (cechDeRhamBicomplex sX U).obj p₂ q₂)
    (α : Fin (q + 1) → Fin U.m) (hx : ∀ β, x β = 0) :
    cupPieceGen sX U hp hq x y α = 0 := by
  let γ : Fin (q₁ + q₂ + 1) → Fin U.m := α ∘ finCongr (by omega)
  change (-1 : ℤ) ^ (q₁ * p₂) •
    castFormCup hp
      (deRhamSecRes sX (le_of_eq (opensInter_finCongr_cup U.open_ α (by omega))) (p₁ + p₂)
        (deRhamWedge L (Sec sX (U.inter γ)) p₁ p₂
          (deRhamSecRes sX (opensInter_le_awFront (q₁ := q₁) (q₂ := q₂) U.open_ γ) p₁
            (x (γ ∘ awFront q₁ q₂)))
          (deRhamSecRes sX (opensInter_le_awBack (q₁ := q₁) (q₂ := q₂) U.open_ γ) p₂
            (y (γ ∘ awBack q₁ q₂))))) = 0
  rw [hx (γ ∘ awFront q₁ q₂), map_zero, map_zero, LinearMap.zero_apply, map_zero, map_zero, zsmul_zero]

private lemma cupPieceGen_zero_right {L : Type} [CommRing L] {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of L)) (U : FinAffineCover X)
    {p₁ q₁ p₂ q₂ p q : ℕ} (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q)
    (x : (cechDeRhamBicomplex sX U).obj p₁ q₁) (y : (cechDeRhamBicomplex sX U).obj p₂ q₂)
    (α : Fin (q + 1) → Fin U.m) (hy : ∀ β, y β = 0) :
    cupPieceGen sX U hp hq x y α = 0 := by
  let γ : Fin (q₁ + q₂ + 1) → Fin U.m := α ∘ finCongr (by omega)
  change (-1 : ℤ) ^ (q₁ * p₂) •
    castFormCup hp
      (deRhamSecRes sX (le_of_eq (opensInter_finCongr_cup U.open_ α (by omega))) (p₁ + p₂)
        (deRhamWedge L (Sec sX (U.inter γ)) p₁ p₂
          (deRhamSecRes sX (opensInter_le_awFront (q₁ := q₁) (q₂ := q₂) U.open_ γ) p₁
            (x (γ ∘ awFront q₁ q₂)))
          (deRhamSecRes sX (opensInter_le_awBack (q₁ := q₁) (q₂ := q₂) U.open_ γ) p₂
            (y (γ ∘ awBack q₁ q₂))))) = 0
  rw [hy (γ ∘ awBack q₁ q₂), map_zero, map_zero, map_zero, map_zero, zsmul_zero]

private lemma cupPieceGen_coe_refl {L : Type} [CommRing L] {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of L)) (U : FinAffineCover X)
    {p₁ q₁ p₂ q₂ : ℕ}
    (x : (cechDeRhamBicomplex sX U).obj p₁ q₁) (y : (cechDeRhamBicomplex sX U).obj p₂ q₂)
    (α : Fin (q₁ + q₂ + 1) → Fin U.m) :
    (cupPieceGen sX U (p := p₁ + p₂) (q := q₁ + q₂) rfl rfl x y α).1 =
      (-1 : ℤ) ^ (q₁ * p₂) •
        ((deRhamSecRes sX (opensInter_le_awFront (q₁ := q₁) (q₂ := q₂) U.open_ α) p₁
            (x (α ∘ awFront q₁ q₂))).1 *
         (deRhamSecRes sX (opensInter_le_awBack (q₁ := q₁) (q₂ := q₂) U.open_ α) p₂
            (y (α ∘ awBack q₁ q₂))).1) := by
  unfold cupPieceGen
  rw [AddSubgroupClass.coe_zsmul, castFormCup_coe]
  change (-1 : ℤ) ^ (q₁ * p₂) •
    deRhamAlgMap (secRes sX (le_refl _))
      ((deRhamSecRes sX (opensInter_le_awFront (q₁ := q₁) (q₂ := q₂) U.open_ α) p₁
          (x (α ∘ awFront q₁ q₂))).1 *
       (deRhamSecRes sX (opensInter_le_awBack (q₁ := q₁) (q₂ := q₂) U.open_ α) p₂
          (y (α ∘ awBack q₁ q₂))).1) = _
  rw [secRes_id, deRhamAlgMap_id, AlgHom.id_apply]

private lemma cechCupGen_43_eq {L : Type} [CommRing L] {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of L)) (U : FinAffineCover X)
    (x : (cechDeRhamBicomplex sX U).totObj 4)
    (y : (cechDeRhamBicomplex sX U).totObj 3) (α : Fin 4 → Fin U.m)
    (hx1 : ∀ β, x 1 3 ⟨rfl⟩ β = 0) (hy1 : ∀ β, y 1 2 ⟨rfl⟩ β = 0) (hx4 : ∀ β, x 4 0 ⟨rfl⟩ β = 0) :
    cechCup sX U 4 3 x y 4 3 ⟨rfl⟩ α =
      cupPieceGen sX U (p₁ := 2) (q₁ := 2) (p₂ := 2) (q₂ := 1) rfl rfl (x 2 2 ⟨rfl⟩) (y 2 1 ⟨rfl⟩) α := by
  rw [cechCupGen_apply, Fin.sum_univ_five]
  have h1 : cupPieceGen sX U (p₁ := 1) (q₁ := 3) (p₂ := 3) (q₂ := 0) (p := 4) (q := 3) rfl rfl
      (x 1 3 ⟨rfl⟩) (y 3 0 ⟨rfl⟩) α = 0 :=
    cupPieceGen_zero_left sX U (p₁ := 1) (q₁ := 3) (p₂ := 3) (q₂ := 0) (p := 4) (q := 3) rfl rfl
      (x 1 3 ⟨rfl⟩) (y 3 0 ⟨rfl⟩) α hx1
  have h3 : cupPieceGen sX U (p₁ := 3) (q₁ := 1) (p₂ := 1) (q₂ := 2) (p := 4) (q := 3) rfl rfl
      (x 3 1 ⟨rfl⟩) (y 1 2 ⟨rfl⟩) α = 0 :=
    cupPieceGen_zero_right sX U (p₁ := 3) (q₁ := 1) (p₂ := 1) (q₂ := 2) (p := 4) (q := 3) rfl rfl
      (x 3 1 ⟨rfl⟩) (y 1 2 ⟨rfl⟩) α hy1
  have h4 : cupPieceGen sX U (p₁ := 4) (q₁ := 0) (p₂ := 0) (q₂ := 3) (p := 4) (q := 3) rfl rfl
      (x 4 0 ⟨rfl⟩) (y 0 3 ⟨rfl⟩) α = 0 :=
    cupPieceGen_zero_left sX U (p₁ := 4) (q₁ := 0) (p₂ := 0) (q₂ := 3) (p := 4) (q := 3) rfl rfl
      (x 4 0 ⟨rfl⟩) (y 0 3 ⟨rfl⟩) α hx4
  have h0 : ¬ ((0 : Fin 5).1 ≤ 4 ∧ 4 - (0 : Fin 5).1 ≤ 3) := by decide
  rw [dite_eq_right h0, dite_eq_left (by decide), dite_eq_left (by decide),
    dite_eq_left (by decide), dite_eq_left (by decide)]
  change 0 + cupPieceGen sX U (p₁ := 1) (q₁ := 3) (p₂ := 3) (q₂ := 0) rfl rfl (x 1 3 ⟨rfl⟩) (y 3 0 ⟨rfl⟩) α +
      cupPieceGen sX U (p₁ := 2) (q₁ := 2) (p₂ := 2) (q₂ := 1) rfl rfl (x 2 2 ⟨rfl⟩) (y 2 1 ⟨rfl⟩) α +
      cupPieceGen sX U (p₁ := 3) (q₁ := 1) (p₂ := 1) (q₂ := 2) rfl rfl (x 3 1 ⟨rfl⟩) (y 1 2 ⟨rfl⟩) α +
      cupPieceGen sX U (p₁ := 4) (q₁ := 0) (p₂ := 0) (q₂ := 3) rfl rfl (x 4 0 ⟨rfl⟩) (y 0 3 ⟨rfl⟩) α = _
  rw [h1, h3, h4]
  abel

private lemma cechCupGen_52_eq {L : Type} [CommRing L] {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of L)) (U : FinAffineCover X)
    (x : (cechDeRhamBicomplex sX U).totObj 4)
    (y : (cechDeRhamBicomplex sX U).totObj 3) (α : Fin 3 → Fin U.m)
    (hx4 : ∀ β, x 4 0 ⟨rfl⟩ β = 0) :
    cechCup sX U 4 3 x y 5 2 ⟨rfl⟩ α =
      cupPieceGen sX U (p₁ := 2) (q₁ := 2) (p₂ := 3) (q₂ := 0) rfl rfl (x 2 2 ⟨rfl⟩) (y 3 0 ⟨rfl⟩) α +
      cupPieceGen sX U (p₁ := 3) (q₁ := 1) (p₂ := 2) (q₂ := 1) rfl rfl (x 3 1 ⟨rfl⟩) (y 2 1 ⟨rfl⟩) α := by
  rw [cechCupGen_apply, Fin.sum_univ_six]
  have h4 : cupPieceGen sX U (p₁ := 4) (q₁ := 0) (p₂ := 1) (q₂ := 2) (p := 5) (q := 2) rfl rfl
      (x 4 0 ⟨rfl⟩) (y 1 2 ⟨rfl⟩) α = 0 :=
    cupPieceGen_zero_left sX U (p₁ := 4) (q₁ := 0) (p₂ := 1) (q₂ := 2) (p := 5) (q := 2) rfl rfl
      (x 4 0 ⟨rfl⟩) (y 1 2 ⟨rfl⟩) α hx4
  rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_left (by decide),
    dite_eq_left (by decide), dite_eq_left (by decide), dite_eq_right (by decide)]
  change 0 + 0 + cupPieceGen sX U (p₁ := 2) (q₁ := 2) (p₂ := 3) (q₂ := 0) rfl rfl (x 2 2 ⟨rfl⟩) (y 3 0 ⟨rfl⟩) α +
      cupPieceGen sX U (p₁ := 3) (q₁ := 1) (p₂ := 2) (q₂ := 1) rfl rfl (x 3 1 ⟨rfl⟩) (y 2 1 ⟨rfl⟩) α +
      cupPieceGen sX U (p₁ := 4) (q₁ := 0) (p₂ := 1) (q₂ := 2) rfl rfl (x 4 0 ⟨rfl⟩) (y 1 2 ⟨rfl⟩) α + 0 = _
  rw [h4]
  abel

private lemma cechCupGen_61_eq {L : Type} [CommRing L] {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of L)) (U : FinAffineCover X)
    (x : (cechDeRhamBicomplex sX U).totObj 4)
    (y : (cechDeRhamBicomplex sX U).totObj 3) (α : Fin 2 → Fin U.m)
    (hx4 : ∀ β, x 4 0 ⟨rfl⟩ β = 0) :
    cechCup sX U 4 3 x y 6 1 ⟨rfl⟩ α =
      cupPieceGen sX U (p₁ := 3) (q₁ := 1) (p₂ := 3) (q₂ := 0) rfl rfl (x 3 1 ⟨rfl⟩) (y 3 0 ⟨rfl⟩) α := by
  rw [cechCupGen_apply, Fin.sum_univ_seven]
  have h4 : cupPieceGen sX U (p₁ := 4) (q₁ := 0) (p₂ := 2) (q₂ := 1) (p := 6) (q := 1) rfl rfl
      (x 4 0 ⟨rfl⟩) (y 2 1 ⟨rfl⟩) α = 0 :=
    cupPieceGen_zero_left sX U (p₁ := 4) (q₁ := 0) (p₂ := 2) (q₂ := 1) (p := 6) (q := 1) rfl rfl
      (x 4 0 ⟨rfl⟩) (y 2 1 ⟨rfl⟩) α hx4
  rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
    dite_eq_left (by decide), dite_eq_left (by decide), dite_eq_right (by decide),
    dite_eq_right (by decide)]
  change 0 + 0 + 0 + cupPieceGen sX U (p₁ := 3) (q₁ := 1) (p₂ := 3) (q₂ := 0) rfl rfl (x 3 1 ⟨rfl⟩) (y 3 0 ⟨rfl⟩) α +
      cupPieceGen sX U (p₁ := 4) (q₁ := 0) (p₂ := 2) (q₂ := 1) rfl rfl (x 4 0 ⟨rfl⟩) (y 2 1 ⟨rfl⟩) α + 0 + 0 = _
  rw [h4]
  abel

/-- Chart-independent scalar `R * cGysinA(r0, r1, r2, a) * G_a⁻¹` (weight `6 - wt5 a - (6 - wt5 a) = 0`)
for the `(4, 2)` coboundary primitive `beta80`. -/
def beta80Scalar (k : Fin 4) {W : U1_x_TK.Opens} (hk : W ≤ rectOpen k)
    (r0 r1 r2 : Fin 5) (a : Fin 5) (ua : IsUnit (secRes sU1xTK hk (GRect k a))) : Sec sU1xTK W :=
  let res := secRes sU1xTK hk
  res (RRect k) *
    cGysinA (K := K) (res ∘ fRect k) (res ∘ ftRect k) (fun m s => res (fzRect k m s)) r0 r1 r2 a *
    ua.unit⁻¹.1

lemma beta80Scalar_res (k : Fin 4) {W V : U1_x_TK.Opens} (hVW : V ≤ W) (hk : W ≤ rectOpen k)
    (r0 r1 r2 a : Fin 5)
    (h0 : IsUnit ((secRes sU1xTK hk ∘ fRect k) r0.castSucc))
    (h1 : IsUnit ((secRes sU1xTK hk ∘ fRect k) r1.castSucc))
    (h2 : IsUnit ((secRes sU1xTK hk ∘ fRect k) r2.castSucc))
    (uW : IsUnit (secRes sU1xTK hk (GRect k a)))
    (uV : IsUnit (secRes sU1xTK (hVW.trans hk) (GRect k a))) :
    secRes sU1xTK hVW (beta80Scalar k hk r0 r1 r2 a uW) =
      beta80Scalar k (hVW.trans hk) r0 r1 r2 a uV := by
  dsimp only [beta80Scalar]
  rw [map_mul, map_mul]
  have hcomp : ∀ x : Sec sU1xTK (rectOpen k),
      secRes sU1xTK hVW (secRes sU1xTK hk x) = secRes sU1xTK (hVW.trans hk) x := fun x =>
    AlgHom.congr_fun (secRes_comp sU1xTK hVW hk) x
  have hu : secRes sU1xTK hVW uW.unit⁻¹.1 = uV.unit⁻¹.1 := by
    have h := congrArg (secRes sU1xTK hVW) uW.val_inv_mul
    rw [map_mul, hcomp, map_one] at h
    exact uV.mul_right_cancel (h.trans uV.val_inv_mul.symm)
  rw [hcomp, hu]
  congr 1; congr 1
  rw [cGysinA_map (secRes sU1xTK hVW) _ _ _ r0 r1 r2 h0 h1 h2]
  congr 1
  · funext m; exact hcomp (fRect k m)
  · funext m; exact hcomp (ftRect k m)
  · funext m s; exact hcomp (fzRect k m s)

lemma beta80Scalar_chart_change (k ℓ : Fin 4) {W : U1_x_TK.Opens}
    (hk : W ≤ rectOpen k) (hℓ : W ≤ rectOpen ℓ) (r0 r1 r2 a : Fin 5)
    (uk : IsUnit (secRes sU1xTK hk (GRect k a)))
    (uℓ : IsUnit (secRes sU1xTK hℓ (GRect ℓ a))) :
    beta80Scalar ℓ hℓ r0 r1 r2 a uℓ = beta80Scalar k hk r0 r1 r2 a uk := by
  let T := mkRectTransData k ℓ hk hℓ
  dsimp only [beta80Scalar]
  have hf : (secRes sU1xTK hℓ ∘ fRect ℓ) = fun m => T.L.1 ^ gysinWt m * (secRes sU1xTK hk ∘ fRect k) m :=
    funext T.f_eq
  have hft : (secRes sU1xTK hℓ ∘ ftRect ℓ) = fun m => T.L.1 ^ gysinWt m * (secRes sU1xTK hk ∘ ftRect k) m :=
    funext T.ft_eq
  have hfz : (fun m s => secRes sU1xTK hℓ (fzRect ℓ m s)) =
      fun m s => T.L.1 ^ (gysinWt m - wt5 s) * secRes sU1xTK hk (fzRect k m s) :=
    funext fun m => funext fun s => fzRect_trans T m s
  have huℓ_eq : uℓ.unit⁻¹.1 = (T.L⁻¹.1) ^ (6 - wt5 a) * uk.unit⁻¹.1 := by
    have hG := T.G_eq a
    have u' : IsUnit (T.L.1 ^ (6 - wt5 a) * secRes sU1xTK hk (GRect k a)) := hG ▸ uℓ
    have hinv := isUnit_scale_inv_cup uk T.L (6 - wt5 a) u'
    have hmul : uℓ.unit⁻¹.1 * (T.L.1 ^ (6 - wt5 a) * secRes sU1xTK hk (GRect k a)) = 1 := by
      rw [← hG]; exact uℓ.val_inv_mul
    exact (u'.mul_right_cancel (hmul.trans u'.val_inv_mul.symm)).trans hinv
  rw [hf, hft, hfz, RRect_trans T, cGysinA_scale T.L, huℓ_eq]
  have hwa : wt5 a ≤ 6 := le_trans (wt5_le_two a) (by decide)
  have h6 : T.L.1 ^ 6 * (T.L⁻¹.1) ^ wt5 a * (T.L⁻¹.1) ^ (6 - wt5 a) = 1 := by
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hwa, ← mul_pow, T.L.mul_inv, one_pow]
  linear_combination (secRes sU1xTK hk (RRect k) *
    cGysinA (K := K) (secRes sU1xTK hk ∘ fRect k) (secRes sU1xTK hk ∘ ftRect k)
      (fun m s => secRes sU1xTK hk (fzRect k m s)) r0 r1 r2 a * uk.unit⁻¹.1) * h6

/-- The explicit `(4, 2)` coboundary primitive `dt ∧ (R * cGysinA(r₀,r₁,r₂, a₂) * g_{a₂}) • Ω_{T_K}` on `cov80`. -/
def beta80 : (cechDeRhamBicomplex sU1xTK cov80).totObj 6 :=
  fun p q _ =>
    if h : p = 4 ∧ q = 2 then by
      rcases h with ⟨rfl, rfl⟩
      intro α
      let k0 := idxK (e80.symm (α 0)).2
      have hk0 : opensInter cov80.open_ α ≤ rectOpen k0 :=
        (opensInter_le cov80.open_ α 0).trans (open80_le_rectOpen _)
      let ua2 := isUnit_GRect_on_cov80 hk0
        ((opensInter_le cov80.open_ α 2).trans (open80_le_preimage_cov16 _))
      exact dtMulOmegaTK4 k0 hk0
        (beta80Scalar k0 hk0 (e80.symm (α 0)).1 (e80.symm (α 1)).1 (e80.symm (α 2)).1
          (idxI (e80.symm (α 2)).2) ua2)
    else 0

lemma beta80_eq_zero_of_ne {p q : ℕ} (hpq : PLift (p + q = 6)) (hne : ¬ (p = 4 ∧ q = 2)) :
    (beta80 p q hpq : cechObj sU1xTK cov80.open_ p q) = 0 := by
  unfold beta80
  exact dite_eq_right_iff.mpr fun h => (hne h).elim

lemma beta80_apply_eq_zero_of_ne {p q : ℕ} (hpq : PLift (p + q = 6))
    (hne : ¬ (p = 4 ∧ q = 2)) (α : Fin (q + 1) → Fin 80) :
    beta80 p q hpq α = 0 :=
  congrFun (beta80_eq_zero_of_ne hpq hne) α

/-- Helper: `omegaTK3Rect` restricted to `W` satisfies `u⁻¹ • phiFormVal = (deRhamSecRes hk 3 (omegaTK3Rect k)).1`. -/
lemma u_inv_smul_phiFormVal_eq_omegaTK3 (k : Fin 4) {W : U1_x_TK.Opens} (hk : W ≤ rectOpen k)
    (r : Fin 5) (u : IsUnit (secRes sU1xTK hk (GRect k r))) :
    u.unit⁻¹.1 • phiFormVal (secRes sU1xTK hk ∘ v5Rect k)
        (fun s => KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk (z5Rect k s))) r =
      (deRhamSecRes sU1xTK hk 3 (omegaTK3Rect k)).1 := by
  have hG := GRect_smul_omegaTK3Rect k r
  have hmap := congrArg (deRhamAlgMap (secRes sU1xTK hk)) hG
  rw [deRhamAlgMap_smul, deRhamAlgMap_phiFormVal] at hmap
  have hDz : (fun s => kaehlerMap (secRes sU1xTK hk) (KaehlerDifferential.D K _ (z5Rect k s))) =
      fun s => KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk (z5Rect k s)) :=
    funext fun s => kaehlerMap_D (secRes sU1xTK hk) (z5Rect k s)
  rw [hDz] at hmap
  have h1 := congrArg (u.unit⁻¹.1 • ·) hmap.symm
  rw [smul_smul, u.val_inv_mul, one_smul] at h1
  exact h1

/-- Helper: cup product `(2, 2) + (2, 1)` on `cov80` equals `dt ∧ R (c_{a₂} g_{a₂} - c_{a₃} g_{a₃}) • Ω_{T_K}`. -/
private lemma cechCup80_gysin_omega_43 (α : Fin 4 → Fin 80) :
    let k0 := idxK (e80.symm (α 0)).2
    let hk0 : opensInter cov80.open_ α ≤ rectOpen k0 :=
      (opensInter_le cov80.open_ α 0).trans (open80_le_rectOpen _)
    let ua2 := isUnit_GRect_on_cov80 hk0 ((opensInter_le cov80.open_ α 2).trans (open80_le_preimage_cov16 _))
    let ua3 := isUnit_GRect_on_cov80 hk0 ((opensInter_le cov80.open_ α 3).trans (open80_le_preimage_cov16 _))
    cechCup sU1xTK cov80 4 3 gysin80 omega80 4 3 ⟨rfl⟩ α =
      dtMulOmegaTK4 k0 hk0
        (beta80Scalar k0 hk0 (e80.symm (α 0)).1 (e80.symm (α 1)).1 (e80.symm (α 2)).1
            (idxI (e80.symm (α 2)).2) ua2 -
         beta80Scalar k0 hk0 (e80.symm (α 0)).1 (e80.symm (α 1)).1 (e80.symm (α 2)).1
            (idxI (e80.symm (α 3)).2) ua3) := by
  intro k0 hk0 ua2 ua3
  rw [cechCupGen_43_eq sU1xTK cov80 gysin80 omega80 α
    (gysin80_eq_zero_of_ne ⟨rfl⟩ (by decide) (by decide))
    (omega80_eq_zero_of_ne ⟨rfl⟩ (by decide) (by decide))
    (gysin80_eq_zero_of_ne ⟨rfl⟩ (by decide) (by decide))]
  apply Subtype.ext
  rw [cupPieceGen_coe_refl sU1xTK cov80, show (-1 : ℤ) ^ (2 * 2) = 1 by decide, one_zsmul]
  let W := opensInter cov80.open_ α
  have hL : deRhamSecRes sU1xTK (opensInter_le_awFront (q₁ := 2) (q₂ := 1) cov80.open_ α) 2
      (gysin80 2 2 ⟨rfl⟩ (α ∘ awFront 2 1)) =
      gysinA (K := K) (secRes sU1xTK hk0 ∘ fRect k0)
        (e80.symm (α 0)).1 (e80.symm (α 1)).1 (e80.symm (α 2)).1 := by
    rw [gysin80_22_eq (α ∘ awFront 2 1)]
    dsimp only [Function.comp_apply, awFront, Fin.castLE_mk]
    have hu : ∀ m : Fin 3, IsUnit ((secRes sU1xTK
        ((opensInter_le cov80.open_ (α ∘ awFront 2 1) 0).trans (open80_le_rectOpen _)) ∘ fRect k0)
        (e80.symm (α (awFront 2 1 m))).1.castSucc) := fun m => by
      have hle := (opensInter_le cov80.open_ (α ∘ awFront 2 1) m).trans (open80_le_open20 _)
      have h1 := isUnit_cov6Gen_on_inter ((opensInter_le cov80.open_ (α ∘ awFront 2 1) 0).trans (open80_le_rectOpen _))
        (by rw [open24_castSucc_eq_open20]; exact hle)
      have hg : cov6Gen (fRect k0) (q5Rect k0) (e80.symm (α (awFront 2 1 m))).1.castSucc =
          fRect k0 (e80.symm (α (awFront 2 1 m))).1.castSucc := by
        generalize (e80.symm (α (awFront 2 1 m))).1 = r; fin_cases r <;> rfl
      change IsUnit (secRes sU1xTK _ (fRect k0 (e80.symm (α (awFront 2 1 m))).1.castSucc))
      rw [← hg]; exact h1
    change deRhamMap (secRes sU1xTK _) 2
        (gysinA (K := K) (secRes sU1xTK ((opensInter_le cov80.open_ (α ∘ awFront 2 1) 0).trans (open80_le_rectOpen _)) ∘ fRect k0)
          (e80.symm (α (awFront 2 1 0))).1 (e80.symm (α (awFront 2 1 1))).1 (e80.symm (α (awFront 2 1 2))).1) = _
    rw [gysinA_map (secRes sU1xTK _) _ (hu 0) (hu 1) (hu 2)]
    have hcf : (secRes sU1xTK (opensInter_le_awFront (q₁ := 2) (q₂ := 1) cov80.open_ α) ∘
        (secRes sU1xTK ((opensInter_le cov80.open_ (α ∘ awFront 2 1) 0).trans (open80_le_rectOpen _)) ∘ fRect k0)) =
        (secRes sU1xTK hk0 ∘ fRect k0) :=
      funext fun m => AlgHom.congr_fun (secRes_comp sU1xTK _ _) (fRect k0 m)
    rw [hcf]; rfl
  have hR := omega80_21_res_val hk0 (α ∘ awBack 2 1)
    (opensInter_le_awBack (q₁ := 2) (q₂ := 1) cov80.open_ α)
  have hvG : ∑ m : Fin 5, (secRes sU1xTK hk0 ∘ v5Rect k0) m * (secRes sU1xTK hk0 ∘ GRect k0) m = 0 := by
    simp only [Function.comp_apply, ← map_mul, ← map_sum, euler_GRect, map_zero]
  have hGdz : ∑ s : Fin 5, (secRes sU1xTK hk0 ∘ GRect k0) s •
      KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk0 (z5Rect k0 s)) = 0 := by
    have h := congrArg (kaehlerMap (secRes sU1xTK hk0)) (sum_GRect_D_z5Rect k0)
    rw [map_sum, map_zero] at h
    simpa only [Function.comp_apply, kaehlerMap_smul, kaehlerMap_D] using h
  have hDf : ∀ m : Fin 6, KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk0 (fRect k0 m)) =
      secRes sU1xTK hk0 (ftRect k0 m) • KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk0 (tRect k0)) +
      ∑ s : Fin 5, secRes sU1xTK hk0 (fzRect k0 m s) •
        KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk0 (z5Rect k0 s)) := fun m => by
    have h := congrArg (kaehlerMap (secRes sU1xTK hk0)) (D_fRect k0 m)
    rw [kaehlerMap_D, map_add, kaehlerMap_smul, kaehlerMap_D, map_sum] at h
    simpa only [kaehlerMap_smul, kaehlerMap_D] using h
  have heul : ∀ m : Fin 6, ∑ s : Fin 5, (secRes sU1xTK hk0 ∘ v5Rect k0) s *
      secRes sU1xTK hk0 (fzRect k0 m s) = (gysinWt m : Sec sU1xTK W) * secRes sU1xTK hk0 (fRect k0 m) := fun m => by
    have h := congrArg (secRes sU1xTK hk0) (euler_fzRect k0 m)
    rw [map_sum, map_mul, map_natCast] at h
    simpa only [Function.comp_apply, map_mul] using h
  have hwedge := gysinA_mul_omegaFormVal (K := K) hvG hGdz
    (secRes sU1xTK hk0 ∘ fRect k0) (secRes sU1xTK hk0 ∘ ftRect k0) (fun m s => secRes sU1xTK hk0 (fzRect k0 m s))
    hDf heul (e80.symm (α 0)).1 (e80.symm (α 1)).1 (e80.symm (α 2)).1
    (idxI (e80.symm (α 2)).2) (idxI (e80.symm (α 3)).2) (idxI (e80.symm (α 2)).2)
    (secRes sU1xTK hk0 (RRect k0)) ua2.unit⁻¹.1 ua3.unit⁻¹.1 ua2.unit⁻¹.1
    ua2.val_inv_mul ua3.val_inv_mul ua2.val_inv_mul
  rw [hL, hR]
  have hphi_om := u_inv_smul_phiFormVal_eq_omegaTK3 k0 hk0 (idxI (e80.symm (α 2)).2) ua2
  refine hwedge.trans ?_
  rw [hphi_om]
  rfl

/-- Helper: `(5, 2)` cup product on `cov80` vanishes (`gysinA ∧ τ = 0` and `gysinB ∧ ω = 0`). -/
private lemma cechCup80_gysin_omega_52 (α : Fin 3 → Fin 80) :
    cechCup sU1xTK cov80 4 3 gysin80 omega80 5 2 ⟨rfl⟩ α = 0 := by
  rw [cechCupGen_52_eq sU1xTK cov80 gysin80 omega80 α (gysin80_eq_zero_of_ne ⟨rfl⟩ (by decide) (by decide))]
  let k0 := idxK (e80.symm (α 0)).2
  let W := opensInter cov80.open_ α
  have hk0 : W ≤ rectOpen k0 := (opensInter_le cov80.open_ α 0).trans (open80_le_rectOpen _)
  have ua0 := isUnit_GRect_on_cov80 hk0 ((opensInter_le cov80.open_ α 0).trans (open80_le_preimage_cov16 _))
  have hvG : ∑ m : Fin 5, (secRes sU1xTK hk0 ∘ v5Rect k0) m * (secRes sU1xTK hk0 ∘ GRect k0) m = 0 := by
    simp only [Function.comp_apply, ← map_mul, ← map_sum, euler_GRect, map_zero]
  have hGdz : ∑ s : Fin 5, (secRes sU1xTK hk0 ∘ GRect k0) s •
      KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk0 (z5Rect k0 s)) = 0 := by
    have h := congrArg (kaehlerMap (secRes sU1xTK hk0)) (sum_GRect_D_z5Rect k0)
    rw [map_sum, map_zero] at h
    simpa only [Function.comp_apply, kaehlerMap_smul, kaehlerMap_D] using h
  have hDf : ∀ m : Fin 6, KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk0 (fRect k0 m)) =
      secRes sU1xTK hk0 (ftRect k0 m) • KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk0 (tRect k0)) +
      ∑ s : Fin 5, secRes sU1xTK hk0 (fzRect k0 m s) •
        KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk0 (z5Rect k0 s)) := fun m => by
    have h := congrArg (kaehlerMap (secRes sU1xTK hk0)) (D_fRect k0 m)
    rw [kaehlerMap_D, map_add, kaehlerMap_smul, kaehlerMap_D, map_sum] at h
    simpa only [kaehlerMap_smul, kaehlerMap_D] using h
  have heul : ∀ m : Fin 6, ∑ s : Fin 5, (secRes sU1xTK hk0 ∘ v5Rect k0) s *
      secRes sU1xTK hk0 (fzRect k0 m s) = (gysinWt m : Sec sU1xTK W) * secRes sU1xTK hk0 (fRect k0 m) := fun m => by
    have h := congrArg (secRes sU1xTK hk0) (euler_fzRect k0 m)
    rw [map_sum, map_mul, map_natCast] at h
    simpa only [Function.comp_apply, map_mul] using h
  have h2 : cupPieceGen sU1xTK cov80 (p₁ := 2) (q₁ := 2) (p₂ := 3) (q₂ := 0) (p := 5) (q := 2) rfl rfl
      (gysin80 2 2 ⟨rfl⟩) (omega80 3 0 ⟨rfl⟩) α = 0 := by
    apply Subtype.ext
    rw [cupPieceGen_coe_refl sU1xTK cov80]
    have hL : deRhamSecRes sU1xTK (opensInter_le_awFront (q₁ := 2) (q₂ := 0) cov80.open_ α) 2
        (gysin80 2 2 ⟨rfl⟩ (α ∘ awFront 2 0)) =
        gysinA (K := K) (secRes sU1xTK hk0 ∘ fRect k0)
          (e80.symm (α 0)).1 (e80.symm (α 1)).1 (e80.symm (α 2)).1 := by
      rw [gysin80_22_eq (α ∘ awFront 2 0)]
      dsimp only [Function.comp_apply]
      have hu : ∀ m : Fin 3, IsUnit ((secRes sU1xTK
          ((opensInter_le cov80.open_ (α ∘ awFront 2 0) 0).trans (open80_le_rectOpen _)) ∘ fRect k0)
          (e80.symm (α (awFront 2 0 m))).1.castSucc) := fun m => by
        have hle := (opensInter_le cov80.open_ (α ∘ awFront 2 0) m).trans (open80_le_open20 _)
        have h1 := isUnit_cov6Gen_on_inter ((opensInter_le cov80.open_ (α ∘ awFront 2 0) 0).trans (open80_le_rectOpen _))
          (by rw [open24_castSucc_eq_open20]; exact hle)
        have hg : cov6Gen (fRect k0) (q5Rect k0) (e80.symm (α (awFront 2 0 m))).1.castSucc =
            fRect k0 (e80.symm (α (awFront 2 0 m))).1.castSucc := by
          generalize (e80.symm (α (awFront 2 0 m))).1 = r; fin_cases r <;> rfl
        change IsUnit (secRes sU1xTK _ (fRect k0 (e80.symm (α (awFront 2 0 m))).1.castSucc))
        rw [← hg]; exact h1
      change deRhamMap (secRes sU1xTK _) 2
          (gysinA (K := K) (secRes sU1xTK ((opensInter_le cov80.open_ (α ∘ awFront 2 0) 0).trans (open80_le_rectOpen _)) ∘ fRect k0)
            (e80.symm (α (awFront 2 0 0))).1 (e80.symm (α (awFront 2 0 1))).1 (e80.symm (α (awFront 2 0 2))).1) = _
      rw [gysinA_map (secRes sU1xTK _) _ (hu 0) (hu 1) (hu 2)]
      have hcf : (secRes sU1xTK (opensInter_le_awFront (q₁ := 2) (q₂ := 0) cov80.open_ α) ∘
          (secRes sU1xTK ((opensInter_le cov80.open_ (α ∘ awFront 2 0) 0).trans (open80_le_rectOpen _)) ∘ fRect k0)) =
          (secRes sU1xTK hk0 ∘ fRect k0) :=
        funext fun m => AlgHom.congr_fun (secRes_comp sU1xTK _ _) (fRect k0 m)
      rw [hcf]; rfl
    obtain ⟨c, hc⟩ := omega80_30_res_val hk0 (α ∘ awBack 2 0)
      (opensInter_le_awBack (q₁ := 2) (q₂ := 0) cov80.open_ α)
    rw [hL, hc, Algebra.mul_smul_comm,
      gysinA_mul_phiFormVal_eq_zero hvG hGdz (idxI (e80.symm (α 0)).2) ua0.unit⁻¹.1 ua0.val_inv_mul
        (secRes sU1xTK hk0 ∘ fRect k0) (secRes sU1xTK hk0 ∘ ftRect k0)
        (fun m s => secRes sU1xTK hk0 (fzRect k0 m s)) hDf heul
        (e80.symm (α 0)).1 (e80.symm (α 1)).1 (e80.symm (α 2)).1 _,
      smul_zero, zsmul_zero]; rfl
  have h3 : cupPieceGen sU1xTK cov80 (p₁ := 3) (q₁ := 1) (p₂ := 2) (q₂ := 1) (p := 5) (q := 2) rfl rfl
      (gysin80 3 1 ⟨rfl⟩) (omega80 2 1 ⟨rfl⟩) α = 0 := by
    apply Subtype.ext
    rw [cupPieceGen_coe_refl sU1xTK cov80]
    have hL : deRhamSecRes sU1xTK (opensInter_le_awFront (q₁ := 1) (q₂ := 1) cov80.open_ α) 3
        (gysin80 3 1 ⟨rfl⟩ (α ∘ awFront 1 1)) =
        gysinB (K := K) (secRes sU1xTK hk0 ∘ fRect k0)
          (e80.symm (α 0)).1 (e80.symm (α 1)).1 := by
      rw [gysin80_31_eq (α ∘ awFront 1 1)]
      dsimp only [Function.comp_apply]
      have hu : ∀ m : Fin 2, IsUnit ((secRes sU1xTK
          ((opensInter_le cov80.open_ (α ∘ awFront 1 1) 0).trans (open80_le_rectOpen _)) ∘ fRect k0)
          (e80.symm (α (awFront 1 1 m))).1.castSucc) := fun m => by
        have hle := (opensInter_le cov80.open_ (α ∘ awFront 1 1) m).trans (open80_le_open20 _)
        have h1 := isUnit_cov6Gen_on_inter ((opensInter_le cov80.open_ (α ∘ awFront 1 1) 0).trans (open80_le_rectOpen _))
          (by rw [open24_castSucc_eq_open20]; exact hle)
        have hg : cov6Gen (fRect k0) (q5Rect k0) (e80.symm (α (awFront 1 1 m))).1.castSucc =
            fRect k0 (e80.symm (α (awFront 1 1 m))).1.castSucc := by
          generalize (e80.symm (α (awFront 1 1 m))).1 = r; fin_cases r <;> rfl
        change IsUnit (secRes sU1xTK _ (fRect k0 (e80.symm (α (awFront 1 1 m))).1.castSucc))
        rw [← hg]; exact h1
      change deRhamMap (secRes sU1xTK _) 3
          (gysinB (K := K) (secRes sU1xTK ((opensInter_le cov80.open_ (α ∘ awFront 1 1) 0).trans (open80_le_rectOpen _)) ∘ fRect k0)
            (e80.symm (α (awFront 1 1 0))).1 (e80.symm (α (awFront 1 1 1))).1) = _
      rw [gysinB_map (secRes sU1xTK _) _ (hu 0) (hu 1)]
      have hcf : (secRes sU1xTK (opensInter_le_awFront (q₁ := 1) (q₂ := 1) cov80.open_ α) ∘
          (secRes sU1xTK ((opensInter_le cov80.open_ (α ∘ awFront 1 1) 0).trans (open80_le_rectOpen _)) ∘ fRect k0)) =
          (secRes sU1xTK hk0 ∘ fRect k0) :=
        funext fun m => AlgHom.congr_fun (secRes_comp sU1xTK _ _) (fRect k0 m)
      rw [hcf]; rfl
    have hR := omega80_21_res_val hk0 (α ∘ awBack 1 1)
      (opensInter_le_awBack (q₁ := 1) (q₂ := 1) cov80.open_ α)
    rw [hL, hR, Algebra.mul_smul_comm,
      gysinB_mul_thetaFormVal_eq_zero hvG hGdz (idxI (e80.symm (α 0)).2) ua0.unit⁻¹.1 ua0.val_inv_mul
        (secRes sU1xTK hk0 ∘ fRect k0) (secRes sU1xTK hk0 ∘ ftRect k0)
        (fun m s => secRes sU1xTK hk0 (fzRect k0 m s)) hDf heul
        (e80.symm (α 0)).1 (e80.symm (α 1)).1 _ _,
      smul_zero, zsmul_zero]; rfl
  rw [h2, h3, add_zero]

/-- Helper: `(6, 1)` cup product on `cov80` vanishes (`gysinB ∧ τ = 0`). -/
private lemma cechCup80_gysin_omega_61 (α : Fin 2 → Fin 80) :
    cechCup sU1xTK cov80 4 3 gysin80 omega80 6 1 ⟨rfl⟩ α = 0 := by
  rw [cechCupGen_61_eq sU1xTK cov80 gysin80 omega80 α (gysin80_eq_zero_of_ne ⟨rfl⟩ (by decide) (by decide))]
  let k0 := idxK (e80.symm (α 0)).2
  let W := opensInter cov80.open_ α
  have hk0 : W ≤ rectOpen k0 := (opensInter_le cov80.open_ α 0).trans (open80_le_rectOpen _)
  have ua0 := isUnit_GRect_on_cov80 hk0 ((opensInter_le cov80.open_ α 0).trans (open80_le_preimage_cov16 _))
  have hvG : ∑ m : Fin 5, (secRes sU1xTK hk0 ∘ v5Rect k0) m * (secRes sU1xTK hk0 ∘ GRect k0) m = 0 := by
    simp only [Function.comp_apply, ← map_mul, ← map_sum, euler_GRect, map_zero]
  have hGdz : ∑ s : Fin 5, (secRes sU1xTK hk0 ∘ GRect k0) s •
      KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk0 (z5Rect k0 s)) = 0 := by
    have h := congrArg (kaehlerMap (secRes sU1xTK hk0)) (sum_GRect_D_z5Rect k0)
    rw [map_sum, map_zero] at h
    simpa only [Function.comp_apply, kaehlerMap_smul, kaehlerMap_D] using h
  have hDf : ∀ m : Fin 6, KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk0 (fRect k0 m)) =
      secRes sU1xTK hk0 (ftRect k0 m) • KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk0 (tRect k0)) +
      ∑ s : Fin 5, secRes sU1xTK hk0 (fzRect k0 m s) •
        KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk0 (z5Rect k0 s)) := fun m => by
    have h := congrArg (kaehlerMap (secRes sU1xTK hk0)) (D_fRect k0 m)
    rw [kaehlerMap_D, map_add, kaehlerMap_smul, kaehlerMap_D, map_sum] at h
    simpa only [kaehlerMap_smul, kaehlerMap_D] using h
  have heul : ∀ m : Fin 6, ∑ s : Fin 5, (secRes sU1xTK hk0 ∘ v5Rect k0) s *
      secRes sU1xTK hk0 (fzRect k0 m s) = (gysinWt m : Sec sU1xTK W) * secRes sU1xTK hk0 (fRect k0 m) := fun m => by
    have h := congrArg (secRes sU1xTK hk0) (euler_fzRect k0 m)
    rw [map_sum, map_mul, map_natCast] at h
    simpa only [Function.comp_apply, map_mul] using h
  apply Subtype.ext
  rw [cupPieceGen_coe_refl sU1xTK cov80]
  have hL : deRhamSecRes sU1xTK (opensInter_le_awFront (q₁ := 1) (q₂ := 0) cov80.open_ α) 3
      (gysin80 3 1 ⟨rfl⟩ (α ∘ awFront 1 0)) =
      gysinB (K := K) (secRes sU1xTK hk0 ∘ fRect k0)
        (e80.symm (α 0)).1 (e80.symm (α 1)).1 := by
    rw [gysin80_31_eq (α ∘ awFront 1 0)]
    dsimp only [Function.comp_apply]
    have hu : ∀ m : Fin 2, IsUnit ((secRes sU1xTK
        ((opensInter_le cov80.open_ (α ∘ awFront 1 0) 0).trans (open80_le_rectOpen _)) ∘ fRect k0)
        (e80.symm (α (awFront 1 0 m))).1.castSucc) := fun m => by
      have hle := (opensInter_le cov80.open_ (α ∘ awFront 1 0) m).trans (open80_le_open20 _)
      have h1 := isUnit_cov6Gen_on_inter ((opensInter_le cov80.open_ (α ∘ awFront 1 0) 0).trans (open80_le_rectOpen _))
        (by rw [open24_castSucc_eq_open20]; exact hle)
      have hg : cov6Gen (fRect k0) (q5Rect k0) (e80.symm (α (awFront 1 0 m))).1.castSucc =
          fRect k0 (e80.symm (α (awFront 1 0 m))).1.castSucc := by
        generalize (e80.symm (α (awFront 1 0 m))).1 = r; fin_cases r <;> rfl
      change IsUnit (secRes sU1xTK _ (fRect k0 (e80.symm (α (awFront 1 0 m))).1.castSucc))
      rw [← hg]; exact h1
    change deRhamMap (secRes sU1xTK _) 3
        (gysinB (K := K) (secRes sU1xTK ((opensInter_le cov80.open_ (α ∘ awFront 1 0) 0).trans (open80_le_rectOpen _)) ∘ fRect k0)
          (e80.symm (α (awFront 1 0 0))).1 (e80.symm (α (awFront 1 0 1))).1) = _
    rw [gysinB_map (secRes sU1xTK _) _ (hu 0) (hu 1)]
    have hcf : (secRes sU1xTK (opensInter_le_awFront (q₁ := 1) (q₂ := 0) cov80.open_ α) ∘
        (secRes sU1xTK ((opensInter_le cov80.open_ (α ∘ awFront 1 0) 0).trans (open80_le_rectOpen _)) ∘ fRect k0)) =
        (secRes sU1xTK hk0 ∘ fRect k0) :=
      funext fun m => AlgHom.congr_fun (secRes_comp sU1xTK _ _) (fRect k0 m)
    rw [hcf]; rfl
  obtain ⟨c, hc⟩ := omega80_30_res_val hk0 (α ∘ awBack 1 0)
    (opensInter_le_awBack (q₁ := 1) (q₂ := 0) cov80.open_ α)
  rw [hL, hc, Algebra.mul_smul_comm,
    gysinB_mul_phiFormVal_eq_zero hvG hGdz (idxI (e80.symm (α 0)).2) ua0.unit⁻¹.1 ua0.val_inv_mul
      (secRes sU1xTK hk0 ∘ fRect k0) (secRes sU1xTK hk0 ∘ ftRect k0)
      (fun m s => secRes sU1xTK hk0 (fzRect k0 m s)) hDf heul
      (e80.symm (α 0)).1 (e80.symm (α 1)).1 _,
    smul_zero, zsmul_zero]; rfl

/-- Helper: all other bidegrees `(p, q)` with `p + q = 7` of `cechCup gysin80 omega80` vanish. -/
private lemma cechCup80_gysin_omega_other {p q : ℕ} (hpq : PLift (p + q = 4 + 3))
    (h43 : ¬ (p = 4 ∧ q = 3)) (h52 : ¬ (p = 5 ∧ q = 2)) (h61 : ¬ (p = 6 ∧ q = 1))
    (α : Fin (q + 1) → Fin 80) :
    cechCup sU1xTK cov80 4 3 gysin80 omega80 p q hpq α = 0 := by
  rw [cechCupGen_apply sU1xTK cov80]
  refine Finset.sum_eq_zero fun p₁ _ => ?_
  split_ifs with hq₁
  · have hsum : p + q = 7 := hpq.down
    by_cases hL : (p₁.1 = 2 ∧ 4 - p₁.1 = 2) ∨ (p₁.1 = 3 ∧ 4 - p₁.1 = 1)
    · have hR : ¬ (p - p₁.1 = 3 ∧ q - (4 - p₁.1) = 0) ∧ ¬ (p - p₁.1 = 2 ∧ q - (4 - p₁.1) = 1) := by
        constructor <;> intro hr <;> rcases hL with ⟨hl1, hl2⟩ | ⟨hl1, hl2⟩
        · exact h52 ⟨by omega, by omega⟩
        · exact h61 ⟨by omega, by omega⟩
        · exact h43 ⟨by omega, by omega⟩
        · exact h52 ⟨by omega, by omega⟩
      exact cupPieceGen_zero_right sU1xTK cov80 _ _ _ _ α (omega80_eq_zero_of_ne ⟨by omega⟩ hR.1 hR.2)
    · have hL1 : ¬ (p₁.1 = 2 ∧ 4 - p₁.1 = 2) := fun h => hL (Or.inl h)
      have hL2 : ¬ (p₁.1 = 3 ∧ 4 - p₁.1 = 1) := fun h => hL (Or.inr h)
      exact cupPieceGen_zero_left sU1xTK cov80 _ _ _ _ α (gysin80_eq_zero_of_ne ⟨by omega⟩ hL1 hL2)
  · rfl

private lemma cechDiff_eq_zero_of_zero {p q : ℕ} {c : cechObj sU1xTK cov80.open_ p q}
    (hc : ∀ β : Fin (q + 1) → Fin 80, c β = 0) (α : Fin (q + 2) → Fin 80) :
    cechDiff sU1xTK cov80.open_ p q c α = 0 := by
  change ∑ i : Fin (q + 2), (-1 : ℤ) ^ i.1 •
    deRhamSecRes sU1xTK (opensInter_le_face cov80.open_ α i) p (c (α ∘ i.succAbove)) = 0
  exact Finset.sum_eq_zero fun i _ => by rw [hc (α ∘ i.succAbove), map_zero, smul_zero]

/-- **Exact Cochain-Level Cup Identity on `cov80`:**
`cechCup gysin80 omega80 + totD 6 beta80 = (refinementMap cov20 cov80).f 7 lambda3Cocycle`. -/
theorem cechCup_gysin80_omega80_add_totD_beta80 :
    cechCup sU1xTK cov80 4 3 gysin80 omega80 +
        (cechDeRhamBicomplex sU1xTK cov80).totD 6 beta80 =
      (refinementMap sU1xTK cov20 cov80 ρ80_20 hρ80_20).f (Int.ofNat 7) lambda3Cocycle := by
  funext p q hpq
  have hpq' : p + q = 7 := hpq.down
  by_cases h43 : p = 4 ∧ q = 3
  · rcases h43 with ⟨rfl, rfl⟩
    funext α
    let k0 := idxK (e80.symm (α 0)).2
    let W := opensInter cov80.open_ α
    have hk0 : W ≤ rectOpen k0 := (opensInter_le cov80.open_ α 0).trans (open80_le_rectOpen _)
    have ua2 := isUnit_GRect_on_cov80 hk0 ((opensInter_le cov80.open_ α 2).trans (open80_le_preimage_cov16 _))
    have ua3 := isUnit_GRect_on_cov80 hk0 ((opensInter_le cov80.open_ α 3).trans (open80_le_preimage_cov16 _))
    have h33 : beta80 3 3 ⟨rfl⟩ α = 0 := beta80_apply_eq_zero_of_ne ⟨rfl⟩ (by decide) α
    have href := refinementMap_apply_80_20 7 4 3 ⟨rfl⟩ lambda3Cocycle α
    change cechCup sU1xTK cov80 4 3 gysin80 omega80 4 3 ⟨rfl⟩ α +
        (deRhamDiff K (Sec sU1xTK W) 3 (beta80 3 3 ⟨rfl⟩ α) +
          (-1 : ℤ) ^ (4 : ℕ) • cechDiff sU1xTK cov80.open_ 4 2 (beta80 4 2 ⟨rfl⟩) α) =
      (refinementMap sU1xTK cov20 cov80 ρ80_20 hρ80_20).f (Int.ofNat 7) lambda3Cocycle 4 3 ⟨rfl⟩ α
    rw [cechCup80_gysin_omega_43 α, h33, map_zero, zero_add,
      show (-1 : ℤ) ^ (4 : ℕ) = 1 by decide, one_zsmul, href]
    have hRHS : deRhamSecRes sU1xTK
        (show opensInter cov80.open_ α ≤ opensInter cov20.open_ (ρ80_20 ∘ α) from
          le_iInf fun m => (opensInter_le cov80.open_ α m).trans (hρ80_20 (α m))) 4
        (lambda3Cocycle 4 3 ⟨rfl⟩ (ρ80_20 ∘ α)) =
        dtMulOmegaTK4 k0 hk0 (lambda3Scalar k0 hk0
          (e80.symm (α 0)).1 (e80.symm (α 1)).1 (e80.symm (α 2)).1 (e80.symm (α 3)).1) := by
      unfold lambda3Cocycle
      simp only [and_self, ↓reduceDIte]
      rw [dtMulOmegaTK4_res]
      have he0 : ∀ m : Fin 4, e20.symm (ρ80_20 (α m)) = ((e80.symm (α m)).1, idxK (e80.symm (α m)).2) :=
        fun m => Equiv.symm_apply_apply e20 _
      let W' := opensInter cov20.open_ (ρ80_20 ∘ α)
      let k' := (e20.symm ((ρ80_20 ∘ α) 0)).2
      have hk' : W' ≤ rectOpen k' := (opensInter_le cov20.open_ (ρ80_20 ∘ α) 0).trans (open20_le_rectOpen _)
      have hW_le' : W ≤ W' := le_iInf fun m => (opensInter_le cov80.open_ α m).trans (hρ80_20 (α m))
      have hres_l : secRes sU1xTK hW_le' (lambda3Scalar k' hk'
          (e20.symm ((ρ80_20 ∘ α) 0)).1 (e20.symm ((ρ80_20 ∘ α) 1)).1
          (e20.symm ((ρ80_20 ∘ α) 2)).1 (e20.symm ((ρ80_20 ∘ α) 3)).1) =
          lambda3Scalar k' (hW_le'.trans hk')
            (e20.symm ((ρ80_20 ∘ α) 0)).1 (e20.symm ((ρ80_20 ∘ α) 1)).1
            (e20.symm ((ρ80_20 ∘ α) 2)).1 (e20.symm ((ρ80_20 ∘ α) 3)).1 := by
        dsimp only [lambda3Scalar]
        have huf : ∀ m : Fin 4, IsUnit ((secRes sU1xTK hk' ∘ fRect k') (e20.symm ((ρ80_20 ∘ α) m)).1.castSucc) := fun m => by
          have hu := isUnit_cov6Gen_on_inter hk'
            (by rw [open24_castSucc_eq_open20]; exact opensInter_le cov20.open_ (ρ80_20 ∘ α) m)
          have hgen : cov6Gen (fRect k') (q5Rect k') (e20.symm ((ρ80_20 ∘ α) m)).1.castSucc =
              fRect k' (e20.symm ((ρ80_20 ∘ α) m)).1.castSucc := by
            generalize (e20.symm ((ρ80_20 ∘ α) m)).1 = r; fin_cases r <;> rfl
          change IsUnit (secRes sU1xTK hk' (fRect k' (e20.symm ((ρ80_20 ∘ α) m)).1.castSucc))
          rw [← hgen]; exact hu
        rw [map_mul, lambda3_map (secRes sU1xTK hW_le') _ _ (huf 0) (huf 1) (huf 2) (huf 3)]
        have hcomp : ∀ x, secRes sU1xTK hW_le' (secRes sU1xTK hk' x) = secRes sU1xTK (hW_le'.trans hk') x :=
          fun x => AlgHom.congr_fun (secRes_comp sU1xTK hW_le' hk') x
        have hcf : (secRes sU1xTK hW_le' ∘ (secRes sU1xTK hk' ∘ fRect k')) =
            (secRes sU1xTK (hW_le'.trans hk') ∘ fRect k') := funext fun m => hcomp (fRect k' m)
        have hcft : (secRes sU1xTK hW_le' ∘ (secRes sU1xTK hk' ∘ ftRect k')) =
            (secRes sU1xTK (hW_le'.trans hk') ∘ ftRect k') := funext fun m => hcomp (ftRect k' m)
        rw [hcomp, hcf, hcft]
      rw [hres_l, dtMulOmegaTK4_chart_change k0 k' hk0 (hW_le'.trans hk'),
        lambda3Scalar_chart_change k0 k' hk0 (hW_le'.trans hk')]
      simp only [Function.comp_apply, he0]
    have hface : ∀ i : Fin 4,
        deRhamSecRes sU1xTK (opensInter_le_face cov80.open_ α i) 4
          (beta80 4 2 ⟨rfl⟩ (α ∘ i.succAbove)) =
        dtMulOmegaTK4 k0 hk0
          (beta80Scalar k0 hk0
            (e80.symm (α (i.succAbove 0))).1 (e80.symm (α (i.succAbove 1))).1
            (e80.symm (α (i.succAbove 2))).1 (idxI (e80.symm (α (i.succAbove 2))).2)
            (isUnit_GRect_on_cov80 hk0
              ((opensInter_le cov80.open_ α (i.succAbove 2)).trans (open80_le_preimage_cov16 _)))) := by
      intro i
      unfold beta80
      simp only [and_self, ↓reduceDIte]
      rw [dtMulOmegaTK4_res]
      dsimp only [Function.comp_apply]
      let ki := idxK (e80.symm (α (i.succAbove 0))).2
      let Wi := opensInter cov80.open_ (α ∘ i.succAbove)
      have hWi : Wi ≤ rectOpen ki := (opensInter_le cov80.open_ (α ∘ i.succAbove) 0).trans (open80_le_rectOpen _)
      have hki : W ≤ rectOpen ki := (opensInter_le_face cov80.open_ α i).trans hWi
      have uki := isUnit_GRect_on_cov80 hki
        ((opensInter_le cov80.open_ α (i.succAbove 2)).trans (open80_le_preimage_cov16 _))
      have huf : ∀ m : Fin 3, IsUnit ((secRes sU1xTK hWi ∘ fRect ki) (e80.symm (α (i.succAbove m))).1.castSucc) := fun m => by
        have hle := (opensInter_le cov80.open_ (α ∘ i.succAbove) m).trans (open80_le_open20 _)
        have h1 := isUnit_cov6Gen_on_inter hWi (by rw [open24_castSucc_eq_open20]; exact hle)
        have hg : cov6Gen (fRect ki) (q5Rect ki) (e80.symm (α (i.succAbove m))).1.castSucc =
            fRect ki (e80.symm (α (i.succAbove m))).1.castSucc := by
          generalize (e80.symm (α (i.succAbove m))).1 = r; fin_cases r <;> rfl
        change IsUnit (secRes sU1xTK hWi (fRect ki (e80.symm (α (i.succAbove m))).1.castSucc))
        rw [← hg]; exact h1
      rw [beta80Scalar_res ki (opensInter_le_face cov80.open_ α i) hWi _ _ _ _ (huf 0) (huf 1) (huf 2) _ uki,
        dtMulOmegaTK4_chart_change k0 ki hk0 hki,
        beta80Scalar_chart_change k0 ki hk0 hki _ _ _ _ _ uki]
    rw [hRHS]
    change dtMulOmegaTK4 k0 hk0 _ +
        ∑ i : Fin 4, (-1 : ℤ) ^ i.1 • deRhamSecRes sU1xTK (opensInter_le_face cov80.open_ α i) 4
          (beta80 4 2 ⟨rfl⟩ (α ∘ i.succAbove)) = dtMulOmegaTK4 k0 hk0 _
    simp_rw [hface, ← dtMulOmegaTK4_zsmul]
    rw [← dtMulOmegaTK4_sum, ← dtMulOmegaTK4_add]
    congr 1
    rw [Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 by rfl,
      pow_zero, pow_one, show ((-1 : ℤ) ^ 2) = 1 by decide, show ((-1 : ℤ) ^ 3) = -1 by decide,
      one_zsmul, neg_one_zsmul]
    have hsucc : ∀ (i : Fin 4) (j : Fin 3),
        i.succAbove j = ![
          ![(1 : Fin 4), 2, 3],
          ![(0 : Fin 4), 2, 3],
          ![(0 : Fin 4), 1, 3],
          ![(0 : Fin 4), 1, 2]] i j := by
      intro i j; fin_cases i <;> fin_cases j <;> rfl
    simp only [hsucc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      beta80Scalar, lambda3Scalar]
    have hrel : (secRes sU1xTK hk0 ∘ fRect k0) 2 * (secRes sU1xTK hk0 ∘ fRect k0) 3 +
        (secRes sU1xTK hk0 ∘ fRect k0) 0 * (secRes sU1xTK hk0 ∘ fRect k0) 4 +
        (secRes sU1xTK hk0 ∘ fRect k0) 1 * (secRes sU1xTK hk0 ∘ fRect k0) 5 = 0 := by
      simp only [Function.comp_apply, ← map_mul, ← map_add, fRect_rel, map_zero]
    have hdt : (secRes sU1xTK hk0 ∘ ftRect k0) 2 * (secRes sU1xTK hk0 ∘ fRect k0) 3 +
        (secRes sU1xTK hk0 ∘ fRect k0) 2 * (secRes sU1xTK hk0 ∘ ftRect k0) 3 +
        (secRes sU1xTK hk0 ∘ ftRect k0) 0 * (secRes sU1xTK hk0 ∘ fRect k0) 4 +
        (secRes sU1xTK hk0 ∘ fRect k0) 0 * (secRes sU1xTK hk0 ∘ ftRect k0) 4 +
        (secRes sU1xTK hk0 ∘ ftRect k0) 1 * (secRes sU1xTK hk0 ∘ fRect k0) 5 +
        (secRes sU1xTK hk0 ∘ fRect k0) 1 * (secRes sU1xTK hk0 ∘ ftRect k0) 5 = 0 := by
      simp only [Function.comp_apply, ← map_mul, ← map_add, fRect_dt_rel, map_zero]
    have hds : ∀ s : Fin 5,
        (fun m s => secRes sU1xTK hk0 (fzRect k0 m s)) 2 s * (secRes sU1xTK hk0 ∘ fRect k0) 3 +
        (secRes sU1xTK hk0 ∘ fRect k0) 2 * (fun m s => secRes sU1xTK hk0 (fzRect k0 m s)) 3 s +
        (fun m s => secRes sU1xTK hk0 (fzRect k0 m s)) 0 s * (secRes sU1xTK hk0 ∘ fRect k0) 4 +
        (secRes sU1xTK hk0 ∘ fRect k0) 0 * (fun m s => secRes sU1xTK hk0 (fzRect k0 m s)) 4 s +
        (fun m s => secRes sU1xTK hk0 (fzRect k0 m s)) 1 s * (secRes sU1xTK hk0 ∘ fRect k0) 5 +
        (secRes sU1xTK hk0 ∘ fRect k0) 1 * (fun m s => secRes sU1xTK hk0 (fzRect k0 m s)) 5 s =
        (secRes sU1xTK hk0 ∘ GRect k0) s := fun s => by
      simp only [Function.comp_apply, ← map_mul, ← map_add, fRect_ds_rel]
    have hu : ∀ m : Fin 4, IsUnit ((secRes sU1xTK hk0 ∘ fRect k0) (e80.symm (α m)).1.castSucc) := fun m => by
      have hle := (opensInter_le cov80.open_ α m).trans (open80_le_open20 _)
      have h1 := isUnit_cov6Gen_on_inter hk0 (by rw [open24_castSucc_eq_open20]; exact hle)
      have hg : cov6Gen (fRect k0) (q5Rect k0) (e80.symm (α m)).1.castSucc =
          fRect k0 (e80.symm (α m)).1.castSucc := by
        generalize (e80.symm (α m)).1 = r; fin_cases r <;> rfl
      change IsUnit (secRes sU1xTK hk0 (fRect k0 (e80.symm (α m)).1.castSucc))
      rw [← hg]; exact h1
    have hcech := cGysinA_cech (K := K) (fz := fun m s => secRes sU1xTK hk0 (fzRect k0 m s))
      (G := secRes sU1xTK hk0 ∘ GRect k0) hrel hdt hds (hu 0) (hu 1) (hu 2) (hu 3)
      (idxI (e80.symm (α 3)).2)
    dsimp only [Function.comp_apply] at hcech
    have hGa3 : ua3.unit⁻¹.1 * secRes sU1xTK hk0 (GRect k0 (idxI (e80.symm (α 3)).2)) = 1 :=
      ua3.val_inv_mul
    linear_combination
      (secRes sU1xTK hk0 (RRect k0) * ua3.unit⁻¹.1) * hcech +
      (lambda3 (K := K) (secRes sU1xTK hk0 ∘ fRect k0) (secRes sU1xTK hk0 ∘ ftRect k0)
        (e80.symm (α 0)).1 (e80.symm (α 1)).1 (e80.symm (α 2)).1 (e80.symm (α 3)).1 *
        secRes sU1xTK hk0 (RRect k0)) * hGa3
  · by_cases h52 : p = 5 ∧ q = 2
    · rcases h52 with ⟨rfl, rfl⟩
      funext α
      have hl : lambda3Cocycle 5 2 ⟨rfl⟩ (ρ80_20 ∘ α) = 0 :=
        lambda3Cocycle_apply_eq_zero_of_ne ⟨rfl⟩ (by decide) _
      have hbc : cechDiff sU1xTK cov80.open_ 5 1 (beta80 5 1 ⟨rfl⟩) α = 0 :=
        cechDiff_eq_zero_of_zero (beta80_apply_eq_zero_of_ne ⟨rfl⟩ (by decide)) α
      have href := refinementMap_apply_80_20 7 5 2 ⟨rfl⟩ lambda3Cocycle α
      change cechCup sU1xTK cov80 4 3 gysin80 omega80 5 2 ⟨rfl⟩ α +
          (deRhamDiff K (Sec sU1xTK (opensInter cov80.open_ α)) 4 (beta80 4 2 ⟨rfl⟩ α) +
            (-1 : ℤ) ^ (5 : ℕ) • cechDiff sU1xTK cov80.open_ 5 1 (beta80 5 1 ⟨rfl⟩) α) =
        (refinementMap sU1xTK cov20 cov80 ρ80_20 hρ80_20).f (Int.ofNat 7) lambda3Cocycle 5 2 ⟨rfl⟩ α
      rw [cechCup80_gysin_omega_52 α, hbc, smul_zero, add_zero, zero_add, href, hl, map_zero]
      apply Subtype.ext
      change deRhamTotalDiff K _ _ = 0
      unfold beta80
      simp only [and_self, ↓reduceDIte]
      obtain ⟨g, hloc⟩ := cov80_opensInter_isLocalization α
      exact totDiff_dt_mul_smul_omegaTK3_of_isLocalization (idxK (e80.symm (α 0)).2) _ g hloc _
    · by_cases h61 : p = 6 ∧ q = 1
      · rcases h61 with ⟨rfl, rfl⟩
        funext α
        have hl : lambda3Cocycle 6 1 ⟨rfl⟩ (ρ80_20 ∘ α) = 0 :=
          lambda3Cocycle_apply_eq_zero_of_ne ⟨rfl⟩ (by decide) _
        have hb1 : beta80 5 1 ⟨rfl⟩ α = 0 := beta80_apply_eq_zero_of_ne ⟨rfl⟩ (by decide) α
        have hb2 : cechDiff sU1xTK cov80.open_ 6 0 (beta80 6 0 ⟨rfl⟩) α = 0 :=
          cechDiff_eq_zero_of_zero (beta80_apply_eq_zero_of_ne ⟨rfl⟩ (by decide)) α
        have href := refinementMap_apply_80_20 7 6 1 ⟨rfl⟩ lambda3Cocycle α
        change cechCup sU1xTK cov80 4 3 gysin80 omega80 6 1 ⟨rfl⟩ α +
            (deRhamDiff K (Sec sU1xTK (opensInter cov80.open_ α)) 5 (beta80 5 1 ⟨rfl⟩ α) +
              (-1 : ℤ) ^ (6 : ℕ) • cechDiff sU1xTK cov80.open_ 6 0 (beta80 6 0 ⟨rfl⟩) α) =
          (refinementMap sU1xTK cov20 cov80 ρ80_20 hρ80_20).f (Int.ofNat 7) lambda3Cocycle 6 1 ⟨rfl⟩ α
        rw [cechCup80_gysin_omega_61 α, hb1, hb2, map_zero, smul_zero, add_zero, add_zero, href, hl, map_zero]
      · cases p with
        | zero =>
          cases q with
          | zero => omega
          | succ q' =>
            funext α
            have hc0 := cechCup80_gysin_omega_other hpq h43 h52 h61 α
            have hl : lambda3Cocycle 0 (q' + 1) hpq (ρ80_20 ∘ α) = 0 :=
              lambda3Cocycle_apply_eq_zero_of_ne hpq h43 _
            have hbc : cechDiff sU1xTK cov80.open_ 0 q' (beta80 0 q' ⟨by omega⟩) α = 0 :=
              cechDiff_eq_zero_of_zero (beta80_apply_eq_zero_of_ne ⟨by omega⟩ (by omega)) α
            have href := refinementMap_apply_80_20 7 0 (q' + 1) hpq lambda3Cocycle α
            change cechCup sU1xTK cov80 4 3 gysin80 omega80 0 (q' + 1) hpq α +
                ((0 : deRhamModule K (Sec sU1xTK (opensInter cov80.open_ α)) 0) +
                  (-1 : ℤ) ^ (0 : ℕ) • cechDiff sU1xTK cov80.open_ 0 q' (beta80 0 q' ⟨by omega⟩) α) =
              (refinementMap sU1xTK cov20 cov80 ρ80_20 hρ80_20).f (Int.ofNat 7) lambda3Cocycle 0 (q' + 1) hpq α
            rw [hc0, hbc, smul_zero, add_zero, add_zero, href, hl, map_zero]
        | succ p' =>
          cases q with
          | zero =>
            funext α
            have hc0 := cechCup80_gysin_omega_other hpq h43 h52 h61 α
            have hl : lambda3Cocycle (p' + 1) 0 hpq (ρ80_20 ∘ α) = 0 :=
              lambda3Cocycle_apply_eq_zero_of_ne hpq h43 _
            have hb : beta80 p' 0 ⟨by omega⟩ α = 0 :=
              beta80_apply_eq_zero_of_ne ⟨by omega⟩ (by omega) α
            have href := refinementMap_apply_80_20 7 (p' + 1) 0 hpq lambda3Cocycle α
            change cechCup sU1xTK cov80 4 3 gysin80 omega80 (p' + 1) 0 hpq α +
                (deRhamDiff K (Sec sU1xTK (opensInter cov80.open_ α)) p' (beta80 p' 0 ⟨by omega⟩ α) + 0) =
              (refinementMap sU1xTK cov20 cov80 ρ80_20 hρ80_20).f (Int.ofNat 7) lambda3Cocycle (p' + 1) 0 hpq α
            rw [hc0, hb, map_zero, add_zero, add_zero, href, hl, map_zero]
          | succ q' =>
            funext α
            have hc0 := cechCup80_gysin_omega_other hpq h43 h52 h61 α
            have hl : lambda3Cocycle (p' + 1) (q' + 1) hpq (ρ80_20 ∘ α) = 0 :=
              lambda3Cocycle_apply_eq_zero_of_ne hpq h43 _
            have h1 : ¬ (p' = 4 ∧ q' + 1 = 2) := fun h => h52 ⟨by omega, h.2⟩
            have h2 : ¬ (p' + 1 = 4 ∧ q' = 2) := fun h => h43 ⟨h.1, by omega⟩
            have hb1 : beta80 p' (q' + 1) ⟨by omega⟩ α = 0 := beta80_apply_eq_zero_of_ne ⟨by omega⟩ h1 α
            have hb2c : cechDiff sU1xTK cov80.open_ (p' + 1) q' (beta80 (p' + 1) q' ⟨by omega⟩) α = 0 :=
              cechDiff_eq_zero_of_zero (beta80_apply_eq_zero_of_ne ⟨by omega⟩ h2) α
            have href := refinementMap_apply_80_20 7 (p' + 1) (q' + 1) hpq lambda3Cocycle α
            change cechCup sU1xTK cov80 4 3 gysin80 omega80 (p' + 1) (q' + 1) hpq α +
                (deRhamDiff K (Sec sU1xTK (opensInter cov80.open_ α)) p' (beta80 p' (q' + 1) ⟨by omega⟩ α) +
                  (-1 : ℤ) ^ (p' + 1) • cechDiff sU1xTK cov80.open_ (p' + 1) q' (beta80 (p' + 1) q' ⟨by omega⟩) α) =
              (refinementMap sU1xTK cov20 cov80 ρ80_20 hρ80_20).f (Int.ofNat 7) lambda3Cocycle (p' + 1) (q' + 1) hpq α
            rw [hc0, hb1, hb2c, map_zero, smul_zero, add_zero, add_zero, href, hl, map_zero]

end Cover80AndCupIdentity

/-! ## Part 4: Cohomology-Level Cup Pairing Theorem -/

section GysinCupTheorem

private lemma KChainMap_totD_apply_zero {L : Type} [CommRing L] {C D : KBicomplex.{0, 0} L}
    (F : KChainMap C.tot D.tot) (n : ℕ) (x : C.totObj n) (hx : C.totD n x = 0) :
    D.totD n (F.f (Int.ofNat n) x) = 0 := by
  let x' : C.tot.obj (Int.ofNat n) := x
  have hcomm := LinearMap.congr_fun (F.comm (Int.ofNat n)) x'
  change (D.tot.d (Int.ofNat n) ∘ₗ F.f (Int.ofNat n)) x' = 0
  rw [hcomm, LinearMap.comp_apply]
  have hx' : C.tot.d (Int.ofNat n) x' = 0 := hx
  rw [hx', map_zero]

private lemma tot_mem_boundaries_of_totD {L : Type} [CommRing L] {C : KBicomplex.{0, 0} L}
    {n : ℕ} (b : C.totObj n) :
    (C.totD n b : C.tot.obj (Int.ofNat (n + 1))) ∈ C.tot.boundaries (Int.ofNat (n + 1)) := by
  have hsub : Int.ofNat (n + 1) - 1 = Int.ofNat n := Int.add_sub_cancel (Int.ofNat n) 1
  have haux : ∀ (i : ℤ) (hi : i = Int.ofNat n) (heq : i + 1 = Int.ofNat (n + 1)),
      ∃ z : C.tot.obj i, C.tot.dEq heq z = C.totD n b := by
    intro i hi heq; subst hi; exact ⟨b, rfl⟩
  exact haux (Int.ofNat (n + 1) - 1) hsub (sub_add_cancel _ _)

private lemma mkH_eq_of_add_totD {L : Type} [CommRing L] {C : KBicomplex.{0, 0} L} {n : ℕ}
    {x y : C.totObj (n + 1)} (hx : C.totD (n + 1) x = 0) (hy : C.totD (n + 1) y = 0)
    (b : C.totObj n) (h : x + C.totD n b = y) :
    C.tot.mkH (Int.ofNat (n + 1)) x hx = C.tot.mkH (Int.ofNat (n + 1)) y hy := by
  let x' : C.tot.obj (Int.ofNat (n + 1)) := x
  let y' : C.tot.obj (Int.ofNat (n + 1)) := y
  have hx' : C.tot.d (Int.ofNat (n + 1)) x' = 0 := hx
  have hy' : C.tot.d (Int.ofNat (n + 1)) y' = 0 := hy
  change C.tot.mkH (Int.ofNat (n + 1)) x' hx' = C.tot.mkH (Int.ofNat (n + 1)) y' hy'
  rw [KComplex.mkH_eq_mkH_iff]
  have hxy : x' - y' = C.totD n (-b) := by
    change x - y = C.totD n (-b)
    rw [map_neg, ← h]
    abel
  rw [hxy]
  exact tot_mem_boundaries_of_totD (-b)

private lemma H_dR_equiv_refinement_mkH {L : Type} [CommRing L] {X : Scheme.{0}} [X.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} (hX : Nonempty (FinAffineCover X))
    (U V : FinAffineCover X) (ρ : Fin V.m → Fin U.m) (hρ : ∀ i, V.open_ i ≤ U.open_ (ρ i))
    (n : ℕ) (x : (cechDeRhamBicomplex sX U).totObj n)
    (hx : (cechDeRhamBicomplex sX U).totD n x = 0)
    (y : (cechDeRhamBicomplex sX V).totObj n)
    (hy : y = (refinementMap sX U V ρ hρ).f (Int.ofNat n) x)
    (hfy : (cechDeRhamBicomplex sX V).totD n y = 0) :
    H_dR_equiv sX hX V (Int.ofNat n) ((cechDeRhamComplex sX V).mkH (Int.ofNat n) y hfy) =
      H_dR_equiv sX hX U (Int.ofNat n) ((cechDeRhamComplex sX U).mkH (Int.ofNat n) x hx) := by
  subst hy
  have h1 := LinearEquiv.congr_fun (H_dR_equiv_comp_coverIso sX hX U V (Int.ofNat n))
    ((cechDeRhamComplex sX U).mkH (Int.ofNat n) x hx)
  refine Eq.trans ?_ h1
  simp only [LinearEquiv.trans_apply]
  congr 1
  exact (KChainMap.mapH_mkH (refinementMap sX U V ρ hρ) (Int.ofNat n) x hx).symm.trans
    (LinearMap.congr_fun (refinementMap_mapH_eq_coverIso sX U V ρ hρ (Int.ofNat n))
      ((cechDeRhamComplex sX U).mkH (Int.ofNat n) x hx))

private lemma pullback_comp_mkH_dR_eq {L : Type} [CommRing L] {X Y Z : Scheme.{0}}
    (hXsep : X.IsSeparated) (hYsep : Y.IsSeparated) (hZsep : Z.IsSeparated)
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
    {sZ : Z ⟶ Spec (CommRingCat.of L)}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f ≫ sY = sX) (hg : g ≫ sZ = sY)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hZ : Nonempty (FinAffineCover Z))
    (U : FinAffineCover X) (V : FinAffineCover Z)
    (ρ : Fin U.m → Fin V.m) (hρ : ∀ i, U.open_ i ≤ (f ≫ g) ⁻¹ᵁ V.open_ (ρ i))
    (n : ℕ) (x : (cechDeRhamBicomplex sZ V).totObj n)
    (hx : (cechDeRhamBicomplex sZ V).totD n x = 0)
    (hfx : (cechDeRhamBicomplex sX U).totD n
      ((pullbackChainMap (show (f ≫ g) ≫ sZ = sX by rw [Category.assoc, hg, hf]) U V ρ hρ).f
        (Int.ofNat n) x) = 0) :
    @H_dR_pullback L _ X Y hXsep hYsep sX sY f hf hX hY (Int.ofNat n)
        (applyPullback hYsep hZsep hg hY hZ (Int.ofNat n)
          (H_dR_equiv sZ hZ V (Int.ofNat n) ((cechDeRhamComplex sZ V).mkH (Int.ofNat n) x hx))) =
      H_dR_equiv sX hX U (Int.ofNat n) ((cechDeRhamComplex sX U).mkH (Int.ofNat n)
        ((pullbackChainMap (show (f ≫ g) ≫ sZ = sX by rw [Category.assoc, hg, hf]) U V ρ hρ).f
          (Int.ofNat n) x) hfx) := by
  rw [applyPullback_eq]
  have hcomp := (LinearMap.congr_fun
    (@H_dR_pullback_comp L _ X Y Z hXsep hYsep hZsep sX sY sZ f g hf hg hX hY hZ (Int.ofNat n))
    (H_dR_equiv sZ hZ V (Int.ofNat n) ((cechDeRhamComplex sZ V).mkH (Int.ofNat n) x hx))).symm
  rw [LinearMap.comp_apply] at hcomp
  rw [hcomp, @H_dR_pullback_eq_pullbackChainMap L _ X Z hXsep hZsep sX sZ (f ≫ g)
    (show (f ≫ g) ≫ sZ = sX by rw [Category.assoc, hg, hf]) hX hZ U V ρ hρ (Int.ofNat n)]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rfl

private lemma H_dR_cup_mkH_add_totD {L : Type} [CommRing L] {X : Scheme.{0}} [X.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} (hX : Nonempty (FinAffineCover X))
    (U : FinAffineCover X) (m n : ℕ)
    (x : (cechDeRhamBicomplex sX U).totObj m) (hx : (cechDeRhamBicomplex sX U).totD m x = 0)
    (y : (cechDeRhamBicomplex sX U).totObj (n + 1))
    (hy : (cechDeRhamBicomplex sX U).totD (n + 1) y = 0)
    (z : (cechDeRhamBicomplex sX U).totObj (m + (n + 1)))
    (hz : (cechDeRhamBicomplex sX U).totD (m + (n + 1)) z = 0)
    (b : (cechDeRhamBicomplex sX U).totObj (m + n))
    (hrel : cechCup sX U m (n + 1) x y + (cechDeRhamBicomplex sX U).totD (m + n) b = z) :
    H_dR_cup sX hX m (n + 1)
        (H_dR_equiv sX hX U (Int.ofNat m) ((cechDeRhamComplex sX U).mkH (Int.ofNat m) x hx))
        (H_dR_equiv sX hX U (Int.ofNat (n + 1)) ((cechDeRhamComplex sX U).mkH (Int.ofNat (n + 1)) y hy)) =
      H_dR_equiv sX hX U (Int.ofNat (m + (n + 1)))
        ((cechDeRhamComplex sX U).mkH (Int.ofNat (m + (n + 1))) z hz) := by
  have hcup : (cechDeRhamBicomplex sX U).totD (m + (n + 1)) (cechCup sX U m (n + 1) x y) = 0 := by
    rw [cechCup_totD, hx, hy, map_zero, LinearMap.zero_apply, map_zero, map_zero, smul_zero, add_zero]
  rw [H_dR_cup_eq_cechCupH sX hX U m (n + 1)]
  simp only [LinearEquiv.symm_apply_apply]
  congr 1
  rw [cechCupH_mkH]
  exact mkH_eq_of_add_totD (C := cechDeRhamBicomplex sX U) (n := m + n) hcup hz b hrel

private lemma H_dR_equiv_refinement_mkH4 {L : Type} [CommRing L] {X : Scheme.{0}} [X.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} (hX : Nonempty (FinAffineCover X))
    (U V : FinAffineCover X) (ρ : Fin V.m → Fin U.m) (hρ : ∀ i, V.open_ i ≤ U.open_ (ρ i))
    (x : (cechDeRhamBicomplex sX U).totObj 4)
    (hx : (cechDeRhamBicomplex sX U).totD 4 x = 0)
    (y : (cechDeRhamBicomplex sX V).totObj 4)
    (hy : y = (refinementMap sX U V ρ hρ).f (Int.ofNat 4) x)
    (hfy : (cechDeRhamBicomplex sX V).totD 4 y = 0) :
    H_dR_equiv sX hX V 4 ((cechDeRhamComplex sX V).mkH 4 y hfy) =
      H_dR_equiv sX hX U 4 ((cechDeRhamComplex sX U).mkH 4 x hx) :=
  H_dR_equiv_refinement_mkH hX U V ρ hρ 4 x hx y hy hfy

private lemma H_dR_equiv_refinement_mkH7 {L : Type} [CommRing L] {X : Scheme.{0}} [X.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} (hX : Nonempty (FinAffineCover X))
    (U V : FinAffineCover X) (ρ : Fin V.m → Fin U.m) (hρ : ∀ i, V.open_ i ≤ U.open_ (ρ i))
    (x : (cechDeRhamBicomplex sX U).totObj 7)
    (hx : (cechDeRhamBicomplex sX U).totD 7 x = 0)
    (y : (cechDeRhamBicomplex sX V).totObj 7)
    (hy : y = (refinementMap sX U V ρ hρ).f (Int.ofNat 7) x)
    (hfy : (cechDeRhamBicomplex sX V).totD 7 y = 0) :
    H_dR_equiv sX hX V 7 ((cechDeRhamComplex sX V).mkH 7 y hfy) =
      H_dR_equiv sX hX U 7 ((cechDeRhamComplex sX U).mkH 7 x hx) :=
  H_dR_equiv_refinement_mkH hX U V ρ hρ 7 x hx y hy hfy

private lemma omegaR_class_eq_mkH_dR_three {L : Type} [Field L] {H P4 : MvPolynomial (Fin 4) L}
    (hH : H.IsHomogeneous 6) (hP4 : P4.IsHomogeneous 4)
    (h6 : IsUnit (6 : L)) (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H)) :
    omegaR_class hH hP4 h6 hSmooth =
      mkH_dR_three (sTH hH) (cov16 hH h6 hSmooth) ⟨cov16 hH h6 hSmooth⟩
        (omegaR_cochain hH hP4 h6 hSmooth) (omegaR_cochain_closed hH hP4 h6 hSmooth) := rfl

private lemma pullback_comp_mkH_dR_three {L : Type} [Field L] {X Y Z : Scheme.{0}}
    (hXsep : X.IsSeparated) (hYsep : Y.IsSeparated) (hZsep : Z.IsSeparated)
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
    {sZ : Z ⟶ Spec (CommRingCat.of L)}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f ≫ sY = sX) (hg : g ≫ sZ = sY)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hZ : Nonempty (FinAffineCover Z))
    (U : FinAffineCover X) (V V' : FinAffineCover Z) (hV : V = V')
    (ρ : Fin U.m → Fin V'.m) (hρ : ∀ i, U.open_ i ≤ (f ≫ g) ⁻¹ᵁ V'.open_ (ρ i))
    (x : (cechDeRhamBicomplex sZ V).totObj 3)
    (hx : (cechDeRhamBicomplex sZ V).totD 3 x = 0)
    (x' : (cechDeRhamBicomplex sZ V').totObj 3)
    (hx' : hV ▸ x = x')
    (w : H_dR sZ hZ 3)
    (hw : w = @mkH_dR_three L _ Z hZsep sZ V hZ x hx)
    (y : (cechDeRhamBicomplex sX U).totObj 3)
    (hy : y = (pullbackChainMap (show (f ≫ g) ≫ sZ = sX by rw [Category.assoc, hg, hf]) U V' ρ hρ).f
      (Int.ofNat 3) x')
    (hfy : (cechDeRhamBicomplex sX U).totD 3 y = 0) :
    @H_dR_pullback L _ X Y hXsep hYsep sX sY f hf hX hY 3
        (applyPullback hYsep hZsep hg hY hZ 3 w) =
      H_dR_equiv sX hX U 3 ((cechDeRhamComplex sX U).mkH 3 y hfy) := by
  subst hV; subst hx'; subst hw; subst hy
  rw [applyPullback_eq]
  have hcomp := (LinearMap.congr_fun
    (@H_dR_pullback_comp L _ X Y Z hXsep hYsep hZsep sX sY sZ f g hf hg hX hY hZ 3)
    (@mkH_dR_three L _ Z hZsep sZ V hZ x hx)).symm
  rw [LinearMap.comp_apply] at hcomp
  rw [hcomp, @H_dR_pullback_eq_pullbackChainMap L _ X Z hXsep hZsep sX sZ (f ≫ g)
    (show (f ≫ g) ≫ sZ = sX by rw [Category.assoc, hg, hf]) hX hZ U V ρ hρ 3]
  change H_dR_equiv sX hX U 3 ((pullbackChainMap _ U V ρ hρ).mapH 3
      ((H_dR_equiv sZ hZ V 3).symm (H_dR_equiv sZ hZ V 3 ((cechDeRhamComplex sZ V).mkH 3 x hx)))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

private lemma H_dR_cup_mkH_add_totD_4_3 {L : Type} [CommRing L] {X : Scheme.{0}} [X.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} (hX : Nonempty (FinAffineCover X))
    (U : FinAffineCover X)
    (x : (cechDeRhamBicomplex sX U).totObj 4) (hx : (cechDeRhamBicomplex sX U).totD 4 x = 0)
    (y : (cechDeRhamBicomplex sX U).totObj 3) (hy : (cechDeRhamBicomplex sX U).totD 3 y = 0)
    (z : (cechDeRhamBicomplex sX U).totObj 7) (hz : (cechDeRhamBicomplex sX U).totD 7 z = 0)
    (b : (cechDeRhamBicomplex sX U).totObj 6)
    (hrel : cechCup sX U 4 3 x y + (cechDeRhamBicomplex sX U).totD 6 b = z) :
    H_dR_cup sX hX 4 3
        (H_dR_equiv sX hX U 4 ((cechDeRhamComplex sX U).mkH 4 x hx))
        (H_dR_equiv sX hX U 3 ((cechDeRhamComplex sX U).mkH 3 y hy)) =
      H_dR_equiv sX hX U 7 ((cechDeRhamComplex sX U).mkH 7 z hz) :=
  H_dR_cup_mkH_add_totD hX U 4 2 x hx y hy z hz b hrel

private lemma gysin80_closed : (cechDeRhamBicomplex sU1xTK cov80).totD 4 gysin80 = 0 :=
  KChainMap_totD_apply_zero (refinementMap sU1xTK cov20 cov80 ρ80_20 hρ80_20) 4
    gysinDataU1xTK.cocycle gysinDataU1xTK.cocycle_closed

private lemma gysinClassM'_eq_gysin80 :
    H_dR_support_to_H_dR (rfl : WM'_open.ι ≫ sU1xTK = sWM') ⟨cov24⟩ ⟨covWM'⟩ 4 gysinClassM' =
      H_dR_equiv sU1xTK ⟨cov24⟩ cov80 4
        ((cechDeRhamComplex sU1xTK cov80).mkH 4 gysin80 gysin80_closed) := by
  have h1 : H_dR_support_to_H_dR (rfl : WM'_open.ι ≫ sU1xTK = sWM') ⟨cov24⟩ ⟨covWM'⟩ 4 gysinClassM' =
      H_dR_equiv sU1xTK ⟨cov24⟩ cov20 4
        ((cechDeRhamComplex sU1xTK cov20).mkH 4 gysinDataU1xTK.cocycle gysinDataU1xTK.cocycle_closed) :=
    gysinClassM'_to_H_dR
  have h2 := H_dR_equiv_refinement_mkH4 ⟨cov24⟩ cov20 cov80 ρ80_20 hρ80_20
    gysinDataU1xTK.cocycle gysinDataU1xTK.cocycle_closed gysin80 rfl gysin80_closed
  exact h1.trans h2.symm

private lemma omega80_closed : (cechDeRhamBicomplex sU1xTK cov80).totD 3 omega80 = 0 :=
  KChainMap_totD_apply_zero (pullbackChainMap π₂TH_comp_sTH cov80 cov16_TK ρ80_16 hρ80_16) 3
    (omegaR_cochain genericH_isHomogeneous P4_test_isHomogeneous isUnit_six_cup genericH_smooth)
    (omegaR_cochain_closed genericH_isHomogeneous P4_test_isHomogeneous isUnit_six_cup genericH_smooth)

private lemma pullback_omegaR_eq_omega80 :
    H_dR_pullback prodDataU1xTK.h₂ ⟨cov24⟩ hTK_cov 3 omegaR_TK =
      H_dR_equiv sU1xTK ⟨cov24⟩ cov80 3
        ((cechDeRhamComplex sU1xTK cov80).mkH 3 omega80 omega80_closed) := by
  rw [omegaR_TK_eq]
  have hV : cov16 genericH_isHomogeneous isUnit_six_cup genericH_smooth = cov16_TK := rfl
  exact pullback_comp_mkH_dR_three inferInstance inferInstance _
    prodDataU1xTK.h₂ idTK_to_TH_comp ⟨cov24⟩ hTK_cov
    ⟨cov16 genericH_isHomogeneous isUnit_six_cup genericH_smooth⟩
    cov80 (cov16 genericH_isHomogeneous isUnit_six_cup genericH_smooth) cov16_TK hV
    ρ80_16 hρ80_16
    (omegaR_cochain genericH_isHomogeneous P4_test_isHomogeneous isUnit_six_cup genericH_smooth)
    (omegaR_cochain_closed genericH_isHomogeneous P4_test_isHomogeneous isUnit_six_cup genericH_smooth)
    (omegaR_cochain genericH_isHomogeneous P4_test_isHomogeneous isUnit_six_cup genericH_smooth) rfl
    (omegaR_class genericH_isHomogeneous P4_test_isHomogeneous isUnit_six_cup genericH_smooth)
    (omegaR_class_eq_mkH_dR_three genericH_isHomogeneous P4_test_isHomogeneous isUnit_six_cup genericH_smooth)
    omega80 rfl omega80_closed

/-- **Main Cup Pairing Theorem:**
In `H^7_{dR}(U₁ ×_K T_K / K)`, the cup product of the local complete-intersection Gysin class
`[M']` with `π₂^* [ω_R]` equals the cohomology class of `bridge6Cocycle`. -/
theorem gysinClassM'_cup_omegaR_eq_bridge6Cocycle :
    H_dR_cup sU1xTK ⟨cov24⟩ 4 3
        (H_dR_support_to_H_dR (rfl : WM'_open.ι ≫ sU1xTK = sWM') ⟨cov24⟩ ⟨covWM'⟩ 4 gysinClassM')
        (H_dR_pullback prodDataU1xTK.h₂ ⟨cov24⟩ hTK_cov 3 omegaR_TK) =
      H_dR_equiv sU1xTK ⟨cov24⟩ cov24 7
        ((cechDeRhamComplex sU1xTK cov24).mkH 7 bridge6Cocycle bridge6Cocycle_closed) := by
  have hlam20_closed : (cechDeRhamBicomplex sU1xTK cov20).totD 7 lambda3Cocycle = 0 := by
    have hd_ref : (cechDeRhamBicomplex sU1xTK cov20).totD 7
        ((refinementMap sU1xTK cov24 cov20 ρ20 hρ20).f 7 bridge6Cocycle) = 0 :=
      KChainMap_totD_apply_zero (refinementMap sU1xTK cov24 cov20 ρ20 hρ20) 7
        bridge6Cocycle bridge6Cocycle_closed
    have hd2 : (cechDeRhamBicomplex sU1xTK cov20).totD 7
        ((cechDeRhamBicomplex sU1xTK cov20).totD 6 mu2Cochain) = 0 :=
      LinearMap.congr_fun ((cechDeRhamBicomplex sU1xTK cov20).totD_comp_totD 6) mu2Cochain
    rw [bridge6Cocycle_restrict_cov20, map_add, hd2, add_zero] at hd_ref
    exact hd_ref
  have hlam80_closed : (cechDeRhamBicomplex sU1xTK cov80).totD 7
      ((refinementMap sU1xTK cov20 cov80 ρ80_20 hρ80_20).f (Int.ofNat 7) lambda3Cocycle) = 0 :=
    KChainMap_totD_apply_zero (refinementMap sU1xTK cov20 cov80 ρ80_20 hρ80_20) 7
      lambda3Cocycle hlam20_closed
  have hstep1 :
      H_dR_cup sU1xTK ⟨cov24⟩ 4 3
          (H_dR_support_to_H_dR (rfl : WM'_open.ι ≫ sU1xTK = sWM') ⟨cov24⟩ ⟨covWM'⟩ 4 gysinClassM')
          (H_dR_pullback prodDataU1xTK.h₂ ⟨cov24⟩ hTK_cov 3 omegaR_TK) =
        H_dR_equiv sU1xTK ⟨cov24⟩ cov80 7
          ((cechDeRhamComplex sU1xTK cov80).mkH 7
            ((refinementMap sU1xTK cov20 cov80 ρ80_20 hρ80_20).f (Int.ofNat 7) lambda3Cocycle) hlam80_closed) := by
    rw [gysinClassM'_eq_gysin80, pullback_omegaR_eq_omega80]
    exact H_dR_cup_mkH_add_totD_4_3 ⟨cov24⟩ cov80 gysin80 gysin80_closed omega80 omega80_closed
      ((refinementMap sU1xTK cov20 cov80 ρ80_20 hρ80_20).f (Int.ofNat 7) lambda3Cocycle) hlam80_closed
      beta80 cechCup_gysin80_omega80_add_totD_beta80
  have hstep2 :
      H_dR_equiv sU1xTK ⟨cov24⟩ cov80 7
          ((cechDeRhamComplex sU1xTK cov80).mkH 7
            ((refinementMap sU1xTK cov20 cov80 ρ80_20 hρ80_20).f (Int.ofNat 7) lambda3Cocycle) hlam80_closed) =
        H_dR_equiv sU1xTK ⟨cov24⟩ cov20 7
          ((cechDeRhamComplex sU1xTK cov20).mkH 7 lambda3Cocycle hlam20_closed) :=
    H_dR_equiv_refinement_mkH7 ⟨cov24⟩ cov20 cov80 ρ80_20 hρ80_20 lambda3Cocycle hlam20_closed _ rfl hlam80_closed
  have hstep3 :
      H_dR_equiv sU1xTK ⟨cov24⟩ cov20 7
          ((cechDeRhamComplex sU1xTK cov20).mkH 7 lambda3Cocycle hlam20_closed) =
        H_dR_equiv sU1xTK ⟨cov24⟩ cov24 7
          ((cechDeRhamComplex sU1xTK cov24).mkH 7 bridge6Cocycle bridge6Cocycle_closed) := by
    have href20_closed : (cechDeRhamBicomplex sU1xTK cov20).totD 7
        ((refinementMap sU1xTK cov24 cov20 ρ20 hρ20).f (Int.ofNat 7) bridge6Cocycle) = 0 :=
      KChainMap_totD_apply_zero (refinementMap sU1xTK cov24 cov20 ρ20 hρ20) 7
        bridge6Cocycle bridge6Cocycle_closed
    have hlam_eq :
        (cechDeRhamComplex sU1xTK cov20).mkH 7 lambda3Cocycle hlam20_closed =
          (cechDeRhamComplex sU1xTK cov20).mkH 7
            ((refinementMap sU1xTK cov24 cov20 ρ20 hρ20).f (Int.ofNat 7) bridge6Cocycle) href20_closed :=
      mkH_eq_of_add_totD (C := cechDeRhamBicomplex sU1xTK cov20) (n := 6)
        hlam20_closed href20_closed mu2Cochain bridge6Cocycle_restrict_cov20.symm
    rw [hlam_eq]
    exact H_dR_equiv_refinement_mkH7 ⟨cov24⟩ cov24 cov20 ρ20 hρ20
      bridge6Cocycle bridge6Cocycle_closed _ rfl href20_closed
  exact hstep1.trans (hstep2.trans hstep3)

end GysinCupTheorem

end FptGysinBindCup

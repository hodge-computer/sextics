import HodgeComputer.Constructions.EllipticPoints.Cone
import HodgeComputer.Constructions.EllipticPoints.ExteriorDiff
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Homogeneous functions to first order on a projective chart

A gradient evaluated at x gives both a formula for the Kähler differential
and an Euler identity. Keeping the two together makes the cancellation
for the derivative of an overlap form independent of the coordinate frame.
-/

noncomputable section
namespace EllipticPoints.Projective
open MvPolynomial Interior

abbrev Index := Fin 6

variable {A : Type} [CommRing A] [Algebra ℂ A] (x : Index → A)

def numerator : P := MvPolynomial.X 0 ^ 3 * MvPolynomial.X 3 ^ 3

theorem numerator_homogeneous : numerator.IsHomogeneous 6 :=
  (isHomogeneous_X_pow 0 3).mul (isHomogeneous_X_pow 3 3)

def grad (p : P) (i : Index) : A := aeval x (pderiv i p)

theorem euler (p : P) {n : ℕ} (hp : p.IsHomogeneous n) :
    ∑ i, x i * grad x p i = (n : A) * aeval x p := by
  have h := congrArg (aeval x) hp.sum_X_mul_pderiv
  simpa only [map_sum, map_mul, aeval_X, map_natCast, nsmul_eq_mul, grad] using h

theorem chain (p : P) : dx (aeval x p) = ∑ i, grad x p i • dx (x i) := by
  unfold grad
  induction p using MvPolynomial.induction_on with
  | C a => simp [Derivation.map_algebraMap]
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, pderiv_X, map_add,
      add_smul, Finset.sum_add_distrib, hp]
    simp [Pi.single_apply, mul_smul, Finset.smul_sum, smul_comm (x j), apply_ite (aeval x)]

/-- First-order data for a homogeneous function on a cone. -/
structure Jet (v : A) where
  weight : ℤ
  slope : Index → A
  differential : dx v = ∑ i, slope i • dx (x i)
  euler : ∑ i, x i * slope i = (weight : A) * v

namespace Jet

def polynomial (p : P) {n : ℕ} (hp : p.IsHomogeneous n) : Jet x (aeval x p) where
  weight := n
  slope := grad x p
  differential := chain x p
  euler := by rw [Int.cast_natCast]; exact Projective.euler x p hp

variable {x} {v w : A}

def mul (u : Jet x v) (z : Jet x w) : Jet x (v*w) where
  weight := u.weight + z.weight
  slope i := v * z.slope i + w * u.slope i
  differential := by
    rw [Derivation.leibniz, z.differential, u.differential]
    simp only [Finset.smul_sum, add_smul, mul_smul, Finset.sum_add_distrib]
  euler := by
    simp only [mul_add, Finset.sum_add_distrib, mul_left_comm (x _) v, mul_left_comm (x _) w,
      ← Finset.mul_sum, z.euler, u.euler, Int.cast_add]
    ring

def inv (u : Jet x v) (h : v*w = 1) : Jet x w where
  weight := -u.weight
  slope i := -(w^2 * u.slope i)
  differential := by
    have he := congrArg (dx (A := A)) h
    rw [Derivation.leibniz, Derivation.map_one_eq_zero] at he
    have hc := congrArg (w • ·) he
    rw [smul_add, smul_smul, mul_comm w v, h, one_smul, smul_smul, ← pow_two, smul_zero,
      u.differential] at hc
    replace hc := eq_neg_of_add_eq_zero_left hc
    simpa only [neg_smul, mul_smul, Finset.sum_neg_distrib, Finset.smul_sum] using hc
  euler := by
    simp only [mul_neg, mul_left_comm (x _) (w^2), Finset.sum_neg_distrib,
      ← Finset.mul_sum, u.euler, Int.cast_neg]
    calc
      _ = -((u.weight : A) * w * (v*w)) := by ring
      _ = _ := by rw [h]; ring

def sub {w' : ℤ} (u : Jet x v) (z : Jet x w) (hu : u.weight = w') (hz : z.weight = w') :
    Jet x (v-w) where
  weight := w'
  slope i := u.slope i - z.slope i
  differential := by rw [map_sub, u.differential, z.differential]; simp [sub_smul]
  euler := by simp only [mul_sub, Finset.sum_sub_distrib, u.euler, z.euler, hu, hz]

end Jet

/-- The normal component appearing on the gradient open Fᵢ ≠ 0, with a = 1/Fᵢ. -/
def factor (i : Index) (a : A) : A :=
  grad x numerator i * a - aeval x numerator * grad x (pderiv i F) i * (a*a)

/-- Coefficient of the overlap term on two gradient opens. -/
def pair (a b : A) : A := aeval x numerator * a * b

def inverseJet {i : Index} {a : A} (ha : grad x F i * a = 1) : Jet x a :=
  (Jet.polynomial x (pderiv i F) (homogeneous.pderiv (i := i))).inv ha

def vertexJet {i : Index} {a : A} (ha : grad x F i * a = 1) :
    Jet x (factor x i a * a) :=
  let au := inverseJet x ha
  let u := Jet.polynomial x numerator numerator_homogeneous
  let z := Jet.polynomial x (pderiv i numerator) (numerator_homogeneous.pderiv (i := i))
  let g := Jet.polynomial x (pderiv i (pderiv i F))
    ((homogeneous.pderiv (i := i)).pderiv (i := i))
  ((z.mul au).sub (w' := 0) ((u.mul g).mul (au.mul au)) (by rfl) (by rfl)).mul au

def pairJet {i j : Index} {a b : A} (ha : grad x F i * a = 1) (hb : grad x F j * b = 1) :
    Jet x (pair x a b) :=
  ((Jet.polynomial x numerator numerator_homogeneous).mul (inverseJet x ha)).mul (inverseJet x hb)

theorem pairJet_weight {i j : Index} {a b : A} (ha : grad x F i * a = 1)
    (hb : grad x F j * b = 1) : (pairJet x ha hb).weight = -4 := by rfl

theorem pairJet_slope {i j : Index} {a b : A} (ha : grad x F i * a = 1)
    (hb : grad x F j * b = 1) (k : Index) :
    (pairJet x ha hb).slope k =
      aeval x numerator * a * -(b^2 * grad x (pderiv j F) k) +
        b * (aeval x numerator * -(a^2 * grad x (pderiv i F) k) +
          a * grad x numerator k) := rfl

end EllipticPoints.Projective

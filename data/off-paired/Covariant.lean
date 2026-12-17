import Proposal.Substitution
import HodgeComputer.Constructions.ResidueTransport.MovingMap

/-!
# A rational map from the quartic, including its first variation

Write F, A, B, C, r for the Taylor coefficients of the quartic at
the variable point. A rational covariant gives a map to the Jacobian
without choosing a branch point. Both the syzygy and its first
variation are identities in these coefficients.
Prepared with OpenAI Codex and Lean Beam.
-/

noncomputable section
namespace OffPaired.Quartic

open Weierstrass

variable {K : Type} [Field K]

def quad (F A B C r : K) := 12*r*F - 3*C*A + B^2

def cub (F A B C r : K) := B^3 + 27/2*(r*A^2+C^2*F) - 36*r*B*F - 9/2*C*B*A

def quadDot (B C r f a b : K) := 12*r*f - 3*C*a + 2*B*b

def cubDot (F A B C r f a b : K) :=
  3*B^2*b + 27/2*(2*r*A*a+C^2*f) - 36*r*(b*F+B*f) - 9/2*C*(b*A+B*a)

def cov (F A B : K) := 3*A^2/F - 8*B

def slope (F A B C : K) := 12*A*B/F - 3*A^3/F^2 - 24*C

def covDot (F A f a b : K) := 6*A*a/F - 3*A^2*f/F^2 - 8*b

def slopeDot (F A B f a b : K) :=
  12*(a*B+A*b)/F - (12*A*B*f+9*A^2*a)/F^2 + 6*A^3*f/F^3

variable [CharZero K] {F A B C r f a b W j : K}

theorem syzygy (hF : F ≠ 0) (A B C r : K) :
    (cov F A B)^3 - 48*quad F A B C r*cov F A B + 128*cub F A B C r =
      3*F*(slope F A B C)^2 := by
  unfold cov quad cub slope
  field_simp
  ring

theorem variation (hF : F ≠ 0) (A B C r f a b : K) :
    (3*(cov F A B)^2 - 48*quad F A B C r)*covDot F A f a b -
      48*quadDot B C r f a b*cov F A B + 128*cubDot F A B C r f a b =
      3*f*(slope F A B C)^2 + 6*F*slope F A B C*slopeDot F A B f a b := by
  unfold cov quad covDot quadDot cubDot slope slopeDot
  field_simp
  ring

theorem slope_ne (hF : F ≠ 0) (hn : 4*A*B*F-A^3-8*C*F^2 ≠ 0) : slope F A B C ≠ 0 := by
  rw [show slope F A B C = 3*(4*A*B*F-A^3-8*C*F^2)/F^2 by unfold slope; field_simp; ring]
  exact div_ne_zero (mul_ne_zero (by norm_num) hn) (pow_ne_zero _ hF)

omit [CharZero K] in
theorem differential (d : Diff K) (hF : F ≠ 0) (dF : d F = A)
    (dA : d A = 2*B) (dB : d B = 3*C) :
    d (cov F A B) = slope F A B C := by
  simp [cov,slope,Derivation.leibniz_div,Derivation.leibniz,Derivation.leibniz_pow,
    dnum _ 3,dnum _ 8,dF,dA,dB]
  field_simp
  ring

omit [CharZero K] in
theorem differential_jet (d : Diff K) (hF : F ≠ 0) (dF : d F = A)
    (dA : d A = 2*B) (df : d f = a) (da : d a = 2*b) (db : d b = 0) :
    d (covDot F A f a b) = slopeDot F A B f a b := by
  simp [covDot,slopeDot,Derivation.leibniz_div,Derivation.leibniz,Derivation.leibniz_pow,
    dnum _ 3,dnum _ 6,dnum _ 8,dF,dA,df,da,db]
  field_simp
  ring

theorem fixed (d : Diff K) (dF : d F = A) (dA : d A = 2*B) (dB : d B = 3*C)
    (dC : d C = 4*r) (dr : d r = 0) :
    d (quad F A B C r) = 0 ∧ d (cub F A B C r) = 0 := by
  simp [quad,cub,Derivation.leibniz_div,Derivation.leibniz,Derivation.leibniz_pow,
    dnum _ 2,dnum _ 3,dnum _ 9,dnum _ 12,dnum _ 27,dnum _ 36,dF,dA,dB,dC,dr]
  constructor <;> ring

/-- Rescale the quartic covariants to the integral cubic used above. -/
theorem moving (d : Diff K) {x v t u I R M N g : K}
    (hW : W ≠ 0) (hj : j ≠ 0) (hv : v ≠ 0)
    (dj : d j = 0) (dx : d x = v) (dt : d t = u) (dI : d I = 0) (dR : d R = 0)
    (sy : x^3 - 48*I*x + 128*R = 3*W^2*v^2)
    (sy' : (3*x^2 - 48*I)*t - 48*M*x + 128*N = 3*(2*g)*v^2 + 6*W^2*v*u) :
    ∃ ξ η z : K, η ≠ 0 ∧ η^2 = cubic (j^2) I R ξ ∧ d ξ = η/(3*j*W) ∧
      linear (j^2) M N ξ / (2*η^2*W) = g/W^3 + d z := by
  let ξ := 3*j^2*x
  let η := 9*j^3*W*v
  let ξ' := 3*j^2*t
  let η' := 9*j^3*(v*g/W + W*u)
  have hη : η ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hj)) hW) hv
  have hξ : d ξ = 3*j^2*v := by
    simp [ξ,Derivation.leibniz,Derivation.leibniz_pow,dnum _ 3,dj,dx]
  have hξ' : d ξ' = 3*j^2*u := by
    simp [ξ',Derivation.leibniz,Derivation.leibniz_pow,dnum _ 3,dj,dt]
  have curve : η^2 = ξ^3 + (-432*(j^2)^2*I)*ξ + 3456*(j^2)^3*R := by
    unfold η ξ; linear_combination -27*j^6*sy
  have jet : 2*η*η' = (3*ξ^2+-432*(j^2)^2*I)*ξ' +
      (-432*(j^2)^2*M)*ξ + 3456*(j^2)^3*N := by
    unfold η η' ξ ξ'
    field_simp
    linear_combination -27*sy'
  have hdiff : d ξ / (2*η) = 1/(6*j)/W := by
    rw [hξ]; unfold η; field_simp; norm_num
  have hjet : W^2*(2*η*d ξ'-2*d ξ*η') = -4*η^2*(1/(6*j))*(g/W) := by
    rw [hξ,hξ']; unfold η η'; field_simp; ring
  have h₁ : d (-432*(j^2)^2*I) = 0 := by
    simp [Derivation.leibniz,Derivation.leibniz_pow,dnum _ 432,dj,dI]
  have h₂ : d (3456*(j^2)^3*R) = 0 := by
    simp [Derivation.leibniz,Derivation.leibniz_pow,dnum _ 3456,dj,dR]
  have hm := CycleMovingMap.moving_weierstrass_jet d _ _ _ _ _ _ _ _ _ _ _
    hW hη curve h₁ h₂ hdiff jet hjet
  refine ⟨ξ,η,6*j*(ξ'/(2*η)),hη,?_,?_,?_⟩
  · rw [cubic,linear,← add_assoc]; exact curve
  · rw [hξ]; unfold η; field_simp; norm_num
  · rw [Derivation.leibniz,Derivation.leibniz,dnum _ 6,dj]
    simp only [smul_eq_mul,mul_zero,add_zero,linear]
    field_simp at hm ⊢
    linear_combination -hm


/-- The moving-map formula in terms of Taylor coefficients at U.
The perturbation changes F by 2g and has degree at most two in U. -/
theorem transport (d : Diff K) {g : K}
    (hW : W ≠ 0) (hj : j ≠ 0) (hw : W^2 = F)
    (hn : 4*A*B*F-A^3-8*C*F^2 ≠ 0)
    (dj : d j = 0) (dF : d F = A) (dA : d A = 2*B)
    (dB : d B = 3*C) (dC : d C = 4*r) (dr : d r = 0)
    (df : d (2*g) = a) (da : d a = 2*b) (db : d b = 0) :
    ∃ ξ η z : K, η ≠ 0 ∧ η^2 = cubic (j^2) (quad F A B C r) (cub F A B C r) ξ ∧
      d ξ = η/(3*j*W) ∧
      linear (j^2) (quadDot B C r (2*g) a b) (cubDot F A B C r (2*g) a b) ξ /
        (2*η^2*W) = g/W^3 + d z := by
  have hF : F ≠ 0 := hw.symm.trans_ne (pow_ne_zero _ hW)
  obtain ⟨dI,dR⟩ := fixed d dF dA dB dC dr
  refine moving d hW hj (slope_ne hF hn) dj (differential d hF dF dA dB)
    (differential_jet d hF dF dA df da db) dI dR ?_ ?_
  · rw [hw]; exact syzygy hF _ _ _ _
  · rw [hw]; exact variation hF _ _ _ _ _ _ _


end OffPaired.Quartic

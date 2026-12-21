import HodgeComputer.Constructions.DoubleOctic.Tower
import Proposal.KleinBranch
import Proposal.KleinCross
import Proposal.KleinChart

/-!
# Branch equation for the Klein chart

Identify the cleared expressions in the determinant proof with
the base polynomials used in the twisted divergence equation.
The evaluation method follows the first Klein pencil of fqlx.
Prepared with OpenAI Codex.
-/

namespace KleinMatch

open KleinAngular KleinMinor KleinRadial KleinDiscriminant KleinBranchValue
open PolynomialEncoding.SignedExpressions KleinRadix DoubleOctic.Tower

noncomputable section

variable {K : Type*} [Field K] [CharZero K] (p : ℕ → K)

omit [CharZero K] in
theorem affine : tail (chart p) =
    base (ringEval p L) (ringEval p W) (ringEval p u) (ringEval p v) := by
  funext i
  fin_cases i <;> simp [tail, chart, KleinPencilJac.pencil, first, data, base,
    L, W, u, v, eval_sub, eval_mul, ringEval]

omit [CharZero K] in
theorem parameter : chart p 1 = ringEval p y / ringEval p x := by
  change (ringEval p U + ringEval p V) / (-(2 * (ringEval p a + ringEval p b))) = _
  simp only [x, y, eval_add, eval_neg, ringEval, Nat.cast_ofNat]

omit [CharZero K] in
theorem pairing : ringEval p u + 4 * ringEval p v = 56 * ringEval p Q := by
  simp [u, v, eval_sub, eval_mul, ringEval]
  ring

omit [CharZero K] in
theorem d_eval : ringEval p D = dc (ringEval p y) (ringEval p v) (ringEval p W) := by
  simp [D, dc, eval_add, eval_sub, eval_pow, ringEval]

omit [CharZero K] in
theorem p_eval : ringEval p polyP =
    pc (ringEval p x) (ringEval p y) (ringEval p u) (ringEval p v) (ringEval p L) (ringEval p W) := by
  simp [polyP, pc, eval_add, eval_sub, eval_pow, ringEval]

omit [CharZero K] in
theorem e_eval : ringEval p polyE =
    ec (ringEval p x) (ringEval p y) (ringEval p u) (ringEval p v) (ringEval p L) (ringEval p W) := by
  simp [polyE, ec, bc, d_eval, kc, ac, cc, eval_sub, eval_mul, eval_pow, ringEval]

omit [CharZero K] in
theorem quintic_eval : ringEval p KleinCross.polyB =
    KleinBranch.quintic (ringEval p x * ringEval p y) (ringEval p y ^ 2)
      (ringEval p u) (ringEval p v) (ringEval p L) (ringEval p W) := by
  simp only [KleinCross.polyB, KleinCross.quintic, KleinBranch.quintic, eval_add, eval_sub,
    eval_pow, ringEval, Nat.cast_ofNat]

variable (hh : p 0 ^ 3 + p 0 ^ 2 - 2 * p 0 - 1 = 0) (hu : p 1 ≠ 0)
  (hl : ringEval p x ≠ 0)

include hh hu in
omit [CharZero K] in
theorem rank_formula : ringEval p x ^ 2 - ringEval p u ^ 2 = 4 * ringEval p L ^ 2 := by
  simp only [x, u, L, eval_neg, eval_mul, eval_sub, ringEval, Nat.cast_ofNat]
  linear_combination 16 * rank p hh hu

include hh hu in
omit [CharZero K] in
theorem mixed : ringEval p KleinCross.polyB =
    112 * (7*ringEval p polyP*ringEval p KleinCross.mark + 4*14^3*
      (ringEval p KleinEnergy.omegaF * ringEval p KleinCross.omegaK -
        ringEval p F * ringEval p KleinCross.twice)) := by
  have h := KleinCross.identity p hh hu
  rw [KleinCross.residue, eval_sub] at h
  simpa only [eval_mul, eval_add, eval_sub, eval_pow, ringEval, Nat.cast_ofNat] using
    sub_eq_zero.mp h

include hh hu hl in
theorem branch : KleinBranch.H (chart p 1) 8⁻¹ (tail (chart p)) =
    ringEval p D / 32 * (ringEval p polyP ^ 2 + ringEval p polyE) := by
  rw [parameter, affine, h_base _ _ _ (rank_formula p hh hu) hl, d_eval, p_eval, e_eval]

include hh hu hl in
theorem source : KleinBranch.G (chart p 1) 8⁻¹ (tail (chart p)) =
    ringEval p D * (56*ringEval p Q) * ringEval p KleinCross.polyB / 2 := by
  rw [parameter, affine, g_base _ _ _ (rank_formula p hh hu) hl, pairing, d_eval, quintic_eval]

include hh hu in
omit [CharZero K] in
theorem derivative (d : Fin 6 → Derivation ℤ K K)
    (hd : ∀ j i, ringEval p (inc j i) = d j (p i))
    (hj : (jac d (chart p)).det ≠ 0) :
    ringEval p KleinEnergy.omegaF *
        DoubleOctic.Pullback.coords d (jac d (chart p))⁻¹ 0
          (ringEval p Q * ringEval p KleinCross.mark) =
      ringEval p Q * ringEval p KleinCross.omegaK := by
  have h := KleinNormal.fixed p hh hu d hd Q (by decide +kernel) (by decide +kernel)
  rw [← KleinNormal.normal p hh hu d hd hj, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    h, mul_zero, add_zero, KleinCross.omegaK, KleinTangent.diff_eval _ _ _ (KleinRadial.acts p d hd)]

end
end KleinMatch

/-!
## First-order comparison on the normal line

The coefficients retain the scaling of the angular forms. For the
normal derivative of the numerator, only the product with Ω(F) is
needed. No division by a new polynomial is introduced.
-/

namespace KleinExpansion

open KleinRadix KleinAngular KleinEnergy KleinCross KleinRadial KleinDiscriminant
  KleinMatch PolynomialEncoding.SignedExpressions

noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def remJ (s d p : K) := d / 32 * ((256*14^3)^2 * s - 2*(256*14^3)*p)

def remA (r d q k n a : K) :=
  d / 32 * q * ((256*14^3)^2 * k - 2*1101463552*n) + 2*r*a

theorem first_order (s d p e q k w m n a b : K)
    (he : 7 * ((256 * 14 ^ 3 * s - p)^2 + e) = 1024 * 14 ^ 6 * w ^ 2)
    (hb : b = 112 * (7*p*k + 4*14^3*(w*m - s*n)))
    (ha : w*a = q*m) :
    q*k*remJ s d p + 2 * (d*(56*q)*b/2 - d/32*(p^2+e)*a) =
      s * remA (remJ s d p) d q k n a := by
  rw [hb, remA, remJ]
  linear_combination -(d*a/112) * he - 68841472*d*w * ha

variable (p : ℕ → K) (hh : p 0 ^ 3 + p 0 ^ 2 - 2 * p 0 - 1 = 0) (hu : p 1 ≠ 0)
  (hl : ringEval p x ≠ 0) (d : Fin 6 → Derivation ℤ K K)
  (hd : ∀ j i, ringEval p (KleinMinor.inc j i) = d j (p i))

include hh hu hl hd in
theorem determinant_eq (hc : ringEval p c ≠ 0) :
    (jac d (chart p)).det ^ 2 =
      KleinBranch.H (chart p 1) 8⁻¹ (DoubleOctic.Tower.tail (chart p)) +
        chart p 0 * remJ (chart p 0) (ringEval p D) (ringEval p polyP) := by
  rw [KleinDiscriminant.square p d hh hu hd hc hl, branch p hh hu hl, remJ,
    show chart p 0 = ringEval p F from rfl]
  ring

include hh hu hl hd in
theorem source_eq (hj : (jac d (chart p)).det ≠ 0)
    (A : K) (ha : A = ringEval p Q * ringEval p mark) :
    let r := remJ (chart p 0) (ringEval p D) (ringEval p polyP)
    let a := DoubleOctic.Pullback.coords d (jac d (chart p))⁻¹ 0 A
    let f := DoubleOctic.Tower.tail (chart p)
    A * r + 2 * (KleinBranch.G (chart p 1) 8⁻¹ f - KleinBranch.H (chart p 1) 8⁻¹ f * a) =
      chart p 0 * remA r (ringEval p D) (ringEval p Q) (ringEval p mark) (ringEval p twice) a := by
  dsimp only
  rw [ha, branch p hh hu hl, source p hh hu hl]
  exact first_order _ _ _ _ _ _ _ _ _ _ _ (KleinRadial.energy p hh hu) (mixed p hh hu)
    (derivative p hh hu d hd hj)

end
end KleinExpansion

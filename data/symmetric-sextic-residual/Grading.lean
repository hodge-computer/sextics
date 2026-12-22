import Proposal.Section
import Proposal.NormBound

/-! Check the grading directly on the trilinear circuit. The denominator
contains factors from monicization, frame pivots and the content of the
resultant. Their total degree is removed before Taylor recovery. -/
noncomputable section
namespace SymmetricSexticResidual.Slope
open MvPolynomial Lean.Grind.CommRing PolynomialEncoding.SignedExpressions

private inductive Grade where
  | zero
  | hom (d : ℕ)
  | unknown
  deriving DecidableEq

private def Grade.ok (p : Poly6) : Grade → Prop
  | .zero => p = 0
  | .hom n => p.IsHomogeneous n
  | .unknown => True

private def plus : Grade → Grade → Grade
  | .zero, b => b
  | a, .zero => a
  | .hom m, .hom n => if m = n then .hom n else .unknown
  | _, _ => .unknown

private def times : Grade → Grade → Grade
  | .zero, _ | _, .zero => .zero
  | .hom m, .hom n => .hom (m+n)
  | _, _ => .unknown

private def power (g : Grade) (n : ℕ) : Grade :=
  if n = 0 then .hom 0 else match g with
    | .zero => .zero
    | .hom m => .hom (m*n)
    | .unknown => .unknown

private lemma ok_add {p q : Poly6} {g h : Grade} (a : Grade.ok p g) (b : Grade.ok q h) :
    Grade.ok (p+q) (plus g h) := by
  cases g <;> cases h <;> simp_all [Grade.ok,plus]
  rename_i m n
  by_cases e : m = n
  · subst m; simpa [Grade.ok] using a.add b
  · simp [e]

private lemma ok_neg {p : Poly6} {g : Grade} (a : Grade.ok p g) : Grade.ok (-p) g := by
  cases g <;> simp_all [Grade.ok]
  exact a.neg

private lemma ok_mul {p q : Poly6} {g h : Grade} (a : Grade.ok p g) (b : Grade.ok q h) :
    Grade.ok (p*q) (times g h) := by
  cases g <;> cases h <;> simp_all [Grade.ok,times]
  exact a.mul b

private lemma ok_pow {p : Poly6} {g : Grade} (a : Grade.ok p g) (n : ℕ) :
    Grade.ok (p^n) (power g n) := by
  by_cases hn : n = 0
  · simp [power,hn,Grade.ok,isHomogeneous_one]
  cases g <;> simp_all [Grade.ok,power,zero_pow]
  exact a.pow _

private def grade : Expr → Grade
  | .num n => if n = 0 then .zero else .hom 0
  | .intCast _ | .natCast _ => .hom 0
  | .var j => .hom (if j < 4 then 2 else 6)
  | .add p q | .sub p q => plus (grade p) (grade q)
  | .mul p q => times (grade p) (grade q)
  | .neg p => grade p
  | .pow p n => power (grade p) n

private lemma args_hom (i : ℕ) : (args i).IsHomogeneous (if i < 4 then 2 else 6) := by
  have h (j k l : Fin 6) : ((X j-X k)*(X j-X l)*(X k-X l) : Poly6).IsHomogeneous 3 :=
    (((isHomogeneous_X ℂ j).sub (isHomogeneous_X ℂ k)).mul
      ((isHomogeneous_X ℂ j).sub (isHomogeneous_X ℂ l))).mul
      ((isHomogeneous_X ℂ k).sub (isHomogeneous_X ℂ l))
  have e (j k l : Fin 6) : ((X j+X k+X l : Poly6)^2).IsHomogeneous 2 :=
    (((isHomogeneous_X ℂ j).add (isHomogeneous_X ℂ k)).add (isHomogeneous_X ℂ l)).pow 2
  unfold args
  split
  · exact e 0 1 2
  · exact QX_isHomogeneous
  · exact e 3 4 5
  · exact QY_isHomogeneous
  · exact ((h 0 1 2).pow 2).neg
  · exact (h 3 4 5).pow 2
  · exact isHomogeneous_zero _ _ _

private lemma grade_sound (e : Expr) : Grade.ok (ringEval args e) (grade e) := by
  have hi (n : ℤ) : (n : Poly6).IsHomogeneous 0 := by
    simpa using isHomogeneous_C (Fin 6) (n : ℂ)
  induction e with
  | num n =>
    by_cases h : n = 0
    · simp [ringEval,grade,h,Grade.ok]
    · simpa [ringEval,grade,h,Grade.ok] using hi n
  | intCast n => exact hi n
  | natCast n => simpa [ringEval,grade,Grade.ok] using hi n
  | var i => exact args_hom i
  | add _ _ a b => exact ok_add a b
  | sub _ _ a b => rw [ringEval,sub_eq_add_neg]; exact ok_add a (ok_neg b)
  | neg _ a => exact ok_neg a
  | mul _ _ a b => exact ok_mul a b
  | pow _ n a => exact ok_pow a n

section
attribute [local instance] instAddExpr_proposal instSubExpr_proposal instMulExpr_proposal
  instPowExprNat_proposal
local instance : Neg Expr := ⟨.neg⟩
local instance (n : ℕ) : OfNat Expr n := ⟨.num n⟩

/-- The remaining boundary factor after extracting L^52. -/
def residual : Expr :=
  let s : Expr := .var 0
  let q : Expr := .var 1
  let t : Expr := .var 2
  let w : Expr := .var 3
  let n : Expr := .var 4
  let d : Expr := .var 5
  let a := -28*(s-3*q)^3
  let b := -28*(t-3*w)^3
  let content := w^18*s^3*(5*s-9*q)^12*(5*t-9*w)^6
  d^11*leading^2*n^12*(n-d)^5*(a*d+b*n)^3*content

theorem residual_eq {R : Type*} [CommRing R] (z : ℕ → R) :
    ringEval z factors.2 = ringEval z leading^52 * z 5^34 * ringEval z residual := by
  have e (x y a b c L : R) :
      x^45*L^54*y*a*b*c = L^52*x^34*(x^11*L^2*y*a*b*c) := by ring
  have h (x : Expr) (m : ℕ) : ringEval z (x^m) = ringEval z x ^ m := rfl
  simp only [factors,residual,leading,ringEval,h]
  exact e ..
end

private theorem grades : grade circuit.1 = .hom 4776 ∧
    grade factors.1.2 = .hom 2976 ∧ grade leading = .hom 18 ∧ grade residual = .hom 318 := by
  decide +kernel

/-- After cancelling the frame norm and 52 copies of L and 34 of d, only the degree-318
boundary factor remains. Its divisibility suffices for Taylor recovery. -/
theorem boundary_reduction :
    ∃ n : Poly6, n.IsHomogeneous 660 ∧
      ringEval args circuit.1 = ringEval args factors.1.2 * ringEval args leading^52 * args 5^34 * n ∧
      (ringEval args residual).IsHomogeneous 318 ∧
      (ringEval args residual ∣ n → n = ringEval args residual * P) := by
  have ha := grade_sound circuit.1
  have hb := grade_sound factors.1.2
  have hl := grade_sound leading
  have hc := grade_sound residual
  rw [grades.1] at ha
  rw [grades.2.1] at hb
  rw [grades.2.2.1] at hl
  rw [grades.2.2.2] at hc
  simp only [Grade.ok] at ha hb hc hl
  let z : ℕ → Poly6 := fun i => if i = 5 then 0 else args i
  have hn : ringEval z leading ≠ 0 := by
    let y : ℕ → ℤ := fun i => if i = 5 then 0 else sample i
    have h : ringEval y leading ≠ 0 := by decide +kernel
    intro hz
    have he : eval base (ringEval z leading) = ((ringEval y leading : ℤ) : ℂ) := by
      have hx (i : ℕ) : eval base (z i) = (y i : ℂ) := by
        by_cases hi : i = 5 <;> simp [z,y,hi,base_args]
      clear hz h
      generalize leading = e
      induction e <;> simp_all [ringEval]
    rw [hz,map_zero] at he
    exact h (by exact_mod_cast he.symm)
  obtain ⟨m,hm⟩ := joint_exact args hn
  have hd : (args 5).IsHomogeneous 6 := by simpa using args_hom 5
  have hn := ResidueCalculus.component_mul_homogeneous ((hb.mul (hl.pow 52)).mul (hd.pow 34)) 660 m
  rw [← hm,homogeneousComponent_eq_self ha] at hn
  refine ⟨_,homogeneousComponent_isHomogeneous _ _,hn,hc,?_⟩
  rintro ⟨q,hq⟩
  have ht := ResidueCalculus.component_mul_homogeneous hc 342 q
  rw [← hq,homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous _ _)] at ht
  have he : ringEval args circuit.1 =
      ringEval args circuit.2 * homogeneousComponent 342 q := by
    rw [hn,ht,show ringEval args circuit.2 =
      ringEval args factors.1.2 * ringEval args factors.2 from rfl,residual_eq]
    simp only [mul_assoc]
  rw [section_eq _ (homogeneousComponent_isHomogeneous _ _) he]
  exact ht

end SymmetricSexticResidual.Slope

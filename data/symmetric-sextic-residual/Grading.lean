import Proposal.Section
import Proposal.Primitive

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

private theorem grades : grade circuit.1 = .hom 4776 ∧
    grade factors.1.2 = .hom 2976 ∧ grade factors.2 = .hom 1458 := by
  decide +kernel

/-- After cancelling the frame norm, only the scalar boundary factor
of degree 1458 remains. Its divisibility suffices for Taylor recovery. -/
theorem boundary_reduction :
    ∃ n : Poly6, n.IsHomogeneous 1800 ∧
      ringEval args circuit.1 = ringEval args factors.1.2 * n ∧
      (ringEval args factors.2).IsHomogeneous 1458 ∧
      (ringEval args factors.2 ∣ n → n = ringEval args factors.2 * P) := by
  have ha := grade_sound circuit.1
  have hb := grade_sound factors.1.2
  have hc := grade_sound factors.2
  rw [grades.1] at ha
  rw [grades.2.1] at hb
  rw [grades.2.2] at hc
  simp only [Grade.ok] at ha hb hc
  obtain ⟨m,hm⟩ := factors_exact args
  have hn := ResidueCalculus.component_mul_homogeneous hb 1800 m
  rw [← hm,homogeneousComponent_eq_self ha] at hn
  refine ⟨_,homogeneousComponent_isHomogeneous _ _,hn,hc,?_⟩
  rintro ⟨q,hq⟩
  have ht := ResidueCalculus.component_mul_homogeneous hc 342 q
  rw [← hq,homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous _ _)] at ht
  have he : ringEval args circuit.1 =
      ringEval args circuit.2 * homogeneousComponent 342 q := by
    rw [hn,ht,show ringEval args circuit.2 =
      ringEval args factors.1.2 * ringEval args factors.2 from rfl,mul_assoc]
  rw [section_eq _ (homogeneousComponent_isHomogeneous _ _) he]
  exact ht

end SymmetricSexticResidual.Slope

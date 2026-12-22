import Proposal.Exceptional
import Proposal.NormBound

/-! The integral norm in the three base and two slope variables.
Removing any scalar factor nonzero along a moving ray preserves vanishing. -/

noncomputable section
namespace SymmetricSexticResidual.Slope
open SheetCalculus K5Field PolynomialEncoding.SignedExpressions

section
open MvPolynomial
def chartVars : ℕ → MvPolynomial (Fin 5) ℤ := chart (X 0) (X 1) (X 2) (X 3) (X 4)

private def testPoint : Fin 5 → ℤ := ![2,3,5,7,11]
private def testArgs : ℕ → ℤ := chart 2 3 5 7 11

private lemma test_chart (e : Lean.Grind.CommRing.Expr) :
    eval testPoint (ringEval chartVars e) = ringEval testArgs e := by
  have h (i : ℕ) : eval testPoint (chartVars i) = testArgs i := by
    unfold chartVars testArgs chart
    split <;> simp [testPoint]
  induction e <;> simp_all [ringEval]

private theorem test_frame :
    ringEval testArgs leading ≠ 0 ∧ ringEval testArgs factors.1.2 ≠ 0 := by
  decide +kernel

theorem chart_exact : ringEval chartVars leading ≠ 0 ∧ ringEval chartVars factors.1.2 ≠ 0 ∧
    ringEval chartVars factors.1.2 * ringEval chartVars leading^52 * chartVars 5^34 ∣ ringEval chartVars circuit.1 := by
  have hn (e : Lean.Grind.CommRing.Expr) (he : ringEval testArgs e ≠ 0) : ringEval chartVars e ≠ 0 :=
    fun h => he (by rw [← test_chart,h,map_zero])
  have h := hn _ test_frame.1
  have h0 : ringEval (fun i => if i = 5 then 0 else chartVars i) leading ≠ 0 := by
    let y : ℕ → ℤ := fun i => if i = 5 then 0 else testArgs i
    have hy : ringEval y leading ≠ 0 := by decide +kernel
    have he (e : Lean.Grind.CommRing.Expr) :
        eval testPoint (ringEval (fun i => if i = 5 then 0 else chartVars i) e) = ringEval y e := by
      have hx (i : ℕ) :
          eval testPoint (if i = 5 then 0 else chartVars i) = y i := by
        by_cases hi : i = 5
        · simp [hi,y]
        · simpa only [hi,ite_false,y,ringEval] using test_chart (.var i)
      induction e <;> simp_all [ringEval]
    exact fun hz => hy (by rw [← he,hz,map_zero])
  exact ⟨h,hn _ test_frame.2,joint_exact chartVars h0⟩

end

theorem plug_chart {R : Type*} [CommRing R] (s q t n d : R) (e : Lean.Grind.CommRing.Expr) :
    plug s q t n d (ringEval chartVars e) = ringEval (chart s q t n d) e := by
  rw [chartVars,map_chart]
  simp only [plug_var,Matrix.cons_val]

theorem conicValue_ne (p : MvPolynomial (Fin 5) ℤ)
    (h : p ∣ ringEval chartVars circuit.1) : toK5 (conicValue p) ≠ 0 := by
  obtain ⟨q,hq⟩ := h
  intro hp
  apply raw_ne
  rw [raw,← plug_chart,hq,map_mul,map_mul]
  rw [conicValue] at hp
  rw [hp,zero_mul]

def Vanishes (L : Type*) [Field L] [Algebra K5 L] (p : MvPolynomial (Fin 5) ℤ) : Prop :=
  ∀ a b U V : L, (∀ j, E_fn j SL QL TL a b U V = 0) →
    U ≠ 0 → V ≠ 0 → V ≠ 1 → (M_abSQ SL QL TL a b U V).det ≠ 0 →
    ∀ n d : L, d ≠ 0 → d*V = n*U+(d-n) → plug SL QL TL n d p = 0

variable {L : Type*} [Field L] [Algebra K5 L] {p q : MvPolynomial (Fin 5) ℤ}
attribute [local instance] instSubExpr_proposal instPowExprNat_proposal

theorem cancel_leading (h : q = ringEval chartVars leading^52*p) (hz : Vanishes L q) :
    Vanishes L p := by
  intro a b U V he hu hv hv1 hm n d hd hnd
  have ht := hz a b U V he hu hv hv1 hm n d hd hnd
  rw [h,map_mul,map_pow,plug_chart] at ht
  apply (mul_eq_zero.mp ht).resolve_left
  apply pow_ne_zero
  have hs (z : ℕ → L) (x y : Lean.Grind.CommRing.Expr) :
      ringEval z (x-y) = ringEval z x-ringEval z y := rfl
  have hw (z : ℕ → L) (x : Lean.Grind.CommRing.Expr) (m : ℕ) :
      ringEval z (x^m) = ringEval z x ^ m := rfl
  simp only [leading,ringEval,hs,hw,chart,Nat.cast_ofNat,Int.cast_ofNat]
  exact lead_ne a b U V n d he hu hv1 hd hnd

theorem cancel_boundary (h : q = ringEval chartVars factors.2*p) (hz : Vanishes L q) :
    Vanishes L p := by
  intro a b U V he hu hv hv1 hm n d hd hnd
  have ht := hz a b U V he hu hv hv1 hm n d hd hnd
  rw [h,map_mul,plug_chart] at ht
  exact (mul_eq_zero.mp ht).resolve_left (boundary_ne a b U V n d he hu hv1 hd hnd)

end SymmetricSexticResidual.Slope

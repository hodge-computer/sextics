import Proposal.GeometricWeightedHorizontal
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.Kaehler.Polynomial

/-! # The homogeneous face identity for double-pole residues -/

noncomputable section

namespace CycleQ2WeightedHorizontal

open MvPolynomial KaehlerDifferential HodgeComputer.CechDeRham

variable {k A I : Type} [CommRing k] [CommRing A] [Algebra k A] [Fintype I]

/-- Euler's identity and the conormal equation together kill the alternating
sum of the homogeneous edges over a fixed list of complementary indices. -/
theorem polynomial_conormal_sum (w : I → ℕ) {d : ℕ}
    (φ : MvPolynomial I k →ₐ[k] A) (f : MvPolynomial I k)
    (hw : f.IsWeightedHomogeneous w d) (hf : φ f = 0) (l : List I) :
    ∑ i, φ (pderiv i f) • chartForm k w (fun j => φ (X j)) i l = 0 := by
  classical
  let v := fun i => D k A (φ (X i))
  let a := fun i => (w i : A) * φ (X i)
  let b := fun i => φ (pderiv i f)
  have hd : ∑ i, b i • v i = 0 := by
    have e := (mvPolynomialBasis k I).sum_repr (D k _ f)
    simpa only [mvPolynomialBasis_repr_apply, mvPolynomialBasis_apply, map_sum,
      kaehlerMap_smul, kaehlerMap_D, hf, map_zero] using congrArg (kaehlerMap φ) e
  have he : ∑ i, b i * a i = 0 := by
    have e := congrArg φ hw.sum_weight_X_mul_pderiv
    simpa [b, a, hf, mul_comm, mul_left_comm, mul_assoc] using e
  apply Subtype.ext
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero]
  change ∑ i, b i • (a i • wedge v l - ExteriorAlgebra.ι A (v i) * horizontal a v l) = 0
  simp only [smul_sub, smul_smul, Finset.sum_sub_distrib, ← Finset.sum_smul, he, zero_smul,
    ← smul_mul_assoc, ← map_smul, ← Finset.sum_mul, ← map_sum, hd, map_zero, zero_mul, sub_zero]

omit [Fintype I] in
/-- Swapping adjacent entries of the three-index Euler contraction negates the edge form. -/
theorem edge_swap (k : Type*) [CommRing k] [Algebra k A] (w : I → ℕ) (x : I → A) (i j m : I) :
    chartForm k w x i [j,m] = -chartForm k w x j [i,m] ∧
    chartForm k w x i [j,m] = -chartForm k w x i [m,j] := by
  let v := fun a => ExteriorAlgebra.ι A (D k A (x a))
  have swap (a b : I) : v a * v b = -(v b * v a) :=
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap ..)
  have e (a b c : I) : (chartForm k w x a [b,c]).val =
      ((w a : A) * x a) • (v b * v c) - ((w b : A) * x b) • (v a * v c) +
      ((w c : A) * x c) • (v a * v b) := by
    simp [chartForm, horizontal, wedge, v, mul_sub]
    abel
  constructor <;> apply Subtype.ext <;> simp only [NegMemClass.coe_neg, e]
  · rw [swap i j, smul_neg]
    abel
  · rw [swap j m, smul_neg]
    abel

omit [Fintype I] in
/-- Repeating either of the two complementary indices makes the corresponding
homogeneous edge identically zero. -/
theorem chartForm_repeat (k : Type*) [CommRing k] [Algebra k A]
    (w : I → ℕ) (x : I → A) (i j : I) :
    chartForm k w x i [i,j] = 0 ∧ chartForm k w x j [i,j] = 0 := by
  constructor <;> apply Subtype.ext <;>
    simp only [chartForm, horizontal, wedge, mul_one, mul_zero, sub_zero,
      mul_sub, mul_smul_comm, ExteriorAlgebra.ι_sq_zero, smul_zero, ZeroMemClass.coe_zero]
  · abel
  · have swap := ExteriorAlgebra.ι_add_mul_swap (R := A) (D k A (x i)) (D k A (x j))
    rw [eq_neg_of_add_eq_zero_left swap, smul_neg]
    abel

/-- The homogeneous-coordinate triangle relation with all three inverse
normal factors, valid on every chart of the triple overlap. -/
theorem polynomial_triangle {d : ℕ} (w : I → ℕ) (e : Fin 5 ≃ I)
    (φ : MvPolynomial I k →ₐ[k] A) (f p : MvPolynomial I k)
    (hw : f.IsWeightedHomogeneous w d) (hf : φ f = 0) (u₀ u₁ u₂ : A)
    (h₀ : u₀ * φ (pderiv (e 0) f) = 1) (h₁ : u₁ * φ (pderiv (e 1) f) = 1)
    (h₂ : u₂ * φ (pderiv (e 2) f) = 1) :
    let H := fun i => chartForm k w (fun j => φ (X j)) (e i) [e 3,e 4]
    (φ p * u₁ * u₂) • H 0 + (φ p * u₀ * u₂) • H 1 + (φ p * u₀ * u₁) • H 2 = 0 := by
  let H := fun i => chartForm k w (fun j => φ (X j)) i [e 3,e 4]
  let b := fun i => φ (pderiv i f)
  have hs : ∑ i : Fin 5, b (e i) • H (e i) = 0 :=
    (e.sum_comp (fun i => b i • H i)).trans (polynomial_conormal_sum w φ f hw hf _)
  have hr := chartForm_repeat k w (fun j => φ (X j)) (e 3) (e 4)
  change H (e 3) = 0 ∧ H (e 4) = 0 at hr
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    Fin.reduceSucc, hr.1, hr.2, smul_zero] at hs
  have h := congrArg (fun q => (φ p * u₀ * u₁ * u₂) • q) hs
  simp only [smul_add, smul_smul, smul_zero] at h
  have simplify (t y z : A) (ht : z * y = 1) : t * z * y = t := by rw [mul_assoc,ht,mul_one]
  have r₀ : φ p * u₀ * u₁ * u₂ * b (e 0) = φ p * u₁ * u₂ := by
    rw [show φ p * u₀ * u₁ * u₂ = φ p * u₁ * u₂ * u₀ by ring]
    exact simplify _ _ _ h₀
  have r₁ : φ p * u₀ * u₁ * u₂ * b (e 1) = φ p * u₀ * u₂ := by
    rw [mul_right_comm (φ p * u₀) u₁ u₂]
    exact simplify _ _ _ h₁
  rw [r₀,r₁,simplify _ _ _ h₂,← add_assoc] at h
  exact h

/-- On the PR's coordinate chart `x₀ = 1`, omitting the `x₁` normal
gives its ordered spatial volume `dx₂ ∧ dx₃ ∧ dw`. -/
theorem first_chart_normal (y z t s : A) :
    chartForm k ![1,1,1,1,2] ![1,y,z,t,s] 0 [2,3,4] =
      exteriorPower.ιMulti A 3 (D k A ∘ ![z,t,s]) := by
  apply Subtype.ext
  change horizontal _ _ _ = ExteriorAlgebra.ιMulti A 3 _
  simp [horizontal, wedge, ExteriorAlgebra.ιMulti_apply, Function.comp_def, Matrix.vecTail]

end CycleQ2WeightedHorizontal

#print axioms CycleQ2WeightedHorizontal.polynomial_triangle

#print axioms CycleQ2WeightedHorizontal.first_chart_normal

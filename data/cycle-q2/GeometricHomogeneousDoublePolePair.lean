import Proposal.GeometricWeightedHorizontal
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! # Differential identities on a weighted homogeneous hypersurface -/
noncomputable section
namespace CycleQ2HomogeneousDoublePolePair
open HodgeComputer.CechDeRham KaehlerDifferential MvPolynomial
open CycleQ2WeightedHorizontal (horizontal wedge)

universe u
variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
variable {I : Type*} (w : I → ℕ) (x : I → A)

private abbrev dxA (a : A) := ExteriorAlgebra.ι A (D k A a)

private theorem d_smul (a : A) (v : DeRhamAlg k A) :
    deRhamTotalDiff k A (a • v) = dxA (k := k) a * v + a • deRhamTotalDiff k A v := by
  simp only [Algebra.smul_def, deRhamTotalDiff_mul, deRhamTotalDiff_algebraMap,
    AlgHom.commutes]

private theorem wedge_closed (l : List I) :
    deRhamTotalDiff k A (wedge (A := A) (fun i => D k A (x i)) l) = 0 := by
  induction l with
  | nil => rw [wedge, ← (algebraMap A (DeRhamAlg k A)).map_one, deRhamTotalDiff_algebraMap,
      Derivation.map_one_eq_zero, map_zero]
  | cons i l h => rw [wedge, deRhamTotalDiff_mul, deRhamTotalDiff_ι_D, h, mul_zero, zero_mul, zero_add]

/-- The exterior derivative of an Euler contraction is the sum of the retained
weights times the ordered coordinate volume. -/
theorem d_horizontal (l : List I) :
    deRhamTotalDiff k A (horizontal (fun i => (w i : A) * x i) (fun i => D k A (x i)) l) =
      ((l.map w).sum : A) • wedge (A := A) (fun i => D k A (x i)) l := by
  induction l with
  | nil => simp [horizontal]
  | cons i l h =>
    rw [horizontal, map_sub, d_smul, wedge_closed, smul_zero, add_zero, deRhamTotalDiff_mul,
      deRhamTotalDiff_ι_D, deRhamParity_ι, h, zero_mul, zero_add, neg_mul, sub_neg_eq_add]
    simp only [dxA, Derivation.leibniz, Derivation.map_natCast, smul_zero, add_zero, map_smul,
      smul_mul_assoc, mul_smul_comm, List.map_cons, List.sum_cons, Nat.cast_add, add_smul, wedge]

variable {J : Type u} [Fintype J] (ord : Fin 5 ≃ J) (φ : MvPolynomial J k →ₐ[k] A)

private abbrev xAt (j : Fin 5) := φ (X (ord j))
private abbrev dx (j : Fin 5) := dxA (k := k) (xAt ord φ j)
private abbrev coeff (w : J → ℕ) (i : Fin 5) := (w (ord i) : A) * xAt ord φ i
private abbrev v3 := wedge (A := A) (fun j => D k A (xAt ord φ j)) [2,3,4]
private abbrev h3 (w : J → ℕ) :=
  horizontal (coeff ord φ w) (fun j => D k A (xAt ord φ j)) [2,3,4]
private abbrev h4 (w : J → ℕ) (i : Fin 5) :=
  horizontal (coeff ord φ w) (fun j => D k A (xAt ord φ j)) [i,2,3,4]

private lemma swap (a b : A) (v : DeRhamAlg k A) :
    ExteriorAlgebra.ι A (D k A a) * (ExteriorAlgebra.ι A (D k A b) * v) =
      -(ExteriorAlgebra.ι A (D k A b) * (ExteriorAlgebra.ι A (D k A a) * v)) := by
  rw [← mul_assoc, ← mul_assoc, ← neg_mul]
  exact congrArg (· * v) (eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap ..))

private lemma square (a : A) (v : DeRhamAlg k A) :
    ExteriorAlgebra.ι A (D k A a) * (ExteriorAlgebra.ι A (D k A a) * v) = 0 := by rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]

variable (w' : J → ℕ)
omit [Fintype J] in
private theorem h3_left (i : Fin 5) (hi : i = 2 ∨ i = 3 ∨ i = 4) :
    dx ord φ i * h3 ord φ w' = coeff ord φ w' i • v3 ord φ := by
  rcases hi with rfl | rfl | rfl <;>
    simp only [dx, dxA, h3, v3, horizontal, wedge, mul_zero, sub_zero, mul_sub, mul_smul_comm,
      square, swap (xAt ord φ 4) (xAt ord φ 2), swap (xAt ord φ 4) (xAt ord φ 3),
      swap (xAt ord φ 3) (xAt ord φ 2), mul_neg, neg_neg, neg_zero, smul_neg, smul_zero,
      sub_zero, zero_sub]

private def rightH : KaehlerDifferential k A →ₗ[A] DeRhamAlg k A where
  toFun t := ExteriorAlgebra.ι A t * h3 ord φ w'
  map_add' x y := by rw [map_add, add_mul]
  map_smul' a x := by rw [map_smul, smul_mul_assoc]; rfl

private theorem poly_diff (p : MvPolynomial J k) :
    (∑ j, φ (pderiv (ord j) p) • D k A (xAt ord φ j)) = D k A (φ p) := by
  have h := (KaehlerDifferential.mvPolynomialBasis k J).sum_repr (D k _ p)
  refine (ord.sum_comp (fun j => φ (pderiv j p) • D k A (φ (X j)))).trans ?_
  simpa only [KaehlerDifferential.mvPolynomialBasis_repr_apply,
    KaehlerDifferential.mvPolynomialBasis_apply, map_sum, kaehlerMap_smul,
    kaehlerMap_D, xAt] using congrArg (kaehlerMap φ) h

private theorem euler (p : MvPolynomial J k) {d : ℕ} (hp : p.IsWeightedHomogeneous w' d) :
    (∑ j, φ (pderiv (ord j) p) * coeff ord φ w' j) = d * φ p := by
  refine (ord.sum_comp (fun j => φ (pderiv j p) * ((w' j : A) * φ (X j)))).trans ?_
  have h := congrArg φ hp.sum_weight_X_mul_pderiv
  simpa [coeff, xAt, mul_assoc, mul_comm, mul_left_comm, nsmul_eq_mul] using h

/-- Wedge the differential of any homogeneous polynomial with the remaining
Euler-contracted two-form. Only the first two partials and the weight survive. -/
theorem homogeneous_wedge (p : MvPolynomial J k) {d : ℕ} (hp : p.IsWeightedHomogeneous w' d) :
    rightH ord φ w' (D k A (φ p)) =
      -(φ (pderiv (ord 0) p) • h4 ord φ w' 0) - φ (pderiv (ord 1) p) • h4 ord φ w' 1 +
        (d * φ p) • v3 ord φ := by
  have h := congrArg (rightH ord φ w') (poly_diff ord φ p)
  simp only [map_sum, map_smul] at h
  have expand (i : Fin 5) : rightH ord φ w' (D k A (xAt ord φ i)) = dx ord φ i * h3 ord φ w' := rfl
  rw [← h, ← euler ord φ w' p hp]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.reduceSucc, add_zero, expand]
  change _ = -(φ (pderiv (ord 0) p) • (coeff ord φ w' 0 • v3 ord φ - dx ord φ 0 * h3 ord φ w')) -
    φ (pderiv (ord 1) p) • (coeff ord φ w' 1 • v3 ord φ - dx ord φ 1 * h3 ord φ w') + _
  simp only [h3_left ord φ w' 2 (Or.inl rfl), h3_left ord φ w' 3 (Or.inr (Or.inl rfl)),
    h3_left ord φ w' 4 (Or.inr (Or.inr rfl)), smul_sub, smul_smul, add_smul]
  abel

private theorem normal_axis (f : MvPolynomial J k) {d : ℕ}
    (hF : f.IsWeightedHomogeneous w' d) (hf : φ f = 0)
    (a : A) (ha : a * φ (pderiv (ord 0) f) = 1) :
    h4 ord φ w' 0 = (-a * φ (pderiv (ord 1) f)) • h4 ord φ w' 1 := by
  have h := homogeneous_wedge ord φ w' f hF
  rw [hf, map_zero, map_zero, mul_zero, zero_smul, add_zero] at h
  have hx : φ (pderiv (ord 0) f) • h4 ord φ w' 0 + φ (pderiv (ord 1) f) • h4 ord φ w' 1 = 0 := by
    rw [← neg_eq_zero]
    simpa [sub_eq_add_neg, add_comm] using h.symm
  have hy := congrArg (a • ·) hx
  simp only [smul_add, smul_smul, ha, one_smul, smul_zero] at hy
  calc
    _ = -((a * φ (pderiv (ord 1) f)) • h4 ord φ w' 1) := eq_neg_of_add_eq_zero_left hy
    _ = _ := by rw [neg_mul]; exact (neg_smul _ _).symm

private theorem wedge_tangent (f g : MvPolynomial J k) {d e : ℕ}
    (hF : f.IsWeightedHomogeneous w' d) (hf : φ f = 0)
    (a : A) (ha : a * φ (pderiv (ord 0) f) = 1) (hg : g.IsWeightedHomogeneous w' e) :
    rightH ord φ w' (D k A (φ g)) =
      (a * φ (pderiv (ord 1) f) * φ (pderiv (ord 0) g) - φ (pderiv (ord 1) g)) • h4 ord φ w' 1 +
      (e * φ g) • v3 ord φ := by
  rw [homogeneous_wedge ord φ w' g hg, normal_axis ord φ w' f hF hf a ha]
  module

private theorem coefficient_pair_identity {N : Type u} [AddCommGroup N] [Module A N]
    (u v a b p p₀ p₁ f₀₀ f₀₁ f₁₁ d m m₀ m₁ : A)
    (ha : a*u=1) (hb : b*v=1) (hm : d+m=m₀+m₁) (H V : N) :
    (p*a) • (-b^2) • ((a*v*f₀₁-f₁₁) • H + (m₁*v) • V) +
      b • (p • (-a^2) • ((a*v*f₀₀-f₀₁) • H + (m₀*u) • V) +
        a • ((a*v*p₀-p₁) • H + (d*p) • V)) +
      (p*a*b) • m • V =
    (b^2*p₁-p*b^3*f₁₁) • (-a*v) • H + (a^2*p₀-p*a^3*f₀₀) • H := by
  let h := -(p*a*b^2)*(a*v*f₀₁-f₁₁) + b*(-p*a^2*(a*v*f₀₀-f₀₁)+a*(a*v*p₀-p₁))
  let v' := -(p*a*b^2)*(m₁*v) + b*(-p*a^2*(m₀*u) + a*(d*p)) + p*a*b*m
  have hh : h = (b^2*p₁-p*b^3*f₁₁)*(-a*v) + (a^2*p₀-p*a^3*f₀₀) := by
    dsimp [h]
    linear_combination (a*b*p₁+a^2*p₀-p*a*b^2*f₁₁-p*a^3*f₀₀-p*a^2*b*f₀₁)*hb
  have hv : v' = 0 := by
    dsimp [v']
    linear_combination (-p*a*b*m₁)*hb + (-p*a*b*m₀)*ha + (p*a*b)*hm
  calc
    _ = h • H + v' • V := by dsimp [h,v']; module
    _ = _ := by rw [hh, hv, zero_smul, add_zero, add_smul, smul_smul]

/-- Homogeneous positive double-pole edge differential on any hypersurface
algebra, with both normal derivatives inverted. -/
theorem polynomial_pair (f p : MvPolynomial J k) {d : ℕ}
    (hF : f.IsWeightedHomogeneous w' d) (hP : p.IsWeightedHomogeneous w' d)
    (hw : w' (ord 0) + w' (ord 1) + w' (ord 2) + w' (ord 3) + w' (ord 4) = d)
    (hf : φ f = 0) (a b : A) (ha : a * φ (pderiv (ord 0) f) = 1)
    (hb : b * φ (pderiv (ord 1) f) = 1) :
    deRhamDiff k A 2 ((φ p * a * b) •
      CycleQ2WeightedHorizontal.chartForm k (w' ∘ ord) (xAt ord φ) 2 [3,4]) =
      (b^2 * φ (pderiv (ord 1) p) - φ p * b^3 * φ (pderiv (ord 1) (pderiv (ord 1) f))) •
        CycleQ2WeightedHorizontal.chartForm k (w' ∘ ord) (xAt ord φ) 0 [2,3,4] +
      (a^2 * φ (pderiv (ord 0) p) - φ p * a^3 * φ (pderiv (ord 0) (pderiv (ord 0) f))) •
        CycleQ2WeightedHorizontal.chartForm k (w' ∘ ord) (xAt ord φ) 1 [2,3,4] := by
  have hw₀ : d-w' (ord 0)+w' (ord 0)=d := by omega
  have hw₁ : d-w' (ord 1)+w' (ord 1)=d := by omega
  have hdeg : d+(w' (ord 2)+(w' (ord 3)+w' (ord 4)))=(d-w' (ord 0))+(d-w' (ord 1)) := by omega
  have hdegA : (d : A) + ((w' (ord 2)+(w' (ord 3)+w' (ord 4)) : ℕ) : A) =
      ((d-w' (ord 0) : ℕ) : A) + ((d-w' (ord 1) : ℕ) : A) := by
    simpa only [Nat.cast_add] using congrArg (fun n : ℕ => (n : A)) hdeg
  apply Subtype.ext
  change deRhamTotalDiff k A ((φ p * a * b) • h3 ord φ w') = _
  rw [d_smul, show deRhamTotalDiff k A (h3 ord φ w') =
      ((w' (ord 2) + (w' (ord 3) + w' (ord 4)) : ℕ) : A) • v3 ord φ by
        simpa only [h3, v3, coeff, Function.comp_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          using d_horizontal (k := k) (w' ∘ ord) (xAt ord φ) [2,3,4]]
  change rightH ord φ w' (D k A (φ p * a * b)) + _ =
      _ • h4 ord φ w' 0 + _ • h4 ord φ w' 1
  rw [Derivation.leibniz, Derivation.leibniz, (D k A).leibniz_of_mul_eq_one ha,
    (D k A).leibniz_of_mul_eq_one hb]
  simp only [map_add, map_smul, wedge_tangent ord φ w' f p hF hf a ha hP,
    wedge_tangent ord φ w' f (pderiv (ord 0) f) hF hf a ha (hF.pderiv hw₀),
    wedge_tangent ord φ w' f (pderiv (ord 1) f) hF hf a ha (hF.pderiv hw₁),
    normal_axis ord φ w' f hF hf a ha, pderiv_comm (ord 1) (ord 0) f]
  exact coefficient_pair_identity _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb hdegA _ _

end CycleQ2HomogeneousDoublePolePair

#print axioms CycleQ2HomogeneousDoublePolePair.d_horizontal
#print axioms CycleQ2HomogeneousDoublePolePair.homogeneous_wedge

#print axioms CycleQ2HomogeneousDoublePolePair.polynomial_pair

import Proposal.ProductDivergence
import HodgeComputer.Constructions.EllipticCompanions.ProductChart
import HodgeComputer.Constructions.ResidueCalculus.HomogeneousField
import HodgeComputer.Constructions.ResidueCalculus.HypersurfaceDomain
import Mathlib.Basic.Complex.Basic

/- Prepared with OpenAI Codex assistance for contributor 1337isnot1337.
See solution.md for the construction, provenance, and prior-work credit. -/

noncomputable section
namespace CrossedPhysicalChart

open MvPolynomial ResidueCalculus
open EllipticCompanions.ProductChart
open scoped BigOperators

abbrev Poly := EllipticCompanions.ProductChart.Poly
abbrev M := EllipticCompanions.ProductChart.M

/-- Permutation placing `(X₀, X₁, X₂, X₃, X₄, X₅)` onto `(t x, t a, t λ, t, t λ r, t λ z)`. -/
def chartPerm : Equiv (Fin 6) (Fin 6) where
  toFun := ![0, 1, 5, 2, 3, 4]
  invFun := ![0, 1, 3, 4, 5, 2]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

abbrev θ : Poly →+* M := EllipticCompanions.ProductChart.θ chartPerm
abbrev θ_injective := EllipticCompanions.ProductChart.θ_injective chartPerm
abbrev θ_C := EllipticCompanions.ProductChart.θ_C chartPerm
abbrev coordinate := EllipticCompanions.ProductChart.coordinate
abbrev coordinate_ne_zero := EllipticCompanions.ProductChart.coordinate_ne_zero
abbrev chartD := EllipticCompanions.ProductChart.chartD
abbrev chartD_coordinate := EllipticCompanions.ProductChart.chartD_coordinate
abbrev baseIndex := EllipticCompanions.ProductChart.baseIndex
abbrev baseRingMap := EllipticCompanions.ProductChart.baseRingMap
abbrev baseRingMap_C := EllipticCompanions.ProductChart.baseRingMap_C
abbrev baseRingMap_X := EllipticCompanions.ProductChart.baseRingMap_X
abbrev baseValue := EllipticCompanions.ProductChart.baseValue
abbrev baseValue_polynomial := EllipticCompanions.ProductChart.baseValue_polynomial
abbrev chartD_baseValue := EllipticCompanions.ProductChart.chartD_baseValue
abbrev chartD_lambda_base := EllipticCompanions.ProductChart.chartD_lambda_base
abbrev baseIndex_ne_lambda := EllipticCompanions.ProductChart.baseIndex_ne_lambda
abbrev baseIndex_ne_radial := EllipticCompanions.ProductChart.baseIndex_ne_radial
abbrev physicalD := EllipticCompanions.ProductChart.physicalD chartPerm
abbrev physicalD_θ := EllipticCompanions.ProductChart.physicalD_θ chartPerm
abbrev physicalVector := EllipticCompanions.ProductChart.physicalVector chartPerm
abbrev physicalVector_directional := EllipticCompanions.ProductChart.physicalVector_directional chartPerm
abbrev physicalVector_divergence := EllipticCompanions.ProductChart.physicalVector_divergence chartPerm

lemma θ_X (i : Fin 6) : θ (X i) =
    ![coordinate 5 * coordinate 0, coordinate 5 * coordinate 1, coordinate 5 * coordinate 4,
      coordinate 5, coordinate 5 * coordinate 4 * coordinate 2,
      coordinate 5 * coordinate 4 * coordinate 3] i := by
  rw [EllipticCompanions.ProductChart.θ_X]
  fin_cases i <;> simp [chartPerm]

end CrossedPhysicalChart
end

/- Exact complex irreducibility of the selected sextic, viewed as a monic
   polynomial in Y0. This concerns the fixed equation, not a deformation. -/
noncomputable section
namespace CrossedGlobalDomain
open Polynomial
abbrev Coeff := MvPolynomial (Fin 5) ℂ

def lower : Polynomial Coeff :=
  C (MvPolynomial.C (5 / 7 : ℂ) * MvPolynomial.X 0 * MvPolynomial.X 1) * X ^ 4 +
  C (MvPolynomial.C (5 / 7 : ℂ) * (MvPolynomial.X 0) ^ 3 * MvPolynomial.X 1) * X ^ 2 +
  C ((MvPolynomial.X 0) ^ 6 + (MvPolynomial.X 1) ^ 6 +
    MvPolynomial.C (5 / 7 : ℂ) * ((MvPolynomial.X 0) ^ 5 * MvPolynomial.X 1 +
      2 * MvPolynomial.X 0 * (MvPolynomial.X 1) ^ 5) +
    ((MvPolynomial.X 3) ^ 6 + (MvPolynomial.X 4) ^ 6 + (MvPolynomial.X 2) ^ 6 +
      MvPolynomial.C (5 / 7 : ℂ) * ((MvPolynomial.X 3) ^ 5 * MvPolynomial.X 4 +
        (MvPolynomial.X 3) ^ 3 * MvPolynomial.X 4 * (MvPolynomial.X 2) ^ 2 +
        MvPolynomial.X 3 * MvPolynomial.X 4 * (MvPolynomial.X 2) ^ 4 +
        2 * MvPolynomial.X 3 * (MvPolynomial.X 4) ^ 5)))
def equation : Polynomial Coeff := X ^ 6 + lower
lemma lower_degree : lower.degree < 6 := by
  unfold lower
  compute_degree; norm_num
lemma equation_monic : equation.Monic := monic_X_pow_add lower_degree

def specialization : Coeff →+* ℂ[X] :=
  MvPolynomial.eval₂Hom C ![0, 0, X - 1, 0, C Complex.I]

lemma equation_specialization : equation.map specialization =
    (X : (ℂ[X])[X]) ^ 6 + C ((X - 1) ^ 6 - 1) := by
  have hi : (Complex.I : ℂ) ^ 6 = -1 := by
    calc Complex.I ^ 6 = (Complex.I ^ 2) ^ 3 := by ring
         _ = -1 := by rw [Complex.I_sq]; norm_num
  have hip : (C Complex.I : ℂ[X]) ^ 6 = -1 := by
    rw [← map_pow, hi]
    simp
  have hipp : (C (C Complex.I) : (ℂ[X])[X]) ^ 6 = -1 := by
    rw [← map_pow, hip]
    simp
  simp [equation, lower, specialization, hipp]
  ring

lemma equation_irreducible : Irreducible equation := by
  apply equation_monic.irreducible_of_irreducible_map specialization
  rw [equation_specialization]
  have he : (X - 1) ^ 6 - 1 = (X ^ 6 - 6 * X ^ 5 + 15 * X ^ 4 - 20 * X ^ 3 + 15 * X ^ 2 - 6 * X : ℂ[X]) := by ring
  rw [he]
  exact ResidueCalculus.irreducible_power_add_constant
    (X ^ 6 - 6 * X ^ 5 + 15 * X ^ 4 - 20 * X ^ 3 + 15 * X ^ 2 - 6 * X : ℂ[X])
    (by simp) (by norm_num) 6 (by decide)

end CrossedGlobalDomain
end

noncomputable section
namespace CrossedPhysicalChart
open MvPolynomial Polynomial ResidueCalculus
open scoped BigOperators

local instance : Algebra ℤ M := Ring.toIntAlgebra _

def ternary {R : Type*} [CommRing R] (k x a y : R) : R :=
  x ^ 6 + a ^ 6 + y ^ 6 + k * (x ^ 5 * a + x ^ 3 * a * y ^ 2 + x * a * y ^ 4 + 2 * x * a ^ 5)
def physicalF : Poly := ternary (MvPolynomial.C (5 / 7 : ℂ)) (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 3) +
  ternary (MvPolynomial.C (5 / 7 : ℂ)) (MvPolynomial.X 4) (MvPolynomial.X 5) (MvPolynomial.X 2)
def physicalA : Poly := MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 * MvPolynomial.X 4

def coefficient : M := algebraMap Poly M (MvPolynomial.C (5 / 7 : ℂ))
lemma baseValue_p : baseValue CrossedProductField.p = ternary coefficient (coordinate 0) (coordinate 1) 1 := by
  change baseValue (algebraMap CrossedProductField.Base CrossedProductField.F
    (MvPolynomial.rename CrossedProductField.firstIndex CrossedFanoElliptic.basePolynomial)) = _
  rw [baseValue_polynomial]
  simp [CrossedFanoElliptic.basePolynomial, EllipticCompanions.ProductSplitting.firstIndex,
    baseRingMap_C, baseRingMap_X, EllipticCompanions.ProductChart.baseIndex,
    ternary, coefficient, map_ofNat]
lemma baseValue_q : baseValue CrossedProductField.q = ternary coefficient (coordinate 2) (coordinate 3) 1 := by
  change baseValue (algebraMap CrossedProductField.Base CrossedProductField.F
    (MvPolynomial.rename CrossedProductField.secondIndex CrossedFanoElliptic.basePolynomial)) = _
  rw [baseValue_polynomial]
  simp [CrossedFanoElliptic.basePolynomial, EllipticCompanions.ProductSplitting.secondIndex,
    baseRingMap_C, baseRingMap_X, EllipticCompanions.ProductChart.baseIndex,
    ternary, coefficient, map_ofNat]
lemma baseValue_source : baseValue CrossedProductField.source = coordinate 0 ^ 4 * coordinate 1 * coordinate 2 := by
  rw [CrossedProductField.source, baseValue_polynomial]
  simp [baseRingMap_X, EllipticCompanions.ProductChart.baseIndex]
lemma θ_F : θ physicalF = coordinate 5 ^ 6 * (baseValue CrossedProductField.p +
    coordinate 4 ^ 6 * baseValue CrossedProductField.q) := by
  simp only [physicalF, ternary, map_add, map_mul, map_pow, map_ofNat, θ_X, θ_C, baseValue_p, baseValue_q]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four]
  simp [coefficient]
  ring
lemma θ_A : θ physicalA = coordinate 5 ^ 6 * coordinate 4 * baseValue CrossedProductField.source := by
  simp [physicalA, baseValue_source, θ_X]
  ring

lemma ternary_homogeneous (k : ℂ) (i j l : Fin 6) :
    (ternary (MvPolynomial.C k) (MvPolynomial.X i) (MvPolynomial.X j) (MvPolynomial.X l)).IsHomogeneous 6 := by
  have h2 : MvPolynomial.C (2 : ℂ) = (2 : Poly) := map_ofNat _ 2
  have hinner : (MvPolynomial.X i ^ 5 * MvPolynomial.X j +
      MvPolynomial.X i ^ 3 * MvPolynomial.X j * MvPolynomial.X l ^ 2 +
      MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X l ^ 4 +
      2 * MvPolynomial.X i * MvPolynomial.X j ^ 5 : Poly).IsHomogeneous 6 := by
    refine (((isHomogeneous_X_pow i 5).mul (isHomogeneous_X ℂ j)).add
      (((isHomogeneous_X_pow i 3).mul (isHomogeneous_X ℂ j)).mul (isHomogeneous_X_pow l 2))).add ?_ |>.add ?_
    · exact ((isHomogeneous_X ℂ i).mul (isHomogeneous_X ℂ j)).mul (isHomogeneous_X_pow l 4)
    · rw [← h2]
      exact ((isHomogeneous_C (Fin 6) (2 : ℂ)).mul (isHomogeneous_X ℂ i)).mul (isHomogeneous_X_pow j 5)
  exact (((isHomogeneous_X_pow i 6).add (isHomogeneous_X_pow j 6)).add
    (isHomogeneous_X_pow l 6)).add ((isHomogeneous_C (Fin 6) k).mul hinner)
lemma physicalF_homogeneous : physicalF.IsHomogeneous 6 :=
  (ternary_homogeneous (5 / 7) 0 1 3).add (ternary_homogeneous (5 / 7) 4 5 2)
lemma physicalA_homogeneous : physicalA.IsHomogeneous 6 :=
  ((isHomogeneous_X_pow (0 : Fin 6) 4).mul (isHomogeneous_X ℂ 1)).mul (isHomogeneous_X ℂ 4)

/-- Move Y0 to the monic normal position. -/
def normalPermutation : Equiv (Fin 6) (Fin 6) where
  toFun := ![1, 2, 3, 0, 4, 5]
  invFun := ![3, 0, 1, 2, 4, 5]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl
def normalEquiv := (MvPolynomial.renameEquiv ℂ normalPermutation).trans (MvPolynomial.finSuccEquiv ℂ 5)
lemma normal_equation : normalEquiv physicalF = CrossedGlobalDomain.equation := by
  have hv : (Fin.cases (Polynomial.X : Polynomial CrossedGlobalDomain.Coeff)
      (fun j => Polynomial.C (MvPolynomial.X j))) =
      ![Polynomial.X, Polynomial.C (MvPolynomial.X 0), Polynomial.C (MvPolynomial.X 1),
        Polynomial.C (MvPolynomial.X 2), Polynomial.C (MvPolynomial.X 3), Polynomial.C (MvPolynomial.X 4)] := by
    funext i; fin_cases i <;> rfl
  have h2 : Polynomial.C (2 : CrossedGlobalDomain.Coeff) = (2 : Polynomial CrossedGlobalDomain.Coeff) := map_ofNat _ 2
  simp [normalEquiv, MvPolynomial.renameEquiv_apply, physicalF, ternary, normalPermutation,
    MvPolynomial.finSuccEquiv_apply, hv, CrossedGlobalDomain.equation, CrossedGlobalDomain.lower, h2, map_ofNat]
  ring
lemma physicalF_irreducible : Irreducible physicalF := by
  apply (MulEquiv.irreducible_iff normalEquiv).mp
  rw [normal_equation]
  exact CrossedGlobalDomain.equation_irreducible

lemma physical_normal_ne_zero : MvPolynomial.pderiv 3 physicalF ≠ 0 := by
  have h2 : MvPolynomial.pderiv (R := ℂ) (3 : Fin 6) (2 : Poly) = 0 := (MvPolynomial.pderiv 3).map_natCast 2
  have he : MvPolynomial.eval ![0, 0, 0, 1, 0, 0] (MvPolynomial.pderiv 3 physicalF) = (6 : ℂ) := by
    simp [physicalF, ternary, Derivation.leibniz_pow, smul_eq_mul, h2]
  intro hz
  rw [hz, map_zero] at he
  norm_num at he
lemma physical_normal_legal : ¬physicalF ∣ MvPolynomial.pderiv 3 physicalF := by
  intro hd
  have hdeg := MvPolynomial.totalDegree_le_of_dvd_of_isDomain hd physical_normal_ne_zero
  have hFdeg := physicalF_homogeneous.totalDegree physicalF_irreducible.ne_zero
  have hgdeg := (pderiv_isHomogeneous physicalF_homogeneous 3).totalDegree_le
  omega

lemma chartD_base_F (i : Fin 4) : chartD (baseIndex i) (θ physicalF) = coordinate 5 ^ 6 *
    (baseValue (CrossedProductField.baseD i CrossedProductField.p) +
      coordinate 4 ^ 6 * baseValue (CrossedProductField.baseD i CrossedProductField.q)) := by
  rw [θ_F]
  simp [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
    chartD_coordinate, Ne.symm (baseIndex_ne_lambda i), Ne.symm (baseIndex_ne_radial i), chartD_baseValue]
lemma chartD_lambda_F : chartD 4 (θ physicalF) = 6 * coordinate 5 ^ 6 * coordinate 4 ^ 5 * baseValue CrossedProductField.q := by
  rw [θ_F]
  simp [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
    chartD_coordinate, chartD_lambda_base]
  ring

abbrev Field4 := CrossedProductField.F

def directionalP (W : Fin 4 → Field4) : Field4 := ∑ i, W i * CrossedProductField.baseD i CrossedProductField.p
def directionalQ (W : Fin 4 → Field4) : Field4 := ∑ i, W i * CrossedProductField.baseD i CrossedProductField.q

def baseVector {R : Type*} [Field R] (h : Field4 →+* R) (l : R) (W : Fin 4 → Field4) (i : Fin 4) : R :=
  -l / (3 * h CrossedProductField.p) * h (W i)
def lambdaVector {R : Type*} [Field R] (h : Field4 →+* R) (l : R) (W : Fin 4 → Field4) : R :=
  (3 * h CrossedProductField.p * h CrossedProductField.source + h (directionalP W) + l ^ 6 * h (directionalQ W)) /
    (18 * h CrossedProductField.p * l ^ 4 * h CrossedProductField.q)
def divergenceQuotient {R : Type*} [Field R] (h : Field4 →+* R) (l t : R) (W : Fin 4 → Field4) : R :=
  -(3 * h CrossedProductField.p * h CrossedProductField.source + h (directionalP W)) /
    (9 * (h CrossedProductField.p) ^ 2 * h CrossedProductField.q * l ^ 5 * t ^ 6)

def transportedVector (W : Fin 4 → Field4) : Fin 6 → M :=
  physicalVector (baseVector baseValue (coordinate 4) W) (lambdaVector baseValue (coordinate 4) W)

lemma baseValue_p_ne_zero : baseValue CrossedProductField.p ≠ 0 := (_root_.map_ne_zero _).mpr CrossedProductField.p_ne_zero
lemma baseValue_q_ne_zero : baseValue CrossedProductField.q ≠ 0 := (_root_.map_ne_zero _).mpr CrossedProductField.q_ne_zero

lemma transported_normal (W : Fin 4 → Field4) :
    (∑ i, transportedVector W i * θ (pderiv i physicalF)) = θ physicalA := by
  simp only [← physicalD_θ]
  rw [transportedVector, physicalVector_directional]
  simp only [chartD_base_F, chartD_lambda_F, baseVector]
  have hs : (∑ i, (-coordinate 4 / (3 * baseValue CrossedProductField.p) * baseValue (W i)) *
      (coordinate 5 ^ 6 * (baseValue (CrossedProductField.baseD i CrossedProductField.p) +
        coordinate 4 ^ 6 * baseValue (CrossedProductField.baseD i CrossedProductField.q)))) =
      coordinate 5 ^ 6 * (-coordinate 4 / (3 * baseValue CrossedProductField.p)) *
        (baseValue (directionalP W) + coordinate 4 ^ 6 * baseValue (directionalQ W)) := by
    simp only [directionalP, directionalQ, map_mul, map_add, Fin.sum_univ_four]
    ring
  rw [hs, θ_A]
  have he := CrossedEllipticJet.affine_first_equation (baseValue CrossedProductField.p)
    (baseValue CrossedProductField.q) (coordinate 4) (baseValue CrossedProductField.source)
    (baseValue (directionalP W)) (baseValue (directionalQ W)) baseValue_p_ne_zero baseValue_q_ne_zero (coordinate_ne_zero 4)
  dsimp [lambdaVector] at *
  linear_combination coordinate 5 ^ 6 * he

lemma baseVector_derivative (W : Fin 4 → Field4) (i : Fin 4) :
    chartD (baseIndex i) (baseVector baseValue (coordinate 4) W i) =
      -coordinate 4 / (3 * baseValue CrossedProductField.p) * baseValue (CrossedProductField.baseD i (W i)) +
      coordinate 4 / (3 * (baseValue CrossedProductField.p) ^ 2) *
        baseValue (W i) * baseValue (CrossedProductField.baseD i CrossedProductField.p) := by
  have h3 : chartD (baseIndex i) (3 : M) = 0 := (chartD (baseIndex i)).map_natCast 3
  simp only [baseVector, Derivation.leibniz, Derivation.leibniz_div, map_neg, h3,
    chartD_baseValue, chartD_coordinate, ite_eq_right (Ne.symm (baseIndex_ne_lambda i)), smul_eq_mul]
  field_simp [baseValue_p_ne_zero]
  ring

lemma lambdaVector_divergence (W : Fin 4 → Field4) :
    chartD 4 (lambdaVector baseValue (coordinate 4) W) + 2 * lambdaVector baseValue (coordinate 4) W / coordinate 4 =
      -(3 * baseValue CrossedProductField.p * baseValue CrossedProductField.source + baseValue (directionalP W)) /
        (9 * baseValue CrossedProductField.p * baseValue CrossedProductField.q * coordinate 4 ^ 5) +
      2 * coordinate 4 * baseValue (directionalQ W) / (9 * baseValue CrossedProductField.p * baseValue CrossedProductField.q) := by
  have h3 : chartD 4 (3 : M) = 0 := (chartD 4).map_natCast 3
  have h18 : chartD 4 (18 : M) = 0 := (chartD 4).map_natCast 18
  simp only [lambdaVector, Derivation.leibniz, Derivation.leibniz_div, Derivation.leibniz_pow,
    map_add, h3, h18, chartD_lambda_base, chartD_coordinate, smul_eq_mul, nsmul_eq_mul]
  norm_num only
  simp only [ite_true, mul_zero, add_zero, zero_add]
  field_simp [baseValue_p_ne_zero, baseValue_q_ne_zero, coordinate_ne_zero 4]
  ring

lemma weighted_divergence_value (W : Fin 4 → Field4)
    (hW : (∑ i, (CrossedProductField.baseD i (W i) + W i * CrossedProductField.connection i)) = CrossedProductField.source) :
    (∑ i, baseValue (CrossedProductField.baseD i (W i))) = baseValue CrossedProductField.source +
      4 * baseValue (directionalP W) / (3 * baseValue CrossedProductField.p) +
      2 * baseValue (directionalQ W) / (3 * baseValue CrossedProductField.q) := by
  have he := congrArg baseValue hW
  simp only [map_sum, map_add, map_mul, EllipticCompanions.ProductSplitting.connection,
    map_sub, map_neg, map_div₀, map_ofNat, map_natCast] at he
  simp only [directionalP, directionalQ, map_mul, map_add, Fin.sum_univ_four] at he ⊢
  linear_combination he

lemma transported_divergence (W : Fin 4 → Field4)
    (hW : (∑ i, (CrossedProductField.baseD i (W i) + W i * CrossedProductField.connection i)) = CrossedProductField.source) :
    (∑ i, physicalD i (transportedVector W i)) = θ physicalF * divergenceQuotient baseValue (coordinate 4) (coordinate 5) W := by
  rw [transportedVector, physicalVector_divergence]
  have hsum : (∑ i, chartD (baseIndex i) (baseVector baseValue (coordinate 4) W i)) =
      -coordinate 4 / (3 * baseValue CrossedProductField.p) * (∑ i, baseValue (CrossedProductField.baseD i (W i))) +
      coordinate 4 * baseValue (directionalP W) / (3 * (baseValue CrossedProductField.p) ^ 2) := by
    simp_rw [baseVector_derivative]
    simp only [directionalP, map_mul, map_add, Fin.sum_univ_four]
    ring
  rw [hsum, add_assoc, lambdaVector_divergence, weighted_divergence_value W hW, θ_F]
  have he := CrossedEllipticJet.affine_divergence_quotient (baseValue CrossedProductField.p)
    (baseValue CrossedProductField.q) (coordinate 4) (baseValue CrossedProductField.source)
    (baseValue (directionalP W)) (baseValue (directionalQ W)) baseValue_p_ne_zero baseValue_q_ne_zero (coordinate_ne_zero 4)
  dsimp [divergenceQuotient]
  field_simp [baseValue_p_ne_zero, baseValue_q_ne_zero, coordinate_ne_zero 4, coordinate_ne_zero 5] at he ⊢
  linear_combination he

end CrossedPhysicalChart
end

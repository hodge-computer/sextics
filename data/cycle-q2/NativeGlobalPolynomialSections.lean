import Proposal.NativeTwistCoordinatesLinear
import Proposal.GenericGlobalTwistCoordinates
import Proposal.GeometricWeightedChartSectionAlgebra

/-!
# Actual homogeneous polynomial sections from native global Laurent coordinates

These original constructions are isolated from the negative trace and
cubic-pairing detection layer. Public declaration names and the source
polynomial are retained. Prepared with OpenAI ChatGPT assistance.
-/
set_option autoImplicit false
noncomputable section
namespace CycleQ2NativeGlobalTwistMonomials

open AlgebraicGeometry CategoryTheory Module MvPolynomial
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold vertexCoefficient)
open CycleQ2HodgeThreefoldTwist (twist)
open CycleQ2SeedSectionSheafLocal (moduleRes)
open CycleQ2HodgeTwistAnchor (torus)
open CycleQ2HodgeTwistTorusChart (globalSections nativeLaurentSections)
open CycleQ2HodgeTwistCech
open CycleQ2NativeTwistCoordinatesLinear
open CycleQ2NativeGlobalTwistPairing

variable {R : Type} [CommRing R] [Nontrivial R]

theorem allowed_empty_nonneg {n : ℤ} {j : Fin 3} {e : Exp}
    (he : Allowed n ∅ j e) (i : Vertex) : 0 ≤ e i := by
  by_contra hn
  exact Finset.notMem_empty i (he.2 i (lt_of_not_ge hn))

/-- The actual homogeneous polynomial underlying a no-pole normal monomial.
Its four linear exponents are nonnegative; the fifth coordinate is the
original weight-two coordinate. -/
def monomialPolynomial (j : Fin 3) (e : Exp) : MvPolynomial (Fin 5) R :=
  (∏ i : Fin 4, X i.castSucc ^ (e i).toNat) * X (Fin.last 4) ^ j.val

omit [Nontrivial R] in
theorem monomialPolynomial_homogeneous (n : ℕ) (j : Fin 3) (e : Exp)
    (he : Allowed (n : ℤ) ∅ j e) :
    (monomialPolynomial (R := R) j e).IsWeightedHomogeneous
      CycleQ2GeometricIncidenceProj.geometricWeight n := by
  have hcast (i : Fin 4) : ((e i).toNat : ℤ) = e i :=
    Int.toNat_of_nonneg (allowed_empty_nonneg he i)
  have hn : (∑ i : Fin 4, (e i).toNat) + 2 * j.val = n := by
    have hi : (∑ i : Fin 4, ((e i).toNat : ℤ)) + 2 * (j.val : ℤ) = (n : ℤ) := by
      simpa only [hcast] using he.1
    exact_mod_cast hi
  have hx (i : Fin 4) :
      (X i.castSucc ^ (e i).toNat : MvPolynomial (Fin 5) R).IsWeightedHomogeneous
        CycleQ2GeometricIncidenceProj.geometricWeight (e i).toNat := by
    simpa only [CycleQ2IncidenceDehomogenizedChart.weight_castSucc, nsmul_eq_mul, Nat.cast_id, mul_one] using
      (isWeightedHomogeneous_X R CycleQ2GeometricIncidenceProj.geometricWeight i.castSucc).pow
        (e i).toNat
  have hw : (X (Fin.last 4) ^ j.val : MvPolynomial (Fin 5) R).IsWeightedHomogeneous
      CycleQ2GeometricIncidenceProj.geometricWeight (2 * j.val) := by
    simpa only [CycleQ2IncidenceDehomogenizedChart.weight_last, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm] using
      (isWeightedHomogeneous_X R CycleQ2GeometricIncidenceProj.geometricWeight (Fin.last 4)).pow
        j.val
  rw [monomialPolynomial, ← hn]
  exact (MvPolynomial.IsWeightedHomogeneous.prod Finset.univ _ _ (fun i _ => hx i)).mul hw

/-- A no-pole normal form is a literal finite homogeneous polynomial in
the original four linear coordinates and the original weight-two coordinate. -/
def normalPolynomial (n : ℕ) (p : sections R (n : ℤ) ∅) : MvPolynomial (Fin 5) R :=
  ∑ j : Fin 3, (p.val j).sum fun e c => C c * monomialPolynomial j e

omit [Nontrivial R] in
theorem normalPolynomial_homogeneous (n : ℕ) (p : sections R (n : ℤ) ∅) :
    (normalPolynomial n p).IsWeightedHomogeneous
      CycleQ2GeometricIncidenceProj.geometricWeight n := by
  classical
  change normalPolynomial n p ∈ weightedHomogeneousSubmodule R
    CycleQ2GeometricIncidenceProj.geometricWeight n
  unfold normalPolynomial Finsupp.sum
  apply Submodule.sum_mem
  intro j _
  apply Submodule.sum_mem
  intro e he
  have hallowed : Allowed (n : ℤ) ∅ j e := by
    by_contra hbad
    exact (Finsupp.mem_support_iff.mp he) (p.property j e hbad)
  exact (monomialPolynomial_homogeneous n j e hallowed).C_mul _

variable (φ : CoeffRing →+* R) (h : IsUnit (φ vertexCoefficient))

omit [Nontrivial R] in
private theorem evaluate_linear_coordinate (i : Fin 4) :
    CycleQ2WeightedChartTransition.evaluate φ 0 (torus φ)
        (CycleQ2HodgeTwistAnchor.torus_le φ 0) (X i.castSucc) =
      (CycleQ2HodgeTwistRatios.transition φ 0 i (torus φ)
        (CycleQ2HodgeTwistAnchor.torus_le φ 0)
        (CycleQ2HodgeTwistAnchor.torus_le φ i) : Γ(threefold φ,torus φ)) := by
  have hp : (X i.castSucc : MvPolynomial (Fin 5) R).IsWeightedHomogeneous
      CycleQ2GeometricIncidenceProj.geometricWeight 1 := by
    simpa only [CycleQ2IncidenceDehomogenizedChart.weight_castSucc] using
      isWeightedHomogeneous_X R CycleQ2GeometricIncidenceProj.geometricWeight i.castSucc
  change CycleQ2WeightedChartTransition.evaluate φ 0 (torus φ)
    (CycleQ2HodgeTwistAnchor.torus_le φ 0) (X i.castSucc) = _
  rw [CycleQ2WeightedChartTransition.evaluate_eq_normalized φ 0 (torus φ)
    (CycleQ2HodgeTwistAnchor.torus_le φ 0) _ hp]
  rfl

omit [Nontrivial R] in
private theorem evaluate_weightTwo_coordinate :
    CycleQ2WeightedChartTransition.evaluate φ 0 (torus φ)
        (CycleQ2HodgeTwistAnchor.torus_le φ 0) (X (Fin.last 4)) =
      CycleQ2HodgeTwistMonomials.weightTwo φ (torus φ)
        (CycleQ2HodgeTwistAnchor.torus_le φ) 0 := by
  have hp : (X (Fin.last 4) : MvPolynomial (Fin 5) R).IsWeightedHomogeneous
      CycleQ2GeometricIncidenceProj.geometricWeight 2 :=
    isWeightedHomogeneous_X R CycleQ2GeometricIncidenceProj.geometricWeight (Fin.last 4)
  change CycleQ2WeightedChartTransition.evaluate φ 0 (torus φ)
    (CycleQ2HodgeTwistAnchor.torus_le φ 0) (X (Fin.last 4)) = _
  rw [CycleQ2WeightedChartTransition.evaluate_eq_normalized φ 0 (torus φ)
    (CycleQ2HodgeTwistAnchor.torus_le φ 0) _ hp]
  rfl

/-- Evaluation of the concrete polynomial gives the original Laurent
monomial in the original projective section ring. -/
theorem monomialPolynomial_evaluate {n : ℤ} (j : Fin 3) (e : Exp)
    (he : Allowed n ∅ j e) :
    CycleQ2WeightedChartTransition.evaluateAlg φ 0 (torus φ)
        (CycleQ2HodgeTwistAnchor.torus_le φ 0) (monomialPolynomial (R := R) j e) =
      CycleQ2HodgeTwistMonomials.monomial φ (torus φ)
        (CycleQ2HodgeTwistAnchor.torus_le φ) 0 j e := by
  have hcast (i : Fin 4) : ((e i).toNat : ℤ) = e i :=
    Int.toNat_of_nonneg (allowed_empty_nonneg he i)
  change CycleQ2WeightedChartTransition.evaluate φ 0 (torus φ)
    (CycleQ2HodgeTwistAnchor.torus_le φ 0) (monomialPolynomial (R := R) j e) = _
  simp only [monomialPolynomial, map_mul, map_prod, map_pow,
    CycleQ2HodgeTwistMonomials.monomial, CycleQ2HodgeTwistMonomials.units, Units.coe_prod]
  apply congrArg₂ (fun x y : Γ(threefold φ,torus φ) => x * y)
  · apply Finset.prod_congr rfl
    intro i _
    have hu : ((CycleQ2HodgeTwistRatios.transition φ 0 i (torus φ)
        (CycleQ2HodgeTwistAnchor.torus_le φ 0)
        (CycleQ2HodgeTwistAnchor.torus_le φ i) ^ e i : Γ(threefold φ,torus φ)ˣ).val) =
        (CycleQ2HodgeTwistRatios.transition φ 0 i (torus φ)
          (CycleQ2HodgeTwistAnchor.torus_le φ 0)
          (CycleQ2HodgeTwistAnchor.torus_le φ i) : Γ(threefold φ,torus φ)) ^ (e i).toNat := by
      simpa only [zpow_natCast, Units.val_pow_eq_pow_val] using
        congrArg (fun k : ℤ => ((CycleQ2HodgeTwistRatios.transition φ 0 i (torus φ)
          (CycleQ2HodgeTwistAnchor.torus_le φ 0)
          (CycleQ2HodgeTwistAnchor.torus_le φ i) ^ k : Γ(threefold φ,torus φ)ˣ).val))
            (hcast i).symm
    exact (congrArg (fun x : Γ(threefold φ,torus φ) => x ^ (e i).toNat)
      (evaluate_linear_coordinate φ i)).trans hu.symm
  · exact congrArg (fun x : Γ(threefold φ,torus φ) => x ^ j.val)
      (evaluate_weightTwo_coordinate φ)

/-- Evaluation of the finite polynomial is exactly the original normal-form
evaluation in the actual common projective torus. -/
theorem normalPolynomial_evaluate (n : ℕ) (p : sections R (n : ℤ) ∅) :
    CycleQ2WeightedChartTransition.evaluateAlg φ 0 (torus φ)
        (CycleQ2HodgeTwistAnchor.torus_le φ 0) (normalPolynomial n p) =
      CycleQ2HodgeTwistMonomials.evaluate φ (torus φ)
        (CycleQ2HodgeTwistAnchor.torus_le φ) (CycleQ2HodgeTwistAnchor.commonCoefficient φ)
        0 p.val := by
  classical
  change CycleQ2WeightedChartTransition.evaluate φ 0 (torus φ)
    (CycleQ2HodgeTwistAnchor.torus_le φ 0) (normalPolynomial n p) = _
  simp only [normalPolynomial, Finsupp.sum, map_sum,
    CycleQ2HodgeTwistMonomials.evaluate]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro e he
  have hallowed : Allowed (n : ℤ) ∅ j e := by
    by_contra hbad
    exact (Finsupp.mem_support_iff.mp he) (p.property j e hbad)
  have hc : CycleQ2WeightedChartTransition.evaluate φ 0 (torus φ)
      (CycleQ2HodgeTwistAnchor.torus_le φ 0) (C ((p.val j) e)) =
      CycleQ2HodgeTwistAnchor.commonCoefficient φ ((p.val j) e) :=
    CycleQ2WeightedChartTransition.evaluate_C φ 0 (torus φ)
      (CycleQ2HodgeTwistAnchor.torus_le φ 0) ((p.val j) e)
  have hm : CycleQ2WeightedChartTransition.evaluate φ 0 (torus φ)
      (CycleQ2HodgeTwistAnchor.torus_le φ 0) (monomialPolynomial (R := R) j e) =
      CycleQ2HodgeTwistMonomials.monomial φ (torus φ)
        (CycleQ2HodgeTwistAnchor.torus_le φ) 0 j e :=
    monomialPolynomial_evaluate φ j e hallowed
  exact (map_mul (CycleQ2WeightedChartTransition.evaluate φ 0 (torus φ)
    (CycleQ2HodgeTwistAnchor.torus_le φ 0)) _ _).trans (congrArg₂ (· * ·) hc hm)

include h in
/-- The original global Laurent coordinates prove injectivity of restriction
to the original common torus. No integrality of the hypersurface is assumed. -/
theorem globalRestriction_injective (n : ℤ) :
    Function.Injective (moduleRes (twist φ n) (show torus φ ≤ ⊤ from le_top)) := by
  intro s t hst
  apply (globalSections φ h n).injective
  apply Subtype.ext
  have he := congrArg (fun u => (torusCoordinates φ h n u).val) hst
  rw [torusCoordinates_global, torusCoordinates_global] at he
  exact he

include h in
/-- Every actual global positive-twist section is the actual section of a
homogeneous polynomial. The polynomial is constructed from its original
no-pole Laurent normal form. -/
theorem homogeneousSection_surjective (n : ℕ) (s : Γ(twist φ (n : ℤ),⊤)) :
    ∃ (p : MvPolynomial (Fin 5) R)
      (hp : p.IsWeightedHomogeneous CycleQ2GeometricIncidenceProj.geometricWeight n),
      CycleQ2HodgeThreefoldTwist.homogeneousSection φ
        (CycleQ2GeometricHodgeThreefold.quotient φ p)
        (CycleQ2GeometricHodgeThreefold.quotient_mem_grade φ p hp) ⊤ = s := by
  let q := globalSections φ h (n : ℤ) s
  let p := normalPolynomial n q
  have hp := normalPolynomial_homogeneous n q
  refine ⟨p, hp, ?_⟩
  apply globalRestriction_injective φ h (n : ℤ)
  rw [CycleQ2HodgeThreefoldTwist.homogeneousSection_restrict]
  apply (CycleQ2HodgeThreefoldTwist.chartFrame φ n 0 (torus φ)
    (CycleQ2HodgeTwistAnchor.torus_le φ 0)).injective
  rw [CycleQ2HodgeThreefoldTwist.homogeneousSection_coordinate,
    torusCoordinates_frame, torusCoordinates_global]
  rw [← CycleQ2WeightedChartTransition.evaluate_eq_normalized φ 0 (torus φ)
    (CycleQ2HodgeTwistAnchor.torus_le φ 0) p hp]
  exact normalPolynomial_evaluate φ n q

end CycleQ2NativeGlobalTwistMonomials

#print axioms CycleQ2NativeGlobalTwistMonomials.homogeneousSection_surjective

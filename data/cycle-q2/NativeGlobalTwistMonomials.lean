import Proposal.NativeGlobalTwistPairing
import Proposal.CubicHighestSlotSeparation
import Proposal.LaurentComplementCharacters

/-!
# Actual global monomials detect all-negative native twist sections

Verification status and exact-source receipts are recorded in the checkpoint manifest.

The complementary monomial is realized by the original global gluing
equivalence. Its image in the original localized cubic is computed from the
original homogeneous Laurent coordinates. Thus the detector is an actual
global section and its value is the actual multiplication/residue pairing.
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
open CycleQ2HodgeTwistCoordinates (nativeTopCoordinates)
open CycleQ2HodgeTwistCech
open CycleQ2HodgeTwistDehom
open CycleQ2HodgeTwistLocalization
open CycleQ2HodgeTwistLinear
open CycleQ2LaurentComplementCharacters
open CycleQ2SeedCechLocalization
open CycleQ2TorusCubicTrace (Coefficients Cubic powerBasis powerBasis_apply root
  topCoefficient residueTrace native_top_scalar_complementaryPower)
open CycleQ2NativeTwistCoordinatesLinear
open CycleQ2NativeTorusCubicTraceBridge
open CycleQ2NativeGlobalTwistPairing

variable {R : Type} [CommRing R] [Nontrivial R]

/-- One actual homogeneous normal monomial in the original section module. -/
def monomialSection (t : ℤ) (S : Finset Vertex) (j : Fin 3) (e : Exp)
    (he : Allowed t S j e) : sections R t S := by
  classical
  refine ⟨fun l => if l = j then Finsupp.single e 1 else 0, ?_⟩
  intro l f hf
  by_cases hl : l = j
  · subst l
    simp only [if_pos rfl]
    by_cases hef : e = f
    · subst f
      exact False.elim (hf he)
    · simp [Finsupp.single_apply, hef]
  · simp [hl]

@[simp] theorem monomialSection_val (t : ℤ) (S : Finset Vertex)
    (j : Fin 3) (e : Exp) (he : Allowed t S j e) (l : Fin 3) :
    (monomialSection (R := R) t S j e he).val l =
      if l = j then Finsupp.single e 1 else 0 := rfl

theorem intersectionCoordinates_slot_zero (i : Vertex) (S : Finset Vertex)
    (hi : i ∈ S) (t : ℤ) (p : sections R t S) (j : Fin 3)
    (hp : p.val j = 0) : intersectionCoordinates R i S t hi p j = 0 := by
  apply (localizationOffset R i S).injective
  change localizationOffset R i S
      ((localizationOffset R i S).symm (chartCoordinates t i S hi p j)) =
    localizationOffset R i S 0
  rw [AddEquiv.apply_symm_apply, map_zero]
  change Finsupp.domCongr (exponentEquiv t j i S hi)
      ((p.val j).subtypeDomain (Allowed t S j)) = 0
  rw [hp]
  simp

/-- In the full native torus, the coefficient of a homogeneous monomial is
exactly the corresponding Laurent monomial in the three base coordinates. -/
theorem monomialSection_laurent (t : ℤ) (j : Fin 3) (e : Exp)
    (he : Allowed t Finset.univ j e) :
    localizationToLaurent R fullInverted
        (intersectionCoordinates R 0 Finset.univ t (Finset.mem_univ 0)
          (monomialSection t Finset.univ j e he) j) =
      T R (fun q => e ((0 : Vertex).succAbove q)) := by
  apply AddMonoidAlgebra.coeff_injective
  ext b
  let E := exponentEquiv t j 0 Finset.univ (Finset.mem_univ 0)
  let d := E.symm ⟨b, fun q hq => Finset.mem_univ _⟩
  have hd : (fun q => d.val ((0 : Vertex).succAbove q)) = b := by
    exact congrArg Subtype.val (E.apply_symm_apply ⟨b, fun q hq => Finset.mem_univ _⟩)
  have hc := intersectionCoordinates_allowed_coeff
    0 Finset.univ (Finset.mem_univ 0) t
      (monomialSection (R := R) t Finset.univ j e he) j d.val d.property
  rw [hd] at hc
  rw [hc]
  have heq : e = d.val ↔ (fun q => e ((0 : Vertex).succAbove q)) = b := by
    constructor
    · intro h
      simpa only [h] using hd
    · intro h
      have hh : E ⟨e, he⟩ = E d := Subtype.ext (h.trans hd.symm)
      exact congrArg Subtype.val (E.injective hh)
  simp only [monomialSection_val, if_pos rfl, T,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [heq]

def monomialCoefficient (t : ℤ) (j : Fin 3) (e : Exp)
    (he : Allowed t Finset.univ j e) : Coefficients (R := R) fullInverted :=
  intersectionCoordinates R 0 Finset.univ t (Finset.mem_univ 0)
    (monomialSection t Finset.univ j e he) j

theorem monomialCoefficient_laurent (t : ℤ) (j : Fin 3) (e : Exp)
    (he : Allowed t Finset.univ j e) :
    localizationToLaurent R fullInverted (monomialCoefficient t j e he) =
      T R (fun q => e ((0 : Vertex).succAbove q)) :=
  monomialSection_laurent t j e he

private theorem fullAllowed {n : ℤ} {j : Fin 3} {e : Exp}
    (he : Allowed n ∅ j e) : Allowed n Finset.univ j e :=
  ⟨he.1, fun i hi => Finset.mem_univ i⟩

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
    simpa only [CycleQ2SeedFermatProj.geometricWeight_castSucc, nsmul_eq_mul, Nat.cast_id, mul_one] using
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

/-- The polynomial normal monomial is glued to an actual global twist section. -/
def globalMonomial (n : ℤ) (j : Fin 3) (e : Exp) (he : Allowed n ∅ j e) :
    Γ(twist φ n,⊤) :=
  (globalSections φ h n).symm (monomialSection n ∅ j e he)

theorem globalMonomial_coordinates (n : ℤ) (j : Fin 3) (e : Exp)
    (he : Allowed n ∅ j e) :
    torusCoordinates φ h n
        (moduleRes (twist φ n) le_top (globalMonomial φ h n j e he)) =
      monomialSection n Finset.univ j e (fullAllowed he) := by
  rw [torusCoordinates_global]
  simp only [globalMonomial, AddEquiv.apply_symm_apply]
  rfl

private theorem evaluate_linear_coordinate (i : Fin 4) :
    CycleQ2WeightedChartTransition.evaluateAlg φ 0 (torus φ)
        (CycleQ2HodgeTwistAnchor.torus_le φ 0) (X i.castSucc) =
      (CycleQ2HodgeTwistRatios.transition φ 0 i (torus φ)
        (CycleQ2HodgeTwistAnchor.torus_le φ 0)
        (CycleQ2HodgeTwistAnchor.torus_le φ i) : Γ(threefold φ,torus φ)) := by
  have hp : (X i.castSucc : MvPolynomial (Fin 5) R).IsWeightedHomogeneous
      CycleQ2GeometricIncidenceProj.geometricWeight 1 := by
    simpa only [CycleQ2SeedFermatProj.geometricWeight_castSucc] using
      isWeightedHomogeneous_X R CycleQ2GeometricIncidenceProj.geometricWeight i.castSucc
  change CycleQ2WeightedChartTransition.evaluate φ 0 (torus φ)
    (CycleQ2HodgeTwistAnchor.torus_le φ 0) (X i.castSucc) = _
  rw [CycleQ2WeightedChartTransition.evaluate_eq_normalized φ 0 (torus φ)
    (CycleQ2HodgeTwistAnchor.torus_le φ 0) _ hp]
  rfl

private theorem evaluate_weightTwo_coordinate :
    CycleQ2WeightedChartTransition.evaluateAlg φ 0 (torus φ)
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
  simp only [monomialPolynomial, map_mul, map_prod, map_pow,
    evaluate_linear_coordinate, evaluate_weightTwo_coordinate,
    CycleQ2HodgeTwistMonomials.monomial, CycleQ2HodgeTwistMonomials.units, Units.val_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [← hcast i, zpow_natCast, Units.val_pow_eq_pow_val]

/-- The detector made by actual sheaf gluing and the section of the actual
homogeneous polynomial are the same on the original common torus. -/
theorem globalMonomial_torus_homogeneous (n : ℕ) (j : Fin 3) (e : Exp)
    (he : Allowed (n : ℤ) ∅ j e) :
    moduleRes (twist φ (n : ℤ)) le_top (globalMonomial φ h n j e he) =
      CycleQ2HodgeThreefoldTwist.homogeneousSection φ
        (CycleQ2GeometricHodgeThreefold.quotient φ (monomialPolynomial (R := R) j e))
        (CycleQ2GeometricHodgeThreefold.quotient_mem_grade φ _
          (monomialPolynomial_homogeneous n j e he)) (torus φ) := by
  apply (CycleQ2HodgeThreefoldTwist.chartFrame φ n 0 (torus φ)
    (CycleQ2HodgeTwistAnchor.torus_le φ 0)).injective
  rw [torusCoordinates_frame, globalMonomial_coordinates,
    CycleQ2HodgeThreefoldTwist.homogeneousSection_coordinate]
  rw [← CycleQ2WeightedChartTransition.evaluate_eq_normalized φ 0 (torus φ)
    (CycleQ2HodgeTwistAnchor.torus_le φ 0) _ (monomialPolynomial_homogeneous n j e he)]
  change CycleQ2HodgeTwistMonomials.evaluate φ (torus φ)
      (CycleQ2HodgeTwistAnchor.torus_le φ) (CycleQ2HodgeTwistAnchor.commonCoefficient φ) 0
      (monomialSection (R := R) n Finset.univ j e (fullAllowed he)).val =
    CycleQ2WeightedChartTransition.evaluateAlg φ 0 (torus φ)
      (CycleQ2HodgeTwistAnchor.torus_le φ 0) (monomialPolynomial (R := R) j e)
  rw [monomialPolynomial_evaluate φ j e he]
  simp [CycleQ2HodgeTwistMonomials.evaluate, monomialSection_val]

/-- Evaluation of the finite polynomial is exactly the original normal-form
evaluation in the actual common projective torus. -/
theorem normalPolynomial_evaluate (n : ℕ) (p : sections R (n : ℤ) ∅) :
    CycleQ2WeightedChartTransition.evaluateAlg φ 0 (torus φ)
        (CycleQ2HodgeTwistAnchor.torus_le φ 0) (normalPolynomial n p) =
      CycleQ2HodgeTwistMonomials.evaluate φ (torus φ)
        (CycleQ2HodgeTwistAnchor.torus_le φ) (CycleQ2HodgeTwistAnchor.commonCoefficient φ)
        0 p.val := by
  classical
  simp only [normalPolynomial, Finsupp.sum, map_sum,
    CycleQ2HodgeTwistMonomials.evaluate]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro e he
  have hallowed : Allowed (n : ℤ) ∅ j e := by
    by_contra hbad
    exact (Finsupp.mem_support_iff.mp he) (p.property j e hbad)
  rw [map_mul, CycleQ2WeightedChartTransition.evaluate_C,
    monomialPolynomial_evaluate φ j e hallowed]
  rfl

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

/-- The actual global section has the prescribed coefficient times the
prescribed root power in the original localized cubic. -/
theorem globalMonomial_cubic (n : ℤ) (j : Fin 3) (e : Exp)
    (he : Allowed n ∅ j e) :
    nativeToCubic φ h n
        (moduleRes (twist φ n) le_top (globalMonomial φ h n j e he)) =
      algebraMap (Coefficients (R := R) fullInverted) (Cubic φ 0 h fullInverted)
          (monomialCoefficient n j e (fullAllowed he)) *
        (root φ 0 h fullInverted)^j.val := by
  let b := powerBasis φ 0 h fullInverted
  let x := nativeToCubic φ h n
    (moduleRes (twist φ n) le_top (globalMonomial φ h n j e he))
  let a := monomialCoefficient (R := R) n j e (fullAllowed he)
  have hx (l : Fin 3) : b.repr x l = if l = j then a else 0 := by
    change (powerBasis φ 0 h fullInverted).repr x l = _
    dsimp only [x]
    rw [nativeToCubic_coordinates, globalMonomial_coordinates]
    by_cases hl : l = j
    · subst l
      simp only [if_pos rfl]
      rfl
    · rw [if_neg hl]
      exact intersectionCoordinates_slot_zero 0 Finset.univ (Finset.mem_univ 0)
        n _ l (by simp only [monomialSection_val, if_neg hl])
  calc
    x = ∑ l : Fin 3, b.repr x l • b l := (b.sum_repr x).symm
    _ = a • b j := by simp_rw [hx]; simp
    _ = _ := by
      rw [show b j = (root φ 0 h fullInverted)^j.val from powerBasis_apply φ 0 h fullInverted j]
      exact Algebra.smul_def a _

private theorem highest_slot {A : Type*} [Zero A] (a : Fin 3 → A) (ha : a ≠ 0) :
    ∃ j : Fin 3, a j ≠ 0 ∧ ∀ l : Fin 3, j.val < l.val → a l = 0 := by
  by_cases h2 : a 2 = 0
  · by_cases h1 : a 1 = 0
    · have h0 : a 0 ≠ 0 := by
        intro h0
        apply ha
        funext l
        fin_cases l
        · exact h0
        · exact h1
        · exact h2
      refine ⟨0, h0, ?_⟩
      intro l hl
      fin_cases l
      · change (0 : ℕ) < 0 at hl
        omega
      · exact h1
      · exact h2
    · refine ⟨1, h1, ?_⟩
      intro l hl
      fin_cases l
      · change (1 : ℕ) < 0 at hl
        omega
      · change (1 : ℕ) < 1 at hl
        omega
      · exact h2
  · refine ⟨2, h2, ?_⟩
    intro l hl
    have := l.isLt
    change 2 < l.val at hl
    omega

/-- Every nonzero all-negative class is detected by a concrete actual global
complementary monomial, under the original native product/residue trace. -/
theorem canonicalNegative_monomial_detects (n : ℤ) (q : Negative R (-n)) (hq : q ≠ 0) :
    ∃ (j : Fin 3) (e : Exp) (he : Allowed n ∅ j e),
      globalPairedSection φ h n (globalMonomial φ h n j e he)
        ((torusCoordinates φ h (-n)).symm q.val) ≠ 0 := by
  have hraw : q.val.val ≠ 0 := by
    intro hz
    apply hq
    apply Subtype.ext
    apply Subtype.ext
    exact hz
  obtain ⟨j, hj, hupper⟩ := highest_slot q.val.val hraw
  have he : ∃ e : Exp, q.val.val j e ≠ 0 := by
    by_contra! he
    apply hj
    ext e
    exact he e
  obtain ⟨e, hcoeff⟩ := he
  have ha : Allowed (-n) Finset.univ j e := by
    by_contra hbad
    exact hcoeff (q.val.property j e hbad)
  have hn := negative_nonzero_coefficient q j e hcoeff
  have hp : Allowed n ∅ (complementarySlot j) (complementaryExponent e) := by
    apply (allowed_complement_iff n (complementarySlot j) (complementaryExponent e)).mpr
    simpa only [complementarySlot_involutive, complementaryExponent_involutive] using
      And.intro ha hn
  have hx (l : Fin 3) (hl : j.val < l.val) :
      (powerBasis φ 0 h fullInverted).repr
        (nativeToCubic φ h (-n) ((torusCoordinates φ h (-n)).symm q.val)) l = 0 := by
    rw [nativeToCubic_coordinates, AddEquiv.apply_symm_apply]
    exact intersectionCoordinates_slot_zero 0 Finset.univ (Finset.mem_univ 0)
      (-n) q.val l (hupper l hl)
  refine ⟨complementarySlot j, complementaryExponent e, hp, ?_⟩
  rw [globalPairedSection_cubic, globalMonomial_cubic]
  change (localizationToLaurent R fullInverted
      (topCoefficient φ 0 h fullInverted
        ((algebraMap (Coefficients (R := R) fullInverted) (Cubic φ 0 h fullInverted)
            (monomialCoefficient n (complementarySlot j) (complementaryExponent e)
              (fullAllowed hp)) * (root φ 0 h fullInverted)^(2 - j.val)) *
          nativeToCubic φ h (-n) ((torusCoordinates φ h (-n)).symm q.val)))).coeff
        (fun _ => -1) ≠ 0
  rw [native_top_scalar_complementaryPower φ 0 h fullInverted _ _ j hx,
    map_mul, monomialCoefficient_laurent]
  rw [mul_comm, coeff_mul_T]
  have heq : (fun _ : Fin 3 => (-1 : ℤ)) -
      (fun l => complementaryExponent e ((0 : Vertex).succAbove l)) =
        fun l => e ((0 : Vertex).succAbove l) := by
    funext l
    change -1 - (-e ((0 : Vertex).succAbove l) - 1) = e ((0 : Vertex).succAbove l)
    omega
  rw [heq, nativeToCubic_coordinates, AddEquiv.apply_symm_apply]
  rw [intersectionCoordinates_allowed_coeff 0 Finset.univ (Finset.mem_univ 0)
    (-n) q.val j e ha]
  exact hcoeff

theorem canonicalNegative_detects (n : ℤ) (q : Negative R (-n)) (hq : q ≠ 0) :
    ∃ p : Γ(twist φ n,⊤),
      globalPairedSection φ h n p ((torusCoordinates φ h (-n)).symm q.val) ≠ 0 := by
  obtain ⟨j, e, he, hp⟩ := canonicalNegative_monomial_detects φ h n q hq
  exact ⟨globalMonomial φ h n j e he, hp⟩

/-- Every nonzero class in the original native negative-twist top quotient
is separated by the actual product trace with an actual global section. -/
theorem globalPairing_monomial_detects (n : ℤ)
    (c : NativeTopLinearQuotient φ h (-n)) (hc : c ≠ 0) :
    ∃ (j : Fin 3) (e : Exp) (he : Allowed n ∅ j e),
      globalPairing φ h n (globalMonomial φ h n j e he) c ≠ 0 := by
  obtain ⟨s, rfl⟩ := (nativeBoundarySubmodule φ h (-n)).mkQ_surjective c
  let q : Negative R (-n) :=
    ⟨nativeNegativeMap φ h (-n) s,
      ⟨nativeTopCoordinates (nativeLaurentSections φ h (-n)) s, rfl⟩⟩
  have hq : q ≠ 0 := by
    intro hz
    apply hc
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change nativeNegativeMap φ h (-n) s = 0
    exact congrArg Subtype.val hz
  obtain ⟨j, e, he, hp⟩ := canonicalNegative_monomial_detects φ h n q hq
  let p := globalMonomial φ h n j e he
  let s₀ := (torusCoordinates φ h (-n)).symm q.val
  have hs₀ : nativeNegativeMap φ h (-n) s₀ = q.val := by
    change negativePart
      (nativeTopCoordinates (nativeLaurentSections φ h (-n)) s₀) = q.val
    rw [← torusCoordinates_eq_nativeTopCoordinates]
    change negativePart
      (torusCoordinates φ h (-n) ((torusCoordinates φ h (-n)).symm q.val)) = q.val
    rw [AddEquiv.apply_symm_apply]
    exact negative_fixed q
  have hdiff : s - s₀ ∈ nativeBoundarySubmodule φ h (-n) := by
    change nativeNegativeMap φ h (-n) (s - s₀) = 0
    rw [map_sub, hs₀]
    exact sub_self _
  have hpair := globalPairedSection_boundary φ h n p (s - s₀) hdiff
  rw [map_sub] at hpair
  refine ⟨j, e, he, ?_⟩
  rw [globalPairing_mk, sub_eq_zero.mp hpair]
  exact hp

theorem globalPairing_detects (n : ℤ)
    (c : NativeTopLinearQuotient φ h (-n)) (hc : c ≠ 0) :
    ∃ p : Γ(twist φ n,⊤), globalPairing φ h n p c ≠ 0 := by
  obtain ⟨j, e, he, hp⟩ := globalPairing_monomial_detects φ h n c hc
  exact ⟨globalMonomial φ h n j e he, hp⟩

/-- Every nonzero native top quotient class is detected by an actual
homogeneous polynomial of the required degree. The proof realizes the
complementary Laurent monomial through the original projective section map. -/
theorem homogeneousPairing_detects (n : ℕ)
    (c : NativeTopLinearQuotient φ h (-(n : ℤ))) (hc : c ≠ 0) :
    ∃ (p : MvPolynomial (Fin 5) R)
      (hp : p.IsWeightedHomogeneous CycleQ2GeometricIncidenceProj.geometricWeight n),
      CycleQ2NativeNegativeTwistPairing.nativeNegativeTwistPairing φ h
        (CycleQ2GeometricHodgeThreefold.quotient φ p)
        (CycleQ2GeometricHodgeThreefold.quotient_mem_grade φ p hp) c ≠ 0 := by
  obtain ⟨j, e, he, hd⟩ := globalPairing_monomial_detects φ h (n : ℤ) c hc
  let p := monomialPolynomial (R := R) j e
  have hp := monomialPolynomial_homogeneous (R := R) n j e he
  refine ⟨p, hp, ?_⟩
  have heq : globalPairing φ h n (globalMonomial φ h n j e he) c =
      CycleQ2NativeNegativeTwistPairing.nativeNegativeTwistPairing φ h
        (CycleQ2GeometricHodgeThreefold.quotient φ p)
        (CycleQ2GeometricHodgeThreefold.quotient_mem_grade φ p hp) c := by
    obtain ⟨s, rfl⟩ := (nativeBoundarySubmodule φ h (-(n : ℤ))).mkQ_surjective c
    change CycleQ2NativeNegativeTwistPairing.nativeTraceLinear φ h
        (CycleQ2HodgeThreefoldTwist.product φ n (-(n : ℤ)) 0 (by omega) (torus φ)
          (moduleRes (twist φ (n : ℤ)) le_top (globalMonomial φ h n j e he)) s) =
      CycleQ2NativeNegativeTwistPairing.nativeTraceLinear φ h
        (CycleQ2HodgeThreefoldTwist.product φ n (-(n : ℤ)) 0 (by omega) (torus φ)
          (CycleQ2HodgeThreefoldTwist.homogeneousSection φ
            (CycleQ2GeometricHodgeThreefold.quotient φ p)
            (CycleQ2GeometricHodgeThreefold.quotient_mem_grade φ p hp) (torus φ)) s)
    rw [globalMonomial_torus_homogeneous]
  exact heq ▸ hd

theorem homogeneousPairing_eq_zero_iff (n : ℕ)
    (c : NativeTopLinearQuotient φ h (-(n : ℤ))) :
    (∀ (p : MvPolynomial (Fin 5) R)
      (hp : p.IsWeightedHomogeneous CycleQ2GeometricIncidenceProj.geometricWeight n),
      CycleQ2NativeNegativeTwistPairing.nativeNegativeTwistPairing φ h
        (CycleQ2GeometricHodgeThreefold.quotient φ p)
        (CycleQ2GeometricHodgeThreefold.quotient_mem_grade φ p hp) c = 0) ↔ c = 0 := by
  constructor
  · intro hz
    by_contra hc
    obtain ⟨p, hp, hd⟩ := homogeneousPairing_detects φ h n c hc
    exact hd (hz p hp)
  · rintro rfl p hp
    exact map_zero _

/-- The actual product/residue map embeds the native negative top quotient
into the dual of the actual weighted-homogeneous polynomial piece. -/
theorem pairingIntoHomogeneousDual_injective (n : ℕ) :
    Function.Injective
      (CycleQ2NativeNegativeTwistPairing.pairingIntoHomogeneousDual φ h n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  apply (homogeneousPairing_eq_zero_iff φ h n c).mp
  intro p hp
  exact LinearMap.congr_fun hc ⟨p, hp⟩

theorem globalPairing_eq_zero_iff (n : ℤ) (c : NativeTopLinearQuotient φ h (-n)) :
    (∀ p : Γ(twist φ n,⊤), globalPairing φ h n p c = 0) ↔ c = 0 := by
  constructor
  · intro hz
    by_contra hc
    obtain ⟨p, hp⟩ := globalPairing_detects φ h n c hc
    exact hp (hz p)
  · rintro rfl p
    exact map_zero _

end CycleQ2NativeGlobalTwistMonomials

#print axioms CycleQ2NativeGlobalTwistMonomials.globalMonomial_cubic
#print axioms CycleQ2NativeGlobalTwistMonomials.monomialPolynomial_homogeneous
#print axioms CycleQ2NativeGlobalTwistMonomials.globalMonomial_torus_homogeneous
#print axioms CycleQ2NativeGlobalTwistMonomials.homogeneousSection_surjective
#print axioms CycleQ2NativeGlobalTwistMonomials.globalPairing_detects
#print axioms CycleQ2NativeGlobalTwistMonomials.homogeneousPairing_detects
#print axioms CycleQ2NativeGlobalTwistMonomials.homogeneousPairing_eq_zero_iff
#print axioms CycleQ2NativeGlobalTwistMonomials.pairingIntoHomogeneousDual_injective
#print axioms CycleQ2NativeGlobalTwistMonomials.globalPairing_eq_zero_iff

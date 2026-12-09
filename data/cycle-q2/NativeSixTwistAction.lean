import Proposal.NativeCoordinateFaceAction
import Proposal.GeometricHodgeTwistMultiplication

/-!
# The actual pullback on the two sixth twists

Verification status and exact-source receipts are recorded in the checkpoint manifest.

The original diagonal automorphism fixes the sixth and inverse-sixth
powers of every actual projective transition unit. Conjugating its
section-ring pullback by the original chart frames therefore gives
anchor-independent pullbacks on O(6) and O(-6). The restriction identities
below use the native module restriction maps themselves.

The final section gives the actual action in every integer degree. Its
coordinate scale factor is retained, and its specialization to the two
sixth twists is proved to be the action already used above. This does not
assert a comparison with de Rham cohomology.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2NativeSixTwistAction

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite MvPolynomial
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2GenericOrbitAction
  (modelIso model_over coordinateScale coordinateScale_cube normalized_coordinate_pullback
    gradedAction graded_cube action_X)
open CycleQ2NativeStructureTraceAction (facePull preimage_face facePull_restrict)
open CycleQ2HodgeTwistRatios (transition)
open CycleQ2HodgeThreefoldTwist
  (twist cocycle chartFrame chartFrame_transition homogeneousSection homogeneousSection_coordinate
    product product_frame)
open CycleQ2SeedSectionSheafLocal (moduleRes)
open CycleQ2WeightedChartTransition (evaluateAlg evaluate_eq_normalized)

variable {K : Type} [Field K] (φ : CoeffRing →+* K) (z : K) (hz : z ^ 3 = 1)

abbrev Face (S : Finset (Fin 4)) := S.inf (coordinateOpen φ)

private theorem coordinate_weight (j : Fin 4) : geometricWeight j.castSucc = 1 := by
  fin_cases j <;> rfl

private abbrev coefficient (S : Finset (Fin 4)) : K →+* Γ(threefold φ,Face φ S) :=
  (secToΓ (toBase φ) (Face φ S)).toRingHom.comp
    (secStrHom (toBase φ) (Face φ S))

private abbrev unit (S : Finset (Fin 4)) (i j : Fin 4) (hi : i ∈ S) (hj : j ∈ S) :=
  transition φ i j (Face φ S) (Finset.inf_le hi) (Finset.inf_le hj)

/-- The coefficient field acts through the original structural section map,
and the original scheme automorphism fixes that map. -/
theorem facePull_coefficient (S : Finset (Fin 4)) (a : K) :
    facePull φ z hz S (coefficient φ S a) = coefficient φ S a := by
  change (secPullback (model_over φ z hz) (preimage_face φ z hz S).ge)
      (algebraMap K (Sec (toBase φ) (Face φ S)) a) =
    algebraMap K (Sec (toBase φ) (Face φ S)) a
  exact (secPullback (model_over φ z hz) (preimage_face φ z hz S).ge).commutes a

private theorem evaluated_ratio (S : Finset (Fin 4)) (i j : Fin 4)
    (hi : i ∈ S) (hj : j ∈ S) :
    evaluateAlg φ i (Face φ S) (Finset.inf_le hi) (X j.castSucc) =
      (unit φ S i j hi hj : Γ(threefold φ,Face φ S)) := by
  have hp : (X j.castSucc : MvPolynomial (Fin 5) K).IsWeightedHomogeneous
      geometricWeight 1 := by
    simpa only [coordinate_weight] using
      isWeightedHomogeneous_X K geometricWeight j.castSucc
  change CycleQ2WeightedChartTransition.evaluate φ i (Face φ S)
    (Finset.inf_le hi) (X j.castSucc) = _
  rw [evaluate_eq_normalized φ i (Face φ S) (Finset.inf_le hi) _ hp]
  rfl

/-- Pullback of an actual transition, on any original coordinate face. -/
theorem transition_pullback (S : Finset (Fin 4)) (i j : Fin 4)
    (hi : i ∈ S) (hj : j ∈ S) :
    facePull φ z hz S (unit φ S i j hi hj : Γ(threefold φ,Face φ S)) =
      coefficient φ S (coordinateScale z j.castSucc * coordinateScale z i.castSucc ^ 2) *
        (unit φ S i j hi hj : Γ(threefold φ,Face φ S)) := by
  rw [← evaluated_ratio φ S i j hi hj]
  change (modelIso φ z hz).hom.appLE (Face φ S) (Face φ S)
      (preimage_face φ z hz S).ge
      (evaluateAlg φ i (Face φ S) (Finset.inf_le hi) (X j.castSucc)) =
    algebraMap K (Sec (toBase φ) (Face φ S))
        (coordinateScale z j.castSucc * coordinateScale z i.castSucc ^ 2) *
      evaluateAlg φ i (Face φ S) (Finset.inf_le hi) (X j.castSucc)
  simpa only [coordinate_weight, pow_one] using
    normalized_coordinate_pullback φ z hz i j.castSucc (Face φ S) (Face φ S)
      (Finset.inf_le hi) (Finset.inf_le hi) (preimage_face φ z hz S).ge

include hz in
private theorem transition_character_cube (i j : Fin 4) :
    (coordinateScale z j.castSucc * coordinateScale z i.castSucc ^ 2) ^ 3 = 1 := by
  rw [mul_pow, coordinateScale_cube z hz, one_mul, ← pow_mul,
    show 2 * 3 = 3 * 2 by decide, pow_mul, coordinateScale_cube z hz, one_pow]

private theorem transition_cube_fixed (S : Finset (Fin 4)) (i j : Fin 4)
    (hi : i ∈ S) (hj : j ∈ S) :
    Units.map (facePull φ z hz S).toMonoidHom (unit φ S i j hi hj ^ (3 : ℕ)) =
      unit φ S i j hi hj ^ (3 : ℕ) := by
  apply Units.ext
  change facePull φ z hz S ((unit φ S i j hi hj : Γ(threefold φ,Face φ S)) ^ 3) =
    (unit φ S i j hi hj : Γ(threefold φ,Face φ S)) ^ 3
  rw [map_pow, transition_pullback, mul_pow, ← map_pow,
    transition_character_cube z hz, map_one, one_mul]

/-- The actual sixth transition power is fixed as a unit, not just modulo a boundary. -/
theorem transition_six_fixed (S : Finset (Fin 4)) (i j : Fin 4)
    (hi : i ∈ S) (hj : j ∈ S) :
    Units.map (facePull φ z hz S).toMonoidHom (unit φ S i j hi hj ^ (6 : ℤ)) =
      unit φ S i j hi hj ^ (6 : ℤ) := by
  change Units.map (facePull φ z hz S).toMonoidHom (unit φ S i j hi hj ^ (6 : ℕ)) =
    unit φ S i j hi hj ^ (6 : ℕ)
  rw [show (6 : ℕ) = 3 * 2 by decide, pow_mul, map_pow, transition_cube_fixed]

/-- The inverse-sixth transition power is fixed by the same original pullback. -/
theorem transition_neg_six_fixed (S : Finset (Fin 4)) (i j : Fin 4)
    (hi : i ∈ S) (hj : j ∈ S) :
    Units.map (facePull φ z hz S).toMonoidHom (unit φ S i j hi hj ^ (-6 : ℤ)) =
      unit φ S i j hi hj ^ (-6 : ℤ) := by
  simpa only [zpow_neg, map_inv] using
    congrArg (fun u : Γ(threefold φ,Face φ S)ˣ => u⁻¹)
      (transition_six_fixed φ z hz S i j hi hj)

private abbrev frame (n : ℤ) (S : Finset (Fin 4)) (i : Fin 4) (hi : i ∈ S) :=
  chartFrame φ n i (Face φ S) (Finset.inf_le hi)

-- This is only the expression in one chosen frame. Independence of the
-- chosen frame is proved below solely for the two stated degrees.
private def pullInFrame (n : ℤ) (S : Finset (Fin 4)) (i : Fin 4) (hi : i ∈ S) :
    Γ(twist φ n,Face φ S) →+ Γ(twist φ n,Face φ S) :=
  (frame φ n S i hi).symm.toAddMonoidHom.comp
    ((facePull φ z hz S).toAddMonoidHom.comp (frame φ n S i hi).toAddMonoidHom)

private theorem pullInFrame_frame (n : ℤ) (S : Finset (Fin 4))
    (i : Fin 4) (hi : i ∈ S) (s : Γ(twist φ n,Face φ S)) :
    frame φ n S i hi (pullInFrame φ z hz n S i hi s) =
      facePull φ z hz S (frame φ n S i hi s) :=
  (frame φ n S i hi).apply_symm_apply _

/-- Pullback on the original positive-sixth twist, expressed in an original chart frame. -/
def positivePull (S : Finset (Fin 4)) (i : Fin 4) (hi : i ∈ S) :
    Γ(twist φ 6,Face φ S) →+ Γ(twist φ 6,Face φ S) :=
  pullInFrame φ z hz 6 S i hi

/-- Pullback on the original negative-sixth twist, expressed in an original chart frame. -/
def negativePull (S : Finset (Fin 4)) (i : Fin 4) (hi : i ∈ S) :
    Γ(twist φ (-6),Face φ S) →+ Γ(twist φ (-6),Face φ S) :=
  pullInFrame φ z hz (-6) S i hi

theorem positivePull_frame (S : Finset (Fin 4)) (i : Fin 4) (hi : i ∈ S)
    (s : Γ(twist φ 6,Face φ S)) :
    chartFrame φ 6 i (Face φ S) (Finset.inf_le hi) (positivePull φ z hz S i hi s) =
      facePull φ z hz S (chartFrame φ 6 i (Face φ S) (Finset.inf_le hi) s) :=
  pullInFrame_frame φ z hz 6 S i hi s

theorem negativePull_frame (S : Finset (Fin 4)) (i : Fin 4) (hi : i ∈ S)
    (s : Γ(twist φ (-6),Face φ S)) :
    chartFrame φ (-6) i (Face φ S) (Finset.inf_le hi) (negativePull φ z hz S i hi s) =
      facePull φ z hz S (chartFrame φ (-6) i (Face φ S) (Finset.inf_le hi) s) :=
  pullInFrame_frame φ z hz (-6) S i hi s

/-- The positive action is semilinear for the actual section-ring pullback. -/
theorem positivePull_smul (S : Finset (Fin 4)) (i : Fin 4) (hi : i ∈ S)
    (a : Γ(threefold φ,Face φ S)) (s : Γ(twist φ 6,Face φ S)) :
    positivePull φ z hz S i hi (a • s) =
      facePull φ z hz S a • positivePull φ z hz S i hi s := by
  apply (frame φ 6 S i hi).injective
  simp only [positivePull_frame, map_smul, smul_eq_mul, map_mul]

/-- The negative action has the same actual scalar pullback. -/
theorem negativePull_smul (S : Finset (Fin 4)) (i : Fin 4) (hi : i ∈ S)
    (a : Γ(threefold φ,Face φ S)) (s : Γ(twist φ (-6),Face φ S)) :
    negativePull φ z hz S i hi (a • s) =
      facePull φ z hz S a • negativePull φ z hz S i hi s := by
  apply (frame φ (-6) S i hi).injective
  simp only [negativePull_frame, map_smul, smul_eq_mul, map_mul]

private theorem pullInFrame_independent (n : ℤ) (S : Finset (Fin 4))
    (i j : Fin 4) (hi : i ∈ S) (hj : j ∈ S)
    (hfixed : Units.map (facePull φ z hz S).toMonoidHom
      (unit φ S i j hi hj ^ n) = unit φ S i j hi hj ^ n)
    (s : Γ(twist φ n,Face φ S)) :
    pullInFrame φ z hz n S i hi s = pullInFrame φ z hz n S j hj s := by
  have hv : facePull φ z hz S
      ((unit φ S i j hi hj ^ n : Γ(threefold φ,Face φ S)ˣ) : Γ(threefold φ,Face φ S)) =
        ((unit φ S i j hi hj ^ n : Γ(threefold φ,Face φ S)ˣ) : Γ(threefold φ,Face φ S)) :=
    congrArg Units.val hfixed
  apply (frame φ n S i hi).injective
  rw [pullInFrame_frame]
  change facePull φ z hz S (chartFrame φ n i (Face φ S) (Finset.inf_le hi) s) =
    chartFrame φ n i (Face φ S) (Finset.inf_le hi) _
  rw [chartFrame_transition φ n i j (Face φ S) (Finset.inf_le hi) (Finset.inf_le hj) s,
    chartFrame_transition φ n i j (Face φ S) (Finset.inf_le hi) (Finset.inf_le hj),
    pullInFrame_frame, map_mul, hv]

/-- The positive-sixth action is independent of the chosen coordinate anchor. -/
theorem positivePull_independent (S : Finset (Fin 4)) (i j : Fin 4)
    (hi : i ∈ S) (hj : j ∈ S) (s : Γ(twist φ 6,Face φ S)) :
    positivePull φ z hz S i hi s = positivePull φ z hz S j hj s :=
  pullInFrame_independent φ z hz 6 S i j hi hj
    (transition_six_fixed φ z hz S i j hi hj) s

/-- The negative-sixth action is independent of the chosen coordinate anchor. -/
theorem negativePull_independent (S : Finset (Fin 4)) (i j : Fin 4)
    (hi : i ∈ S) (hj : j ∈ S) (s : Γ(twist φ (-6),Face φ S)) :
    negativePull φ z hz S i hi s = negativePull φ z hz S j hj s :=
  pullInFrame_independent φ z hz (-6) S i j hi hj
    (transition_neg_six_fixed φ z hz S i j hi hj) s

/-- Inclusion of coordinate sets induces the original open restriction. -/
theorem face_le {S T : Finset (Fin 4)} (hST : S ⊆ T) : Face φ T ≤ Face φ S :=
  Finset.le_inf (fun i hi => Finset.inf_le (hST hi))

private theorem frame_restrict (n : ℤ) (S T : Finset (Fin 4))
    (i : Fin 4) (hi : i ∈ S) (hST : S ⊆ T) (s : Γ(twist φ n,Face φ S)) :
    frame φ n T i (hST hi) (moduleRes (twist φ n) (face_le φ hST) s) =
      (threefold φ).presheaf.map (homOfLE (face_le φ hST)).op (frame φ n S i hi s) :=
  CycleQ2HodgeAtlasLine.coordinate_restrict (cocycle φ n) i (Finset.inf_le hi)
    (face_le φ hST) s

private theorem pullInFrame_restrict (n : ℤ) (S T : Finset (Fin 4))
    (i : Fin 4) (hi : i ∈ S) (hST : S ⊆ T) (s : Γ(twist φ n,Face φ S)) :
    moduleRes (twist φ n) (face_le φ hST) (pullInFrame φ z hz n S i hi s) =
      pullInFrame φ z hz n T i (hST hi) (moduleRes (twist φ n) (face_le φ hST) s) := by
  apply (frame φ n T i (hST hi)).injective
  rw [frame_restrict, pullInFrame_frame, pullInFrame_frame, frame_restrict]
  exact (facePull_restrict φ z hz S T (face_le φ hST) _).symm

/-- The positive-sixth action commutes with actual restriction, even when
the two faces use different coordinate anchors. -/
theorem positivePull_restrict (S T : Finset (Fin 4)) (hST : S ⊆ T)
    (i j : Fin 4) (hi : i ∈ S) (hj : j ∈ T) (s : Γ(twist φ 6,Face φ S)) :
    moduleRes (twist φ 6) (face_le φ hST) (positivePull φ z hz S i hi s) =
      positivePull φ z hz T j hj (moduleRes (twist φ 6) (face_le φ hST) s) := by
  exact (pullInFrame_restrict φ z hz 6 S T i hi hST s).trans
    (positivePull_independent φ z hz T i j (hST hi) hj _)

/-- The negative-sixth action commutes with actual restriction, even when
the two faces use different coordinate anchors. -/
theorem negativePull_restrict (S T : Finset (Fin 4)) (hST : S ⊆ T)
    (i j : Fin 4) (hi : i ∈ S) (hj : j ∈ T) (s : Γ(twist φ (-6),Face φ S)) :
    moduleRes (twist φ (-6)) (face_le φ hST) (negativePull φ z hz S i hi s) =
      negativePull φ z hz T j hj (moduleRes (twist φ (-6)) (face_le φ hST) s) := by
  exact (pullInFrame_restrict φ z hz (-6) S T i hi hST s).trans
    (negativePull_independent φ z hz T i j (hST hi) hj _)

/-- On an actual homogeneous sextic section, the positive action has the
character of its original graded polynomial. This fixes the normalization
of the line-bundle action, including the anchor's sixth power. -/
theorem positivePull_homogeneous_eigen
    (p : MvPolynomial (Fin 5) K) (hp : p.IsWeightedHomogeneous geometricWeight 6)
    (c : K) (hc : CycleQ2SeedCyclicAction.polynomialAction z p = C c * p)
    (S : Finset (Fin 4)) (i : Fin 4) (hi : i ∈ S) :
    positivePull φ z hz S i hi
        (homogeneousSection φ (quotient φ p) (quotient_mem_grade φ p hp) (Face φ S)) =
      coefficient φ S c •
        homogeneousSection φ (quotient φ p) (quotient_mem_grade φ p hp) (Face φ S) := by
  have hi6 : coordinateScale z i.castSucc ^ 6 = 1 := by
    rw [show 6 = 3 * 2 by decide, pow_mul, coordinateScale_cube z hz, one_pow]
  have hx : gradedAction φ z hz (coord φ i.castSucc) =
      quotient φ (C (coordinateScale z i.castSucc)) * coord φ i.castSucc := by
    change quotient φ (CycleQ2SeedCyclicAction.polynomialAction z (X i.castSucc)) = _
    rw [action_X, map_mul]
    rfl
  have hpoly : gradedAction φ z hz (quotient φ p) =
      quotient φ (C c) * quotient φ p := by
    change quotient φ (CycleQ2SeedCyclicAction.polynomialAction z p) = _
    rw [hc, map_mul]
  have he := CycleQ2OrbitProjectiveChart.evaluate_eigen φ (gradedAction φ z hz)
    (CycleQ2LiteralOrbitAction.cyclic_irrelevant_le_map _ (graded_cube φ z hz))
    i p hp (coordinateScale z i.castSucc) c c hx hpoly (by rw [hi6, mul_one])
    (Face φ S) (Face φ S) (Finset.inf_le hi) (Finset.inf_le hi)
    (preimage_face φ z hz S).ge
  apply (frame φ 6 S i hi).injective
  rw [positivePull_frame, map_smul]
  change facePull φ z hz S
      (chartFrame φ 6 i (Face φ S) (Finset.inf_le hi)
        (homogeneousSection φ (quotient φ p) (quotient_mem_grade φ p hp) (Face φ S))) =
    coefficient φ S c * chartFrame φ 6 i (Face φ S) (Finset.inf_le hi)
      (homogeneousSection φ (quotient φ p) (quotient_mem_grade φ p hp) (Face φ S))
  have heval : chartFrame φ 6 i (Face φ S) (Finset.inf_le hi)
      (homogeneousSection φ (quotient φ p) (quotient_mem_grade φ p hp) (Face φ S)) =
    CycleQ2HodgeTwistRatios.normalized φ i (quotient φ p)
      (quotient_mem_grade φ p hp) (Face φ S) (Finset.inf_le hi) :=
    homogeneousSection_coordinate φ (quotient φ p) (quotient_mem_grade φ p hp) i (Face φ S) (Finset.inf_le hi)
  rw [heval]
  change facePull φ z hz S
      (CycleQ2HodgeTwistRatios.normalized φ i (quotient φ p)
        (quotient_mem_grade φ p hp) (Face φ S) (Finset.inf_le hi)) =
    coefficient φ S c *
      CycleQ2HodgeTwistRatios.normalized φ i (quotient φ p)
        (quotient_mem_grade φ p hp) (Face φ S) (Finset.inf_le hi)
  rw [← evaluate_eq_normalized φ i (Face φ S) (Finset.inf_le hi) p hp]
  exact he

/-- Multiplying the two actual pulled sections gives the actual section-ring
pullback of their product in the original degree-zero frame. -/
theorem product_frame_pullback (S : Finset (Fin 4)) (i : Fin 4) (hi : i ∈ S)
    (s : Γ(twist φ (-6),Face φ S)) (t : Γ(twist φ 6,Face φ S)) :
    chartFrame φ 0 i (Face φ S) (Finset.inf_le hi)
        (product φ (-6) 6 0 (by decide) (Face φ S)
          (negativePull φ z hz S i hi s) (positivePull φ z hz S i hi t)) =
      facePull φ z hz S
        (chartFrame φ 0 i (Face φ S) (Finset.inf_le hi)
          (product φ (-6) 6 0 (by decide) (Face φ S) s t)) := by
  rw [product_frame, product_frame, negativePull_frame, positivePull_frame, map_mul]

/-! ## All twisting degrees with the original projective linearization -/

private def coordinateUnit (i : Fin 4) : Kˣ where
  val := coordinateScale z i.castSucc
  inv := coordinateScale z i.castSucc ^ 2
  val_inv := by
    simpa only [← pow_succ'] using coordinateScale_cube z hz i.castSucc
  inv_val := by
    simpa only [← pow_succ] using coordinateScale_cube z hz i.castSucc

private def sectionUnit (S : Finset (Fin 4)) (i : Fin 4) :
    Γ(threefold φ,Face φ S)ˣ :=
  Units.map (coefficient φ S).toMonoidHom (coordinateUnit z hz i)

private theorem sectionUnit_cube (S : Finset (Fin 4)) (i : Fin 4) :
    sectionUnit φ z hz S i ^ (3 : ℕ) = 1 := by
  apply Units.ext
  change coefficient φ S (coordinateScale z i.castSucc) ^ 3 = 1
  rw [← map_pow, coordinateScale_cube z hz, map_one]

private theorem sectionUnit_zpow_val (n : ℤ) (S : Finset (Fin 4)) (i : Fin 4) :
    ((sectionUnit φ z hz S i ^ n : Γ(threefold φ,Face φ S)ˣ) :
      Γ(threefold φ,Face φ S)) =
        coefficient φ S ((coordinateUnit z hz i ^ n : Kˣ) : K) := by
  rw [sectionUnit, ← map_zpow]
  rfl

private theorem transition_units (S : Finset (Fin 4)) (i j : Fin 4)
    (hi : i ∈ S) (hj : j ∈ S) :
    Units.map (facePull φ z hz S).toMonoidHom (unit φ S i j hi hj) =
      sectionUnit φ z hz S j * (sectionUnit φ z hz S i)⁻¹ * unit φ S i j hi hj := by
  apply Units.ext
  change facePull φ z hz S (unit φ S i j hi hj : Γ(threefold φ,Face φ S)) =
    coefficient φ S (coordinateScale z j.castSucc) *
      coefficient φ S (coordinateScale z i.castSucc ^ 2) *
        (unit φ S i j hi hj : Γ(threefold φ,Face φ S))
  rw [transition_pullback, map_mul]

private theorem scaled_transition_power (n : ℤ) (S : Finset (Fin 4)) (i j : Fin 4)
    (hi : i ∈ S) (hj : j ∈ S) :
    sectionUnit φ z hz S i ^ n *
        Units.map (facePull φ z hz S).toMonoidHom (unit φ S i j hi hj ^ n) =
      unit φ S i j hi hj ^ n * sectionUnit φ z hz S j ^ n := by
  rw [map_zpow, transition_units, mul_zpow, mul_zpow, inv_zpow]
  calc
    _ = sectionUnit φ z hz S j ^ n *
        (sectionUnit φ z hz S i ^ n *
          ((sectionUnit φ z hz S i ^ n)⁻¹ * unit φ S i j hi hj ^ n)) := by
      rw [mul_assoc (sectionUnit φ z hz S j ^ n)
        ((sectionUnit φ z hz S i ^ n)⁻¹) (unit φ S i j hi hj ^ n)]
      exact mul_left_comm _ _ _
    _ = sectionUnit φ z hz S j ^ n * unit φ S i j hi hj ^ n := by
      rw [← mul_assoc (sectionUnit φ z hz S i ^ n)
        ((sectionUnit φ z hz S i ^ n)⁻¹) (unit φ S i j hi hj ^ n), mul_inv_cancel, one_mul]
    _ = _ := mul_comm _ _

/-- Pullback of an actual O(n) section includes the n-th power of the
anchor coordinate scale. At anchor zero this factor is z^(2n). -/
def twistPull (n : ℤ) (S : Finset (Fin 4)) (i : Fin 4) (hi : i ∈ S) :
    Γ(twist φ n,Face φ S) →+ Γ(twist φ n,Face φ S) where
  toFun s := (frame φ n S i hi).symm
    (((sectionUnit φ z hz S i ^ n : Γ(threefold φ,Face φ S)ˣ) :
      Γ(threefold φ,Face φ S)) * facePull φ z hz S (frame φ n S i hi s))
  map_zero' := by simp
  map_add' s t := by simp only [map_add, mul_add]

theorem twistPull_frame (n : ℤ) (S : Finset (Fin 4)) (i : Fin 4) (hi : i ∈ S)
    (s : Γ(twist φ n,Face φ S)) :
    chartFrame φ n i (Face φ S) (Finset.inf_le hi) (twistPull φ z hz n S i hi s) =
      coefficient φ S ((coordinateUnit z hz i ^ n : Kˣ) : K) *
        facePull φ z hz S (chartFrame φ n i (Face φ S) (Finset.inf_le hi) s) := by
  change frame φ n S i hi ((frame φ n S i hi).symm _) = _
  rw [LinearEquiv.apply_symm_apply, sectionUnit_zpow_val]

private theorem twistPull_frame_units (n : ℤ) (S : Finset (Fin 4))
    (i : Fin 4) (hi : i ∈ S) (s : Γ(twist φ n,Face φ S)) :
    frame φ n S i hi (twistPull φ z hz n S i hi s) =
      ((sectionUnit φ z hz S i ^ n : Γ(threefold φ,Face φ S)ˣ) :
        Γ(threefold φ,Face φ S)) * facePull φ z hz S (frame φ n S i hi s) :=
  (frame φ n S i hi).apply_symm_apply _

/-- The arbitrary-degree action is independent of the chosen chart anchor.
This is the actual transition identity, including negative twisting degrees. -/
theorem twistPull_independent (n : ℤ) (S : Finset (Fin 4)) (i j : Fin 4)
    (hi : i ∈ S) (hj : j ∈ S) (s : Γ(twist φ n,Face φ S)) :
    twistPull φ z hz n S i hi s = twistPull φ z hz n S j hj s := by
  have hp := congrArg Units.val (scaled_transition_power φ z hz n S i j hi hj)
  apply (frame φ n S i hi).injective
  rw [twistPull_frame_units]
  change _ * facePull φ z hz S
    (chartFrame φ n i (Face φ S) (Finset.inf_le hi) s) =
      chartFrame φ n i (Face φ S) (Finset.inf_le hi) _
  rw [chartFrame_transition φ n i j (Face φ S) (Finset.inf_le hi) (Finset.inf_le hj) s,
    chartFrame_transition φ n i j (Face φ S) (Finset.inf_le hi) (Finset.inf_le hj),
    twistPull_frame_units, map_mul, ← mul_assoc]
  change ((sectionUnit φ z hz S i ^ n : Γ(threefold φ,Face φ S)ˣ) : Γ(threefold φ,Face φ S)) *
      facePull φ z hz S ((unit φ S i j hi hj ^ n : Γ(threefold φ,Face φ S)ˣ) : Γ(threefold φ,Face φ S)) =
    ((unit φ S i j hi hj ^ n : Γ(threefold φ,Face φ S)ˣ) : Γ(threefold φ,Face φ S)) *
      ((sectionUnit φ z hz S j ^ n : Γ(threefold φ,Face φ S)ˣ) : Γ(threefold φ,Face φ S)) at hp
  exact (congrArg (fun r : Γ(threefold φ,Face φ S) =>
    r * facePull φ z hz S (frame φ n S j hj s)) hp).trans (mul_assoc _ _ _)

/-- Semilinearity is for the original automorphism on the section ring. -/
theorem twistPull_smul (n : ℤ) (S : Finset (Fin 4)) (i : Fin 4) (hi : i ∈ S)
    (a : Γ(threefold φ,Face φ S)) (s : Γ(twist φ n,Face φ S)) :
    twistPull φ z hz n S i hi (a • s) =
      facePull φ z hz S a • twistPull φ z hz n S i hi s := by
  apply (frame φ n S i hi).injective
  simp only [twistPull_frame, map_smul, smul_eq_mul, map_mul]
  ring

private theorem coefficient_restrict {S T : Finset (Fin 4)} (hST : S ⊆ T) (a : K) :
    (threefold φ).presheaf.map (homOfLE (face_le φ hST)).op (coefficient φ S a) =
      coefficient φ T a := by
  change secRes (toBase φ) (face_le φ hST)
      (algebraMap K (Sec (toBase φ) (Face φ S)) a) =
    algebraMap K (Sec (toBase φ) (Face φ T)) a
  exact (secRes (toBase φ) (face_le φ hST)).commutes a

private theorem twistPull_restrict_same (n : ℤ) (S T : Finset (Fin 4))
    (hST : S ⊆ T) (i : Fin 4) (hi : i ∈ S) (s : Γ(twist φ n,Face φ S)) :
    moduleRes (twist φ n) (face_le φ hST) (twistPull φ z hz n S i hi s) =
      twistPull φ z hz n T i (hST hi) (moduleRes (twist φ n) (face_le φ hST) s) := by
  apply (frame φ n T i (hST hi)).injective
  rw [frame_restrict φ n S T i hi hST,
    twistPull_frame φ z hz n S i hi, twistPull_frame φ z hz n T i (hST hi),
    frame_restrict φ n S T i hi hST, map_mul, coefficient_restrict φ hST]
  exact congrArg (fun r : Γ(threefold φ,Face φ T) =>
    coefficient φ T ((coordinateUnit z hz i ^ n : Kˣ) : K) * r)
    (facePull_restrict φ z hz S T (face_le φ hST) (frame φ n S i hi s)).symm

/-- The actual module restrictions commute with the action, even when
the two coordinate faces are written with different anchors. -/
theorem twistPull_restrict (n : ℤ) (S T : Finset (Fin 4)) (hST : S ⊆ T)
    (i j : Fin 4) (hi : i ∈ S) (hj : j ∈ T) (s : Γ(twist φ n,Face φ S)) :
    moduleRes (twist φ n) (face_le φ hST) (twistPull φ z hz n S i hi s) =
      twistPull φ z hz n T j hj (moduleRes (twist φ n) (face_le φ hST) s) :=
  (twistPull_restrict_same φ z hz n S T hST i hi s).trans
    (twistPull_independent φ z hz n T i j (hST hi) hj _)

private theorem sectionUnit_six (S : Finset (Fin 4)) (i : Fin 4) :
    sectionUnit φ z hz S i ^ (6 : ℤ) = 1 := by
  change sectionUnit φ z hz S i ^ (6 : ℕ) = 1
  rw [show 6 = 3 * 2 by decide, pow_mul, sectionUnit_cube, one_pow]

theorem twistPull_six (S : Finset (Fin 4)) (i : Fin 4) (hi : i ∈ S)
    (s : Γ(twist φ 6,Face φ S)) :
    twistPull φ z hz 6 S i hi s = positivePull φ z hz S i hi s := by
  apply (frame φ 6 S i hi).injective
  rw [twistPull_frame_units, positivePull_frame, sectionUnit_six, Units.val_one, one_mul]

theorem twistPull_neg_six (S : Finset (Fin 4)) (i : Fin 4) (hi : i ∈ S)
    (s : Γ(twist φ (-6),Face φ S)) :
    twistPull φ z hz (-6) S i hi s = negativePull φ z hz S i hi s := by
  apply (frame φ (-6) S i hi).injective
  rw [twistPull_frame_units, negativePull_frame,
    zpow_neg, sectionUnit_six, inv_one, Units.val_one, one_mul]

/-- The original homogeneous polynomial character is the character of its
actual global twist section in every nonnegative degree. -/
theorem twistPull_homogeneous_eigen (n : ℕ)
    (p : MvPolynomial (Fin 5) K) (hp : p.IsWeightedHomogeneous geometricWeight n)
    (c : K) (hc : CycleQ2SeedCyclicAction.polynomialAction z p = C c * p)
    (S : Finset (Fin 4)) (i : Fin 4) (hi : i ∈ S) :
    twistPull φ z hz n S i hi
        (homogeneousSection φ (quotient φ p) (quotient_mem_grade φ p hp) (Face φ S)) =
      coefficient φ S c •
        homogeneousSection φ (quotient φ p) (quotient_mem_grade φ p hp) (Face φ S) := by
  let d := c * coordinateScale z i.castSucc ^ (2 * n)
  have hscale : coordinateScale z i.castSucc ^ n * d = c := by
    calc
      _ = c * coordinateScale z i.castSucc ^ (n + 2 * n) := by
        dsimp [d]
        rw [pow_add]
        ring
      _ = c := by
        rw [show n + 2 * n = 3 * n by omega, pow_mul,
          coordinateScale_cube z hz, one_pow, mul_one]
  have hx : gradedAction φ z hz (coord φ i.castSucc) =
      quotient φ (C (coordinateScale z i.castSucc)) * coord φ i.castSucc := by
    change quotient φ (CycleQ2SeedCyclicAction.polynomialAction z (X i.castSucc)) = _
    rw [action_X, map_mul]
    rfl
  have hpoly : gradedAction φ z hz (quotient φ p) =
      quotient φ (C c) * quotient φ p := by
    change quotient φ (CycleQ2SeedCyclicAction.polynomialAction z p) = _
    rw [hc, map_mul]
  have he := CycleQ2OrbitProjectiveChart.evaluate_eigen φ (gradedAction φ z hz)
    (CycleQ2LiteralOrbitAction.cyclic_irrelevant_le_map _ (graded_cube φ z hz))
    i p hp (coordinateScale z i.castSucc) c d hx hpoly
    (by rw [mul_comm]; exact hscale)
    (Face φ S) (Face φ S) (Finset.inf_le hi) (Finset.inf_le hi)
    (preimage_face φ z hz S).ge
  have hf : ((coordinateUnit z hz i ^ (n : ℤ) : Kˣ) : K) =
      coordinateScale z i.castSucc ^ n := by
    simp only [zpow_natCast, Units.val_pow_eq_pow_val]
    rfl
  apply (frame φ n S i hi).injective
  rw [twistPull_frame, hf, map_smul, homogeneousSection_coordinate]
  change coefficient φ S (coordinateScale z i.castSucc ^ n) *
      facePull φ z hz S
        (CycleQ2HodgeTwistRatios.normalized φ i (quotient φ p)
          (quotient_mem_grade φ p hp) (Face φ S) (Finset.inf_le hi)) =
    coefficient φ S c *
      CycleQ2HodgeTwistRatios.normalized φ i (quotient φ p)
        (quotient_mem_grade φ p hp) (Face φ S) (Finset.inf_le hi)
  have he' : facePull φ z hz S
      (CycleQ2WeightedChartTransition.evaluate φ i (Face φ S) (Finset.inf_le hi) p) =
    coefficient φ S d *
      CycleQ2WeightedChartTransition.evaluate φ i (Face φ S) (Finset.inf_le hi) p := he
  rw [← evaluate_eq_normalized φ i (Face φ S) (Finset.inf_le hi) p hp, he',
    ← mul_assoc, ← map_mul, hscale]

/-- The original multiplication of twist sections commutes with the actual
projective pullback, with the original integer degrees and anchor scales. -/
theorem twistPull_product (n k m : ℤ) (hm : n + k = m)
    (S : Finset (Fin 4)) (i : Fin 4) (hi : i ∈ S)
    (s : Γ(twist φ n,Face φ S)) (t : Γ(twist φ k,Face φ S)) :
    twistPull φ z hz m S i hi (product φ n k m hm (Face φ S) s t) =
      product φ n k m hm (Face φ S)
        (twistPull φ z hz n S i hi s) (twistPull φ z hz k S i hi t) := by
  apply (frame φ m S i hi).injective
  rw [twistPull_frame_units, product_frame, product_frame,
    twistPull_frame_units, twistPull_frame_units, map_mul]
  have he : ((sectionUnit φ z hz S i ^ m : Γ(threefold φ,Face φ S)ˣ) :
      Γ(threefold φ,Face φ S)) =
    ((sectionUnit φ z hz S i ^ n : Γ(threefold φ,Face φ S)ˣ) :
      Γ(threefold φ,Face φ S)) *
      ((sectionUnit φ z hz S i ^ k : Γ(threefold φ,Face φ S)ˣ) :
        Γ(threefold φ,Face φ S)) := by rw [← hm, zpow_add, Units.val_mul]
  rw [he]
  ring

/-- Multiplication by an original homogeneous eigenpolynomial intertwines
the actual twist actions with precisely that polynomial's character. -/
theorem twistPull_multiply_eigen (n : ℕ)
    (p : MvPolynomial (Fin 5) K) (hp : p.IsWeightedHomogeneous geometricWeight n)
    (c : K) (hc : CycleQ2SeedCyclicAction.polynomialAction z p = C c * p)
    (k m : ℤ) (hm : (n : ℤ) + k = m)
    (S : Finset (Fin 4)) (i : Fin 4) (hi : i ∈ S)
    (s : Γ(twist φ k,Face φ S)) :
    twistPull φ z hz m S i hi
        ((CycleQ2HodgeThreefoldTwist.multiply φ (quotient φ p)
          (quotient_mem_grade φ p hp) k m hm).app (Face φ S) s) =
      coefficient φ S c •
        (CycleQ2HodgeThreefoldTwist.multiply φ (quotient φ p)
          (quotient_mem_grade φ p hp) k m hm).app (Face φ S)
            (twistPull φ z hz k S i hi s) := by
  change twistPull φ z hz m S i hi
      (product φ n k m hm (Face φ S)
        (homogeneousSection φ (quotient φ p) (quotient_mem_grade φ p hp) (Face φ S)) s) = _
  rw [twistPull_product, twistPull_homogeneous_eigen φ z hz n p hp c hc]
  apply (frame φ m S i hi).injective
  change chartFrame φ m i (Face φ S) (Finset.inf_le hi)
      (product φ n k m hm (Face φ S) _ _) =
    chartFrame φ m i (Face φ S) (Finset.inf_le hi)
      (coefficient φ S c • product φ n k m hm (Face φ S) _ _)
  rw [product_frame, map_smul, map_smul, product_frame]
  exact mul_assoc _ _ _

end CycleQ2NativeSixTwistAction
end

#print axioms CycleQ2NativeSixTwistAction.transition_six_fixed
#print axioms CycleQ2NativeSixTwistAction.positivePull_independent
#print axioms CycleQ2NativeSixTwistAction.negativePull_independent
#print axioms CycleQ2NativeSixTwistAction.positivePull_restrict
#print axioms CycleQ2NativeSixTwistAction.negativePull_restrict
#print axioms CycleQ2NativeSixTwistAction.positivePull_homogeneous_eigen
#print axioms CycleQ2NativeSixTwistAction.product_frame_pullback
#print axioms CycleQ2NativeSixTwistAction.twistPull_independent
#print axioms CycleQ2NativeSixTwistAction.twistPull_restrict
#print axioms CycleQ2NativeSixTwistAction.twistPull_six
#print axioms CycleQ2NativeSixTwistAction.twistPull_neg_six
#print axioms CycleQ2NativeSixTwistAction.twistPull_homogeneous_eigen
#print axioms CycleQ2NativeSixTwistAction.twistPull_product
#print axioms CycleQ2NativeSixTwistAction.twistPull_multiply_eigen

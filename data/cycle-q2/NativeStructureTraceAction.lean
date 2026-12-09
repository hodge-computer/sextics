import Proposal.NativeCoordinateFaceAction
import Proposal.GeometricProjectiveCoordinatePullback
import Proposal.GeometricChartSectionPullback
import Proposal.GenericTwistTorusChart

/-!
# The actual cyclic action on the native structure trace

SOURCE-ONLY: not yet elaborated or kernel checked.

The scheme automorphism preserves the four original opens and therefore
their actual section boundary. Its pullback on the specified homogeneous
generator is computed from the published normalized-coordinate formula.
The original boundary-kernel theorem then proves the character of the
native trace on every section. No action on a replacement Laurent model
and no abstract trace-equivariance hypothesis are used.

This proves the structure-trace character. Invariance of the degree-six
de Rham trace additionally needs the character of the actual residue
volume under the same section pullback.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2NativeStructureTraceAction

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite MvPolynomial
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2GenericOrbitAction
  (modelIso model_over model_preimage_coordinate normalized_coordinate_pullback coordinateScale)
open CycleQ2HodgeTwistAnchor (torus torus_le commonCoefficient)
open CycleQ2HodgeTwistRatios (ratio transition)
open CycleQ2HodgeTwistMonomials (monomial units weightTwo)
open CycleQ2HodgeTwistCech (negativeExponent)
open CycleQ2HodgeTwistTorusChart
  (structureTopGenerator structureTopGenerator_fraction structureTopSectionTrace
    structureTopSectionTrace_generator structure_top_boundary_iff_trace_zero)
open CycleQ2HodgeTwistCoordinates (NativeTopFaces nativeTopBoundary)
open CycleQ2GeometricProjectiveHOne (structureAdditiveSheaf)
open CycleQ2WeightedChartTransition
  (evaluateAlg evaluate_eq_normalized evaluate_C evaluate_C_sec)

variable {K : Type} [Field K] (φ : CoeffRing →+* K) (z : K) (hz : z^3 = 1)

private abbrev Face (S : Finset (Fin 4)) := S.inf (coordinateOpen φ)
private abbrev g := (modelIso φ z hz).hom

private theorem stable (S : Finset (Fin 4)) :
    Face φ S ≤ g φ z hz ⁻¹ᵁ Face φ S := (preimage_face φ z hz S).ge

private theorem commonCoefficient_eq_sec (a : K) :
    commonCoefficient φ a = algebraMap K (Sec (toBase φ) (torus φ)) a := by
  have he := evaluate_C_sec φ 0 (torus φ) (torus_le φ 0) a
  change @Eq Γ(threefold φ,torus φ)
    (CycleQ2WeightedChartTransition.evaluate φ 0 (torus φ) (torus_le φ 0) (C a))
    (algebraMap K (Sec (toBase φ) (torus φ)) a) at he
  exact (evaluate_C φ 0 (torus φ) (torus_le φ 0) a).symm.trans he

theorem torusPull_constant (a : K) :
    facePull φ z hz Finset.univ (commonCoefficient φ a) = commonCoefficient φ a := by
  simp only [commonCoefficient_eq_sec]
  change (secPullback (model_over φ z hz) (stable φ z hz Finset.univ))
      (algebraMap K (Sec (toBase φ) (torus φ)) a) =
    algebraMap K (Sec (toBase φ) (torus φ)) a
  exact (secPullback (model_over φ z hz) (stable φ z hz Finset.univ)).commutes a

/-- The five normalized coordinates on the actual chart-zero torus:
`1, x₁/x₀, x₂/x₀, x₃/x₀, w/x₀²`. -/
def coordinate (j : Fin 5) : Γ(threefold φ,torus φ) :=
  evaluateAlg φ 0 (torus φ) (torus_le φ 0) (X j)

def chartCharacter (j : Fin 5) : K := ![1,1,z^2,z,z^2] j

include hz in
private theorem character_formula (j : Fin 5) :
    coordinateScale z j * (coordinateScale z (0 : Fin 4).castSucc ^ 2) ^ geometricWeight j =
      chartCharacter z j := by
  have h4 : z^4 = z := by rw [show 4 = 3+1 by decide,pow_succ,hz,one_mul]
  have h5 : z^5 = z^2 := by rw [show 5 = 3+2 by decide,pow_add,hz,one_mul]
  have h6 : z^6 = 1 := by rw [show 6 = 3*2 by decide,pow_mul,hz,one_pow]
  have h8 : z^8 = z^2 := by rw [show 8 = 6+2 by decide,pow_add,h6,one_mul]
  fin_cases j <;> norm_num [coordinateScale,chartCharacter,geometricWeight,pow_mul] <;>
    ring_nf <;> simp [h4,h5,h6,h8]

/-- The character formula is for the actual scheme pullback, not a
separately defined diagonal operator on normal forms. -/
theorem coordinate_pullback (j : Fin 5) :
    facePull φ z hz Finset.univ (coordinate φ j) =
      commonCoefficient φ (chartCharacter z j) * coordinate φ j := by
  have h := normalized_coordinate_pullback φ z hz 0 j (torus φ) (torus φ)
    (torus_le φ 0) (torus_le φ 0) (stable φ z hz Finset.univ)
  rw [character_formula z hz j] at h
  exact h.trans (congrArg (fun r : Γ(threefold φ,torus φ) => r * coordinate φ j)
    (commonCoefficient_eq_sec φ (chartCharacter z j)).symm)

private theorem coordinate_ratio (a : Fin 4) :
    coordinate φ a.castSucc =
      (transition φ 0 a (torus φ) (torus_le φ 0) (torus_le φ a) : Γ(threefold φ,torus φ)) := by
  have hp : (X a.castSucc : MvPolynomial (Fin 5) K).IsWeightedHomogeneous geometricWeight 1 := by
    simpa only [CycleQ2IncidenceDehomogenizedChart.weight_castSucc] using
      isWeightedHomogeneous_X K geometricWeight a.castSucc
  change CycleQ2WeightedChartTransition.evaluate φ 0 (torus φ) (torus_le φ 0) (X a.castSucc) = _
  rw [evaluate_eq_normalized φ 0 (torus φ) (torus_le φ 0) _ hp]
  rfl

private theorem coordinate_weightTwo : coordinate φ 4 = weightTwo φ (torus φ) (torus_le φ) 0 := by
  have hp : (X (4 : Fin 5) : MvPolynomial (Fin 5) K).IsWeightedHomogeneous geometricWeight 2 :=
    isWeightedHomogeneous_X K geometricWeight 4
  change CycleQ2WeightedChartTransition.evaluate φ 0 (torus φ) (torus_le φ 0) (X 4) = _
  rw [evaluate_eq_normalized φ 0 (torus φ) (torus_le φ 0) _ hp]
  rfl

private abbrev u (a : Fin 4) := transition φ 0 a (torus φ) (torus_le φ 0) (torus_le φ a)

theorem ratio_pullback (a : Fin 4) :
    facePull φ z hz Finset.univ (u φ a : Γ(threefold φ,torus φ)) =
      commonCoefficient φ (chartCharacter z a.castSucc) * (u φ a : Γ(threefold φ,torus φ)) := by
  rw [← coordinate_ratio φ a]
  exact coordinate_pullback φ z hz a.castSucc

theorem weightTwo_pullback :
    facePull φ z hz Finset.univ (weightTwo φ (torus φ) (torus_le φ) 0) =
      commonCoefficient φ (z^2) * weightTwo φ (torus φ) (torus_le φ) 0 := by
  rw [← coordinate_weightTwo φ]
  exact coordinate_pullback φ z hz 4

private def denominator : Γ(threefold φ,torus φ)ˣ :=
  u φ 0 * u φ 1 * u φ 2 * u φ 3

private theorem denominator_pullback :
    facePull φ z hz Finset.univ (denominator φ : Γ(threefold φ,torus φ)) = denominator φ := by
  have hc : commonCoefficient φ z ^ 3 = 1 := by rw [← map_pow,hz,map_one]
  simp only [denominator,Units.val_mul,map_mul,ratio_pullback]
  norm_num [chartCharacter,map_pow]
  ring_nf
  rw [hc]
  ring

private theorem negative_units :
    units φ (torus φ) (torus_le φ) 0 negativeExponent = (denominator φ)⁻¹ := by
  simp [units,negativeExponent,denominator,u,Fin.prod_univ_succ,mul_assoc,mul_comm,mul_left_comm]
  have hr (a b c : Γ(threefold φ,torus φ)ˣ) : a * (b * c) = c * (b * a) := by
    ac_rfl
  exact hr _ _ _

private theorem denominator_monomial :
    (denominator φ : Γ(threefold φ,torus φ)) *
        monomial φ (torus φ) (torus_le φ) 0 2 negativeExponent =
      weightTwo φ (torus φ) (torus_le φ) 0 ^ 2 := by
  rw [CycleQ2HodgeTwistMonomials.monomial,negative_units]
  change (denominator φ : Γ(threefold φ,torus φ)) *
    ((↑(denominator φ)⁻¹ : Γ(threefold φ,torus φ)) *
      weightTwo φ (torus φ) (torus_le φ) 0 ^ (2 : ℕ)) = _
  calc
    _ = ((denominator φ * (denominator φ)⁻¹ : Γ(threefold φ,torus φ)ˣ) :
      Γ(threefold φ,torus φ)) * weightTwo φ (torus φ) (torus_le φ) 0 ^ 2 := by
      rw [Units.val_mul,mul_assoc]
    _ = _ := by simp

/-- Pullback of the exact homogeneous fraction used to normalize the
original native trace. Its character is `z`, including the chart frame. -/
theorem negative_monomial_pullback :
    facePull φ z hz Finset.univ
        (monomial φ (torus φ) (torus_le φ) 0 2 negativeExponent) =
      commonCoefficient φ z * monomial φ (torus φ) (torus_le φ) 0 2 negativeExponent := by
  apply (denominator φ).isUnit.mul_left_cancel
  have hc : commonCoefficient φ z ^ 4 = commonCoefficient φ z := by
    rw [← map_pow,show 4 = 3+1 by decide,pow_succ,hz,one_mul]
  calc
    _ = facePull φ z hz Finset.univ
        ((denominator φ : Γ(threefold φ,torus φ)) *
          monomial φ (torus φ) (torus_le φ) 0 2 negativeExponent) := by
      rw [map_mul,denominator_pullback]
    _ = commonCoefficient φ z * weightTwo φ (torus φ) (torus_le φ) 0 ^ 2 := by
      rw [denominator_monomial,map_pow,weightTwo_pullback,mul_pow,map_pow,← pow_mul]
      norm_num
      rw [hc]
    _ = _ := by rw [← denominator_monomial]; ring

variable (h : IsUnit (φ vertexCoefficient))

theorem generator_pullback (a : K) :
    facePull φ z hz Finset.univ (structureTopGenerator φ h a) =
      structureTopGenerator φ h (z*a) := by
  rw [structureTopGenerator_fraction,structureTopGenerator_fraction,map_mul,
    torusPull_constant,negative_monomial_pullback,map_mul]
  ring

private abbrev F := structureAdditiveSheaf (threefold φ)

def pullFaces (c : NativeTopFaces (F := F φ) (U := coordinateOpen φ)) :
    NativeTopFaces (F := F φ) (U := coordinateOpen φ) :=
  fun i => facePull φ z hz (Finset.univ.erase i) (c i)

/-- Naturality is proved for the original four-face boundary itself. -/
theorem boundary_pullback (c : NativeTopFaces (F := F φ) (U := coordinateOpen φ)) :
    facePull φ z hz Finset.univ (nativeTopBoundary c) =
      nativeTopBoundary (pullFaces φ z hz c) := by
  have hm (a b c d : Γ(threefold φ,torus φ)) :
      facePull φ z hz Finset.univ (a - b + c - d) =
        facePull φ z hz Finset.univ a - facePull φ z hz Finset.univ b +
          facePull φ z hz Finset.univ c - facePull φ z hz Finset.univ d := by
    rw [map_sub,map_add,map_sub]
  refine (hm _ _ _ _).trans ?_
  have hr (i : Fin 4) :
      facePull φ z hz Finset.univ
        (CycleQ2GeometricSheafLocalIso.res (F φ)
          (CycleQ2HodgeTwistAnchor.torus_le_face φ (Finset.univ.erase i)) (c i)) =
      CycleQ2GeometricSheafLocalIso.res (F φ)
        (CycleQ2HodgeTwistAnchor.torus_le_face φ (Finset.univ.erase i))
        (facePull φ z hz (Finset.univ.erase i) (c i)) :=
    facePull_restrict φ z hz (Finset.univ.erase i) Finset.univ
      (CycleQ2HodgeTwistAnchor.torus_le_face φ (Finset.univ.erase i)) (c i)
  exact congrArg₂ (fun a b : Γ(threefold φ,torus φ) => a - b)
    (congrArg₂ (fun a b : Γ(threefold φ,torus φ) => a + b)
      (congrArg₂ (fun a b : Γ(threefold φ,torus φ) => a - b) (hr 0) (hr 1))
      (hr 2)) (hr 3)

/-- The trace character on every actual torus section follows from its
proved boundary kernel and the computed specified generator. -/
theorem structureTrace_pullback (s : Γ(threefold φ,torus φ)) :
    structureTopSectionTrace φ h (facePull φ z hz Finset.univ s) =
      z * structureTopSectionTrace φ h s := by
  let a := structureTopSectionTrace φ h s
  have he : structureTopSectionTrace φ h (s - structureTopGenerator φ h a) = 0 := by
    rw [map_sub,structureTopSectionTrace_generator]
    exact sub_self _
  obtain ⟨c,hc⟩ := (structure_top_boundary_iff_trace_zero φ h _).mpr he
  have hb : structureTopSectionTrace φ h
      (facePull φ z hz Finset.univ (s - structureTopGenerator φ h a)) = 0 := by
    rw [← hc,boundary_pullback]
    exact (structure_top_boundary_iff_trace_zero φ h _).mp ⟨pullFaces φ z hz c,rfl⟩
  rw [map_sub,map_sub,generator_pullback,structureTopSectionTrace_generator] at hb
  exact sub_eq_zero.mp hb

end CycleQ2NativeStructureTraceAction

#print axioms CycleQ2NativeStructureTraceAction.coordinate_pullback
#print axioms CycleQ2NativeStructureTraceAction.structureTrace_pullback


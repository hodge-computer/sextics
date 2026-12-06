import Proposal.GeometricMonicGenericSupport
import Proposal.GeometricFirstSpatialVertex
import Proposal.GeometricWeightedVertexOrientation

/-! The first projective double-pole vertex equals the existing affine frame form. -/
noncomputable section
namespace CycleQ2NativeDoublePoleVertex

open MvPolynomial KaehlerDifferential
open CycleQ2WeightedHorizontal CycleQ2DoublePoleWeights
open CycleQ2MonicWeightedAffineEquation (chart Coeff)
open CycleQ2GenericWeightedSpatialDenominator (universalAffine)
open CycleQ2MonicGenericAmbientChart (K)
open CycleQ2UniversalWeightedDeRham (W)
open CycleQ2IncidenceNormalForm (normalizedFullSextic FullSexticTailIndex)
open CycleQ2NormalWeightedCotangent (A)
open CycleQ2NativeNormalFunctionField (toField)
open CycleQ2NativeNormalResidue (Patch)
open CycleQ2NativeFrameResidue (patchPolynomial spatialNormal polynomialValue coefficient freeVolume)
open CycleQ2WeightedPoleJets (normalNumerator normalNumerator_succ normalNumerator_zero)

abbrev poly := MvPolynomial (Fin 5) Coeff
abbrev generic (p : poly) := MvPolynomial.map (algebraMap Coeff K) p
abbrev sextic : poly := normalizedFullSextic (fun e : FullSexticTailIndex => (X e : Coeff))

private theorem value_C (c : Coeff) :
    polynomialValue (C c) = algebraMap K A (algebraMap Coeff K c) := by
  apply IsFractionRing.injective A W
  change toField (polynomialValue (C c)) = toField (algebraMap K A (algebraMap Coeff K c))
  rw [CycleQ2NativeFrameResidue.polynomialValue_field, toField.commutes,
    CycleQ2WeightedPoleJets.coefficient_fieldValue]

variable (g : A)
local notation "S" => Patch (g * spatialNormal)

def coords : Fin 5 → S := Fin.cases 1 (fun i => patchPolynomial g (X i))

theorem native_eval (p : poly) :
    aeval (coords g) (generic p) = patchPolynomial g (chart p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hC : chart (C c : poly) = C c := by simp [chart]
    rw [hC, generic, MvPolynomial.map_C, aeval_C]
    change _ = algebraMap A S (polynomialValue (C c))
    rw [value_C, ← IsScalarTower.algebraMap_apply K A S]
  | add p q hp hq => simpa only [generic, map_add] using congrArg₂ (· + ·) hp hq
  | mul_X p j hp =>
    simp only [generic, map_mul, MvPolynomial.map_X, aeval_X]
    rw [hp]
    congr 1
    refine Fin.cases ?_ (fun i => ?_) j <;> simp [coords, chart]

private theorem normal_unit : IsUnit (patchPolynomial g (pderiv 0 universalAffine)) := by
  have h : IsUnit (algebraMap A S (g * spatialNormal)) := IsLocalization.Away.algebraMap_isUnit _
  rw [map_mul] at h
  exact isUnit_of_mul_isUnit_right h

def inverseNormal : S := ↑(normal_unit g).unit⁻¹

private theorem inverseNormal_spec : inverseNormal g * patchPolynomial g (pderiv 0 universalAffine) = 1 :=
  (normal_unit g).val_inv_mul

/-- After dehomogenizing the generic sextic, the actual homogeneous normal
vertex is the precise form used for every first-column native frame numerator. -/
theorem vertex_eq_frame (p : poly) :
    vertex (coords g) (generic sextic) (generic p) 1 (inverseNormal g) •
      chartForm K sexticWeight (coords g) 0 [2,3,4] =
        coefficient g 1 (chart p) • freeVolume g := by
  have commute (q : poly) : pderiv 1 (generic q) = generic (pderiv 1 q) := by
    exact pderiv_map
  have chartDiff (q : poly) : chart (pderiv 1 q) = pderiv 0 (chart q) :=
    (CycleQ2WeightedAffineChartJets.pderiv_chart 0 q).symm
  have hN : inverseNormal g * aeval (coords g) (pderiv 1 (generic sextic)) = 1 := by
    rw [commute, native_eval, chartDiff]; exact inverseNormal_spec g
  rw [CycleQ2FirstSpatialVertex.vertex_eq (coords g) rfl _ _ _ hN]
  congr 1
  simp only [commute, native_eval, chartDiff]
  change _ = patchPolynomial g (normalNumerator 1 (chart p)) * (inverseNormal g)^3
  rw [normalNumerator_succ 0, normalNumerator_zero]
  simp only [HoldoutConstruction.integerPartial_apply, Nat.mul_zero, Nat.zero_add, Nat.cast_one,
    one_mul, map_sub, map_mul]
  rfl

/-- This is the signed vertex in the global scheme cocycle for the first
normal index. The inverse selected by a restriction of sections may be used directly. -/
theorem canonical_vertex_eq_frame (p : poly) (a : S)
    (ha : a * patchPolynomial g (pderiv 0 universalAffine) = 1) :
    CycleQ2WeightedVertexOrientation.vertexForm K CycleQ2GeometricIncidenceProj.geometricWeight
      (coords g) (generic sextic) (generic p) 1 a = coefficient g 1 (chart p) • freeVolume g := by
  have hi : patchPolynomial g (pderiv 0 universalAffine) * inverseNormal g = 1 :=
    (mul_comm _ _).trans (inverseNormal_spec g)
  have h : a = inverseNormal g := left_inv_eq_right_inv ha hi
  subst a
  exact vertex_eq_frame g p

/-- In the actual hypersurface field this is the normalized residue used
by the pole presentation on the first 33 basis columns. -/
theorem vertex_field (p : poly) (hs : g * spatialNormal ≠ 0) :
    CycleQ2WeightedRationalRestriction.evaluate (CycleQ2NativeNormalResidue.evaluatePatch _ hs) 3
      (vertex (coords g) (generic sextic) (generic p) 1 (inverseNormal g) •
        chartForm K sexticWeight (coords g) 0 [2,3,4]) =
        CycleQ2WeightedPoleJets.normalizedFiberResidue 1 (chart p) •
          CycleQ2WeightedCoordinateExterior.volume CycleQ2UniversalWeightedDeRham.coordinateBasis := by
  let e := CycleQ2WeightedRationalRestriction.evaluate (CycleQ2NativeNormalResidue.evaluatePatch _ hs) 3
  refine (congrArg e (vertex_eq_frame g p)).trans ?_
  exact (e.map_smulₛₗ _ _).trans (congrArg₂
    (fun (a : W) (v : CycleQ2WeightedCoordinateExterior.Form K W 3) => a • v)
    (CycleQ2NativeFrameResidue.coefficient_field g hs 1 (chart p))
    (CycleQ2NativeFrameResidue.freeVolume_field g hs))

end CycleQ2NativeDoublePoleVertex

#print axioms CycleQ2NativeDoublePoleVertex.canonical_vertex_eq_frame
#print axioms CycleQ2NativeDoublePoleVertex.vertex_field

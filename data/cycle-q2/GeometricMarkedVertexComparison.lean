import Proposal.GeometricMarkedPivotComparison
import Proposal.GeometricMarkedNormalOrientation
import Proposal.GeometricLiteralThreefoldCartanEdge
import Proposal.GeometricLiteralThreefoldExteriorDerivative
import Proposal.GeometricUniversalWeightedDeRham


/-!
The homogeneous three-form and the marked native vertex differ by the exterior derivative of the same two-form used on the edges.

Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md.
-/

noncomputable section
namespace CycleQ2MarkedHomogeneousLifts
open CycleQ2MarkedPivotAlgebra (chartEval pivotDerivative)
open CycleQ2LiteralThreefoldChartLift renaming homogeneousPivot → lift
open CycleQ2MarkedNormalRegularity (restrict_forms_injective wPolynomial map_regular_localization w_regular)
open MvPolynomial HodgeComputer.CechDeRham KaehlerDifferential
open CycleQ2GeometricIncidenceProj CycleQ2GeometricLiteralDirection
open CycleQ2IncidenceDehomogenizedChart CycleQ2IncidenceChartDerivatives CycleQ2IncidenceEquations
open CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralThreefoldKodairaSpencer
  CycleQ2LiteralThreefoldChartLift CycleQ2LiteralThreefoldResidueCoordinates
  CycleQ2LiteralThreefoldLiftTransition CycleQ2LiteralThreefoldLiftDifference
  CycleQ2LiteralThreefoldTestEdges CycleQ2LiteralThreefoldResidueChartMaps
  CycleQ2LiteralThreefoldTestGauge CycleQ2LiteralThreefoldTestClass
  CycleQ2WeightedCechEdges CycleQ2LiteralAbelJacobiEquations
  CycleQ2LiteralThreefoldResidueMinors CycleQ2LiteralThreefoldResidueFrame
  CycleQ2LiteralThreefoldCartan CycleQ2LiteralThreefoldVolumeVariationPatch
  CycleQ2LiteralThreefoldVolumeVariationEvaluation CycleQ2MarkedNormalOrientation
  CycleQ2LiteralThreefoldCartanEdge CycleQ2LiteralThreefoldCartanLift
  CycleQ2LiteralThreefoldSurfaceNormal CycleQ2ExteriorSectionNaturality
  CycleQ2LiteralThreefoldDeformedCocycle CycleQ2WeightedVertexOrientation
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S : Type} [CommRing S] [Algebra ℂ S]

private def nativeDifferential (B : Module.Basis (Fin 3) S (KaehlerDifferential ℂ S)) :
    deRhamModule ℂ S 2 →+ deRhamModule ℂ S 3 where
  toFun := exteriorD2 B
  map_zero' := by simp [exteriorD2]
  map_add' x y := by simp [exteriorD2, Finset.sum_add_distrib, add_smul]

theorem chart_differential_eq (B : Module.Basis (Fin 3) S (KaehlerDifferential ℂ S))
    (u : Fin 3 → S) (hu : ∀ i, B i = D ℂ S (u i)) (η : deRhamModule ℂ S 2) :
    deRhamDiff ℂ S 2 η = exteriorD2 B η := by
  have e := CycleQ2WeightedCoordinateExterior.twoFormMap_ext B u hu
    (deRhamDiff ℂ S 2).toAddMonoidHom (nativeDifferential B) (fun a b c => ?_)
  · exact DFunLike.congr_fun e η
  · change deRhamDiff ℂ S 2 (a • exteriorPower.ιMulti S 2 (D ℂ S ∘ ![b,c])) =
      exteriorD2 B (a • exteriorPower.ιMulti S 2 (D ℂ S ∘ ![b,c]))
    have hh := CycleQ2LiteralThreefoldExteriorDerivative.exteriorD2_exact_wedge B u hu a b c
    have eq2 : D ℂ S ∘ ![b,c] = ![D ℂ S b,D ℂ S c] := by funext n; fin_cases n <;> rfl
    rw [eq2, hh]
    apply Subtype.ext
    change deRhamTotalDiff ℂ S (a • ExteriorAlgebra.ιMulti S 2 _) = ExteriorAlgebra.ιMulti S 3 _
    simp [ExteriorAlgebra.ιMulti_apply, Algebra.smul_def, deRhamTotalDiff_mul, Function.comp_def, Matrix.vecTail]

theorem weight_two_unit (i : Fin 4) : gradientUnit i none (patchMap i 0) (normalInverse i 0) := by
  change _ * chartEval i _ (pivotDerivative i none (seedF i)) = 1
  simp only [pivotDerivative, shiftDerivative, zero_smul, add_zero]
  exact (IsLocalization.Away.algebraMap_isUnit (S := Patch i 0) (gradient i 0)).val_inv_mul

theorem w_lift_eq_normal (i : Fin 4) :
    lift i none (patchMap i 0) (normalInverse i 0) (weight_two_unit i) = normalLift i 0 := by
  apply lift_ext
  funext a
  apply TrivSqZeroExt.ext
  · rfl
  · change normalInverse i 0 * _ * chartEval i _ (pivotDerivative i none (X a)) =
        normalInverse i 0 * _ * _
    simp only [pivotDerivative, shiftDerivative, zero_smul, add_zero]
    rfl

theorem w_gauge_primitive (i : Fin 4) :
    gauge i none (patchMap i 0) (normalInverse i 0) (weight_two_unit i) =
      (-1 : Patch i 0)^i.val • normalPrimitive i 0 := by
  let f := patchMap i 0
  have hh := contraction_eq_value (Submonoid.powers (gradient i 0))
    (canonical i f) (normalLift i 0) (canonical_liesOver i f) (normalLift_liesOver i 0)
  rw [orientedVolume, map_smulₛₗ, map_pow, map_neg, map_one, map_smul] at hh
  exact (show gauge i none f _ (weight_two_unit i) = value (canonical i f) (normalLift i 0)
    (fun a => (canonical_liesOver i f a).trans (normalLift_liesOver i 0 a).symm) from by
      unfold gauge
      generalize_proofs
      congr 1
      exact w_lift_eq_normal i).trans hh.symm

theorem actual_w_vertex (i : Fin 4) :
    -(exteriorDifferentialMap (patchMap i 0) 3 (chartThreeForm i)) =
      vertexForm ℂ geometricWeight (fixedCoordinates i) (smoothF (57 : ℂ) Complex.I)
          ambientTest (Fin.last 4) (normalInverse i 0) -
        deRhamDiff ℂ (Patch i 0) 2 (gauge i none (patchMap i 0) _ (weight_two_unit i)) := by
  have h := fixed_test_vertex_gauge i
  rw [w_gauge_primitive]
  have hD := chart_differential_eq (basis i 0) _ (basis_apply i 0) (normalPrimitive i 0)
  have hsign : deRhamDiff ℂ (Patch i 0) 2 ((-1 : Patch i 0)^i.val • normalPrimitive i 0) =
      (-1 : Patch i 0)^i.val • exteriorD2 (basis i 0) (normalPrimitive i 0) := by
    rw [← hD]
    rcases neg_one_pow_eq_or (R := Patch i 0) i.val with h | h
    · rw [h,one_smul,one_smul]
    · rw [h, show (-1 : Patch i 0) • normalPrimitive i 0 = -(normalPrimitive i 0) from neg_one_smul (Patch i 0) (normalPrimitive i 0),
        map_neg, show (-1 : Patch i 0) • deRhamDiff ℂ (Patch i 0) 2 (normalPrimitive i 0) =
          -(deRhamDiff ℂ (Patch i 0) 2 (normalPrimitive i 0)) from neg_one_smul (Patch i 0) (deRhamDiff ℂ (Patch i 0) 2 (normalPrimitive i 0))]
  rw [hsign]
  exact (sub_eq_iff_eq_add.mp h).trans (by abel)

end CycleQ2MarkedHomogeneousLifts
#print axioms CycleQ2MarkedHomogeneousLifts.actual_w_vertex

noncomputable section
namespace CycleQ2MarkedHomogeneousLifts
open CycleQ2MarkedPivotAlgebra (chartEval pivotDerivative)
open CycleQ2LiteralThreefoldChartLift renaming homogeneousPivot → lift
open CycleQ2MarkedNormalRegularity (restrict_forms_injective wPolynomial map_regular_localization w_regular)
open CycleQ2GeometricAffineOverlap
open MvPolynomial HodgeComputer.CechDeRham KaehlerDifferential
open CycleQ2GeometricIncidenceProj CycleQ2GeometricLiteralDirection
open CycleQ2IncidenceDehomogenizedChart CycleQ2IncidenceChartDerivatives CycleQ2IncidenceEquations
open CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralThreefoldKodairaSpencer
  CycleQ2LiteralThreefoldChartLift CycleQ2LiteralThreefoldResidueCoordinates
  CycleQ2LiteralThreefoldLiftTransition CycleQ2LiteralThreefoldLiftDifference
  CycleQ2LiteralThreefoldTestEdges CycleQ2LiteralThreefoldResidueChartMaps
  CycleQ2LiteralThreefoldTestGauge CycleQ2LiteralThreefoldTestClass
  CycleQ2WeightedCechEdges CycleQ2LiteralAbelJacobiEquations
  CycleQ2LiteralThreefoldResidueMinors CycleQ2LiteralThreefoldResidueFrame
  CycleQ2LiteralThreefoldCartan CycleQ2LiteralThreefoldVolumeVariationPatch
  CycleQ2LiteralThreefoldVolumeVariationEvaluation CycleQ2MarkedNormalOrientation
  CycleQ2LiteralThreefoldCartanEdge CycleQ2LiteralThreefoldCartanLift
  CycleQ2LiteralThreefoldSurfaceNormal CycleQ2ExteriorSectionNaturality
  CycleQ2LiteralThreefoldDeformedCocycle CycleQ2WeightedVertexOrientation
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S : Type} [CommRing S] [Algebra ℂ S]

variable {U : Type} [CommRing U] [Algebra ℂ U]

theorem map_three (h : S →ₐ[ℂ] U) (ω : deRhamModule ℂ S 3) :
    deRhamMap h 3 ω = exteriorDifferentialMap h 3 ω := by
  let E := exteriorDifferentialMap h 3
  let A := exteriorPower.ιMulti S 3 '' {v : Fin 3 → Ω[S⁄ℂ] | Set.range v ⊆ Set.range (D ℂ S)}
  have hA : Submodule.span S A = ⊤ := exteriorPower.ιMulti_span_of_span S 3 Ω[S⁄ℂ] (span_range_derivation ℂ S)
  have hω : ω ∈ Submodule.span S A := hA.symm ▸ Submodule.mem_top
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    choose a ha using (fun b : Fin 3 => hv (Set.mem_range_self b))
    have he : v = D ℂ S ∘ a := funext (fun b => (ha b).symm)
    rw [he, exteriorDifferentialMap_wedge]
    apply Subtype.ext
    change deRhamAlgMap h (ExteriorAlgebra.ιMulti S 3 (D ℂ S ∘ a)) = ExteriorAlgebra.ιMulti U 3 _
    simp [ExteriorAlgebra.ιMulti_apply, Function.comp_def, Matrix.vecTail, kaehlerMap_D, differentialMap_D]
  | zero => exact (deRhamMap h 3).map_zero.trans E.map_zero.symm
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul a x _ hx => rw [deRhamMap_smul, map_smulₛₗ, hx]; rfl


/-- The normalized vertex on the original weight-two chart persists under any algebra map. -/
theorem vertex_on_w (i : Fin 4) (f : T i →ₐ[ℂ] S) (u : S) (hu : gradientUnit i none f u) :
    -(deRhamMap f 3 (chartThreeForm i)) =
      vertexForm ℂ geometricWeight (fun j => physical i f (X j)) (smoothF (57 : ℂ) Complex.I)
        ambientTest (Fin.last 4) u - deRhamDiff ℂ S 2 (gauge i none f u hu) := by
  have hfg : u * f (gradient i 0) = 1 := by
    change u * chartEval i f (pderiv none (seedF i)) = 1
    simpa only [gradientUnit, pivotDerivative, shiftDerivative, zero_smul, add_zero] using hu
  let hv := isUnit_iff_exists_inv'.mpr ⟨u,hfg⟩
  let h : Patch i 0 →ₐ[ℂ] S := IsLocalization.Away.liftAlgHom (gradient i 0) (f := f) hv
  have hf : h.comp (patchMap i 0) = f := by
    apply AlgHom.ext
    intro r
    exact IsLocalization.Away.lift_eq (S := Patch i 0) (g := f.toRingHom) _ hv r
  have he : h (normalInverse i 0) = u := by
    have ha := gradientUnit_map h i none (patchMap i 0) _ (weight_two_unit i)
    rw [hf] at ha
    calc
      _ = h (normalInverse i 0) * (u * chartEval i f (pivotDerivative i none (seedF i))) := by rw [hu,mul_one]
      _ = u * (h (normalInverse i 0) * chartEval i f (pivotDerivative i none (seedF i))) := by ring
      _ = u := by rw [ha,mul_one]
  have ex : h ∘ fixedCoordinates i = fun j => physical i f (X j) := by
    rw [← hf]; rfl
  have e := congrArg (deRhamMap h 3) (actual_w_vertex i)
  rw [map_neg,←map_three,←LinearMap.comp_apply,←deRhamMap_comp,hf,map_sub,vertexForm_map,
    deRhamMap_diff, gauge_map, ex] at e
  simpa only [hf,he] using e

abbrev correctedVertex (i : Fin 4) (a : Option (Fin 3)) (f : T i →ₐ[ℂ] S) (u : S)
    (hu : gradientUnit i a f u) :=
  vertexForm ℂ geometricWeight (fun j => physical i f (X j)) (smoothF (57 : ℂ) Complex.I)
    ambientTest (chartIndex i a) u - deRhamDiff ℂ S 2 (gauge i a f u hu)

theorem correctedVertex_map (h : S →ₐ[ℂ] U) (i : Fin 4) (a : Option (Fin 3)) (f : T i →ₐ[ℂ] S)
    (u : S) (hu : gradientUnit i a f u) :
    deRhamMap h 3 (correctedVertex i a f u hu) =
      correctedVertex i a (h.comp f) (h u) (gradientUnit_map h i a f u hu) := by
  unfold correctedVertex
  rw [map_sub, vertexForm_map, deRhamMap_diff, gauge_map]
  rfl

omit [Algebra ℂ S] in
private theorem inverse_of_unit {d u : S} (hu : u*d=1) : Ring.inverse d = u := by
  have hh := Ring.inverse_mul_cancel d (isUnit_iff_exists_inv'.mpr ⟨u,hu⟩)
  calc
    _ = Ring.inverse d * (u*d) := by rw [hu,mul_one]
    _ = u*(Ring.inverse d*d) := by ring
    _ = u := by rw [hh,mul_one]

private theorem vertex_dense [Algebra.FormallySmooth ℂ S] (i : Fin 4) (a : Option (Fin 3))
    (f : T i →ₐ[ℂ] S) (u : S) (hu : gradientUnit i a f u) (hr : IsRegular (f (q i (wPolynomial i)))) :
    -(deRhamMap f 3 (chartThreeForm i)) = correctedVertex i a f u hu := by
  let d := physicalPartial i f (Fin.last 4)
  let B := Localization.Away d
  let h := IsScalarTower.toAlgHom ℂ S B
  let v n := Ring.inverse (physicalPartial i (h.comp f) n)
  have hr' : IsRegular d := by
    change IsRegular (physicalPartial i f (Fin.last 4))
    rw [physicalPartial_w]
    exact regular_three.mul (hr.pow 2)
  have hw := (physical_gradientUnit i none (h.comp f) (v (Fin.last 4))).mpr
    (Ring.inverse_mul_cancel _ (IsLocalization.Away.algebraMap_isUnit (S := B) d))
  have ha := gradientUnit_map h i a f u hu
  have e : v (chartIndex i a) = h u := inverse_of_unit ((physical_gradientUnit i a (h.comp f) _).mp ha)
  have hv : gradientUnit i a (h.comp f) (v (chartIndex i a)) := e.symm ▸ ha
  have he := vertex_discrepancy i a (h.comp f) v hv hw
  change correctedVertex i a (h.comp f) _ hv = correctedVertex i none (h.comp f) _ hw at he
  have he' := (vertex_on_w i (h.comp f) _ hw).trans he.symm
  apply restrict_forms_injective ℂ S B d hr' 3
  rw [map_neg,←LinearMap.comp_apply,←deRhamMap_comp,correctedVertex_map]
  simpa only [e] using he'

theorem all_native_vertices (i : Fin 4) (a : Option (Fin 3)) (f : T i →ₐ[ℂ] S)
    (u : S) (hu : gradientUnit i a f u) :
    -(deRhamMap f 3 (chartThreeForm i)) = correctedVertex i a f u hu := by
  let R := T i
  let d := physicalPartial i (AlgHom.id ℂ R) (chartIndex i a)
  let Z := Localization.Away d
  let m := IsScalarTower.toAlgHom ℂ R Z
  let v := Ring.inverse (m d)
  have hd : IsUnit (m d) := IsLocalization.Away.algebraMap_isUnit d
  have hv := (physical_gradientUnit i a m v).mpr (Ring.inverse_mul_cancel _ hd)
  let : Algebra.FormallySmooth ℂ R := by
    have hs : AlgebraicGeometry.Smooth (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) :=
      letI := CycleQ2LiteralAmbientCharts.affine_smooth i
      AlgebraicGeometry.SmoothOfRelativeDimension.smooth 3 _
    exact (RingHom.smooth_algebraMap.mp ((AlgebraicGeometry.HasRingHomProperty.Spec_iff
      (P := @AlgebraicGeometry.Smooth)).mp hs)).formallySmooth
  let : Algebra.FormallySmooth R Z := Algebra.FormallySmooth.of_isLocalization (Submonoid.powers d)
  let : Algebra.FormallySmooth ℂ Z := Algebra.FormallySmooth.comp ℂ R Z
  have hreg : IsRegular (m (q i (wPolynomial i))) :=
    map_regular_localization R Z (Submonoid.powers d) _ (w_regular i)
  have he := vertex_dense i a m v hv hreg
  have hf : IsUnit (f d) := isUnit_iff_exists_inv'.mpr ⟨u,(physical_gradientUnit i a f _).mp hu⟩
  let L : Z →ₐ[ℂ] S := IsLocalization.Away.liftAlgHom d (f := f) hf
  have hm : L.comp m = f := by
    apply AlgHom.ext
    intro r
    exact IsLocalization.Away.lift_eq (S := Z) (g := f.toRingHom) _ hf r
  have hu' := gradientUnit_map L i a m v hv
  rw [hm] at hu'
  have eq := (inverse_of_unit ((physical_gradientUnit i a f _).mp hu')).symm.trans
    (inverse_of_unit ((physical_gradientUnit i a f _).mp hu))
  have h := congrArg (deRhamMap L 3) he
  rw [map_neg,←LinearMap.comp_apply,←deRhamMap_comp,correctedVertex_map] at h
  simpa only [hm,eq] using h

end CycleQ2MarkedHomogeneousLifts
#print axioms CycleQ2MarkedHomogeneousLifts.map_three

#print axioms CycleQ2MarkedHomogeneousLifts.all_native_vertices

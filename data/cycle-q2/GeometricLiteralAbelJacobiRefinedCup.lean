import Proposal.GeometricLiteralAbelJacobiSheafContraction
import Proposal.GeometricSurfaceCoordinateFrames
import Proposal.GeometricLiteralAbelJacobiContractedCocycle
import Proposal.GeometricLiteralSheafChernKodairaSpencerCup

/-!
# The Kodaira–Spencer pairing on the refined Cartier cover

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## Surface Kodaira–Spencer contraction against the retained canonical cubic

The full augmented-Jacobian atlas gives a genuine rank-two basis of
the differential sections on every subopen of each patch. The residue
coordinate recovers the exterior representative of the global canonical
two-form on each such open.
-/

noncomputable section

namespace CycleQ2LiteralAbelJacobiSurfaceClass

open CategoryTheory Opposite AlgebraicGeometry Module
open CycleQ2GeometricDifferentialSheaf (differentialSheaf)
open CycleQ2GeometricAffineChartSections (schemeCoefficient)
open CycleQ2GeometricSurfaceAdjunction CycleQ2GeometricSurfaceDehomogenizedCharts
  CycleQ2GeometricSurfaceCoefficients CycleQ2SurfaceCommonOpen CycleQ2ThirdSurfaceChart
  CycleQ2GeometricSurfaceResidueSections CycleQ2GeometricSurfaceExteriorSections
  CycleQ2GeometricExteriorLocalFrames CycleQ2GeometricExteriorSheaf
  CycleQ2LiteralNativeDifferentialSections CycleQ2LiteralNativeTangentEvaluation

abbrev Patch := CycleQ2FullSurfaceResidueCover.PatchIndex
abbrev patch := CycleQ2FullSurfaceResidueCover.patchOpen
abbrev Canonical := CycleQ2SurfaceCoordinateFrames.CanonicalForms

private theorem chartData {X : Scheme.{0}} (m : X ⟶ Spec (CommRingCat.of ℂ)) {U : X.Opens} (v : Fin 2 → SurfacePoly) (n t : SurfacePoly)
    (e : U.toScheme ≅ Spec (CommRingCat.of (AdjunctionPatch v n t)))
    (hc : e.inv ≫ U.ι ≫ m =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (AdjunctionPatch v n t))))
    (W : X.Opens) (h : W ≤ U) :
    Nonempty (Basis (Fin 2) Γ(X,W) ((differentialSheaf X.sheaf (schemeCoefficient m)).val.obj (op W))) ∧
      Function.Surjective (exteriorSection X.sheaf (differentialSheaf X.sheaf (schemeCoefficient m)).val 2 W) := by
  refine ⟨⟨chartResidueBasis_common m v n t e hc (Over.mk (homOfLE h))⟩, ?_⟩
  intro σ
  let c := chartResidueCoordinate m v n t e hc (Over.mk (homOfLE h))
  let f := (chartResidueLocalFrame m v n t e hc).app W h
  refine ⟨c.symm (f σ), ?_⟩
  apply f.injective
  exact (chartResidueLocalFrame_exteriorSection m v n t e hc W h _).trans (c.apply_symm_apply _)

private theorem patchData (a : Patch) (W : Surface.Opens) (h : W ≤ patch a) :
    Nonempty (Basis (Fin 2) Γ(Surface,W) (DifferentialSheaf.val.obj (op W))) ∧
      Function.Surjective (exteriorSection Surface.sheaf DifferentialSheaf.val 2 W) := by
  rcases a with ⟨i,n,t⟩
  fin_cases i
  · exact chartData (projectiveToComplex 57 1) (firstEquations 57 1) n t (firstPatchChart 57 1 n t)
      (CycleQ2SurfaceResidueSheafOverlap.firstPatchChart_overComplex 57 1 n t) W h
  · exact chartData (projectiveToComplex 57 1) (secondEquations 57 1) n t (secondPatchChart 57 1 n t)
      (CycleQ2SurfaceResidueSheafOverlap.secondPatchChart_overComplex 57 1 n t) W h
  · exact chartData (projectiveToComplex 57 1) (thirdEquations 57 1) n t (thirdPatchChart 57 1 n t)
      (thirdPatchChart_overComplex 57 1 n t) W h

open CycleQ2LiteralAbelJacobiSurfaceWedge CycleQ2LiteralAbelJacobiSheafContraction
  CycleQ2GeometricModuleLocalIso CycleQ2GeometricIntrinsicNormal

/-- Every local two-form on the original projective surface satisfies the
rank-two wedge/contraction identity with the actual tangent-sheaf evaluation. -/
theorem wedge_interior (W : Surface.Opens) (δ : tangentSheaf.val.obj (op W))
    (γ : DifferentialSheaf.val.obj (op W)) (σ : Canonical.val.obj (op W)) :
    wedgeSection Surface.sheaf DifferentialSheaf.val 2 W ![γ, interior W δ σ] =
      evaluateTangent W δ γ • σ := by
  apply (addSheaf Canonical).eq_of_locally_eq' (fun a : Patch => W ⊓ patch a)
    W (fun _ => homOfLE inf_le_left)
    (by rw [← inf_iSup_eq, CycleQ2FullSurfaceResidueCover.patchOpen_cover, inf_top_eq])
  intro a
  let V := W ⊓ patch a
  let j : V ⟶ W := homOfLE inf_le_left
  let δ' := tangentSheaf.val.map j.op δ
  let γ' := DifferentialSheaf.val.map j.op γ
  let σ' : Canonical.val.obj (op V) := Canonical.val.map j.op σ
  obtain ⟨⟨basis⟩, hsurj⟩ := patchData a V inf_le_right
  obtain ⟨raw, hr⟩ := hsurj σ'
  have hi : interior V δ' σ' = contract (evaluateTangent V δ') raw :=
    (congrArg (interior V δ') hr.symm).trans (interior_exterior V δ' raw)
  have he : evaluateTangent V δ' γ' = Surface.presheaf.map j.op (evaluateTangent W δ γ) :=
    localLinearHomEvaluate_restrict Surface.sheaf DifferentialSheaf structureModule j δ γ
  change Canonical.val.map j.op _ = Canonical.val.map j.op _
  calc
    _ = wedgeSection Surface.sheaf DifferentialSheaf.val 2 V
        (fun i => DifferentialSheaf.val.map j.op (![γ, interior W δ σ] i)) :=
      wedgeSection_restrict Surface.sheaf DifferentialSheaf.val 2 j _
    _ = wedgeSection Surface.sheaf DifferentialSheaf.val 2 V ![γ', contract (evaluateTangent V δ') raw] := by
      congr 1
      funext i
      fin_cases i
      · rfl
      · exact (interior_restrict W δ (show V ≤ W from inf_le_left) σ).trans hi
    _ = exteriorSection Surface.sheaf DifferentialSheaf.val 2 V ((evaluateTangent V δ' γ') • raw) :=
      congrArg (exteriorSection Surface.sheaf DifferentialSheaf.val 2 V)
        (wedge_contract basis (evaluateTangent V δ') γ' raw)
    _ = evaluateTangent V δ' γ' • σ' := ((exteriorSection Surface.sheaf DifferentialSheaf.val 2 V).map_smul _ raw).trans
      (congrArg (fun z : Canonical.val.obj (op V) => evaluateTangent V δ' γ' • z) hr)
    _ = _ := (congrArg (fun z : Γ(Surface,V) => z • σ') he).trans
      (Canonical.val.map_smul j.op (evaluateTangent W δ γ) σ).symm

end CycleQ2LiteralAbelJacobiSurfaceClass
end

/-!
## Cotangent connecting faces for a divisor on a refined native cover

On every common subopen, multiplying the scalar evaluation by the
retained canonical cubic recovers the wedge of the second differential
edge with the one-form of the first Kodaira–Spencer edge.
-/

noncomputable section

namespace CycleQ2LiteralAbelJacobiRefinedCup

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open CycleQ2InjectiveCech CycleQ2GeometricSheafLocalIso CycleQ2FiniteInjectiveCech
  CycleQ2LiteralProjectiveIntersections CycleQ2LiteralNativeGaugeSections
  CycleQ2LiteralNativeDifferentialSections CycleQ2LiteralNativeChernCocycle
  CycleQ2LiteralNativeTangentEvaluation CycleQ2LiteralNativeKodairaSpencerCocycle
  CycleQ2LiteralSheafChernKodairaSpencerCup
  CycleQ2LiteralAbelJacobiContractedCocycle CycleQ2LiteralAbelJacobiSurfaceClass
  CycleQ2GeometricExteriorSheaf CycleQ2CanonicalResidueDiagram

open CycleQ2CechTwoToDerived (app)

variable {I : Type} (U : I → Surface.Opens) (r : I → Vertex)
  (hU : ∀ i, U i ≤ cover (r i)) (α : One differentialAddSheaf U)

def scalarValue (i j k : I) (W : Surface.Opens)
    (hi : W ≤ U i) (hj : W ≤ U j) (hk : W ≤ U k) : Γ(Surface,W) :=
  evaluateTangent W (kodairaSpencerValue (r i) (r j) W (hi.trans (hU i)) (hj.trans (hU j)))
    (edgeValue differentialAddSheaf U α j k W hj hk)

def scalarCup : Two coefficientSheaf U := fun i j k =>
  scalarValue U r hU α i j k ((U i ⊓ U j) ⊓ U k)
    (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) inf_le_right

theorem scalarCup_face (i j k : I) (W : Surface.Opens)
    (hi : W ≤ U i) (hj : W ≤ U j) (hk : W ≤ U k) :
    faceValue coefficientSheaf U (scalarCup U r hU α) i j k W hi hj hk =
      scalarValue U r hU α i j k W hi hj hk := by
  let V := (U i ⊓ U j) ⊓ U k
  let h : W ≤ V := le_inf (le_inf hi hj) hk
  let hij₁ : V ≤ U i := inf_le_left.trans inf_le_left
  let hij₂ : V ≤ U j := inf_le_left.trans inf_le_right
  let hjk : V ≤ U k := inf_le_right
  let δ := kodairaSpencerValue (r i) (r j) V (hij₁.trans (hU i)) (hij₂.trans (hU j))
  let γ := edgeValue differentialAddSheaf U α j k V hij₂ hjk
  change res coefficientSheaf h (evaluateTangent V δ γ) = _
  rw [← evaluateTangent_restrict h δ γ]
  have hδ := kodairaSpencerValue_restrict (r i) (r j) h (hij₁.trans (hU i)) (hij₂.trans (hU j))
  have hγ : res differentialAddSheaf h γ = edgeValue differentialAddSheaf U α j k W hj hk :=
    res_comp differentialAddSheaf _ _ _
  exact congrArg₂ (evaluateTangent W · ·) hδ hγ

/-- The original residue formula on any refinement and any differential edge. -/
theorem wedge_face (i j k : I) (W : Surface.Opens) (hi : W ≤ U i) (hj : W ≤ U j) (hk : W ≤ U k) :
    wedgeSection Surface.sheaf DifferentialSheaf.val 2 W
      ![edgeValue differentialAddSheaf U α j k W hj hk,
        contractedValue (r i) (r j) W (hi.trans (hU i)) (hj.trans (hU j))] =
      (show Γ(Surface,W) from faceValue coefficientSheaf U (scalarCup U r hU α) i j k W hi hj hk) •
        formRestriction tangentCubicForm W := by
  rw [scalarCup_face]
  exact wedge_interior W _ _ _

/-- On the original native atlas, the Cartier dlog wedge is the retained
canonical form multiplied by the original sheaf-valued scalar cup. -/
theorem original_chern_wedge (u v w : Vertex) (W : Surface.Opens) (hu : W ≤ cover u)
    (hv : W ≤ cover v) (hw : W ≤ cover w) :
    wedgeSection Surface.sheaf DifferentialSheaf.val 2 W
      ![chernValue v w W hv hw, contractedValue u v W hu hv] =
        (show Γ(Surface,W) from sheafCupValue u v w W hu hv hw) • formRestriction tangentCubicForm W := by
  unfold sheafCupValue
  rw [edgeValue_kodairaSpencerOne, edgeValue_chernOne]
  exact wedge_interior W _ _ _

end CycleQ2LiteralAbelJacobiRefinedCup
end

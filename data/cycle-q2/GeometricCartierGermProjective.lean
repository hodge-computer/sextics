import Proposal.GeometricCartierGermRow
import Proposal.GeometricCartierEvaluatedProjection
import Proposal.GeometricMarkedNativeColumn
import Proposal.GeometricLiteralAbelJacobiQEvaluationTransport
import Proposal.GeometricLiteralAbelJacobiEvaluationGlobal

/-! The projective edge and the moving affine column on the original
first-order curve. Prepared for fqlx with OpenAI ChatGPT assistance. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2CartierGermProjective
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiberCover
open CycleQ2FirstOrderCurve (firstOrderCurve firstOrderCurveToSurface)
open CycleQ2FirstOrderSurface (firstOrderSurface firstOrderSurfaceToSurface)
open CycleQ2ProjectiveColumnFaces (N grad ambient)
local notation "φ" => CycleQ2GeometricHodgeThreefoldIncidence.sexticEval CycleQ2LiteralIncidenceCylinderMap.universalPoint
open CycleQ2ProjectiveCartierSpecialization (mark markedAtlas)
open CycleQ2CartierGermEdge (fromFixed projection_eq_evaluated over_germ pull_affine_native_row realized_native_edge)
open CycleQ2CartierCurveVelocity (germOpen)
open CycleQ2CartierFaceEvaluation (overlap)
open CycleQ2CartierContractedEdges (affineEdge)
open CycleQ2GeometricHodgeThreefold (toBase)
open CycleQ2LiteralThreefoldHodgeCech (Threefold HodgeSheaf)
open CycleQ2LiteralAbelJacobiEvaluationGerm (germStructure germTwoForms toGerm germToTime_overComplex)
open CycleQ2LiteralAbelJacobiEvaluationFiber (germToTime)
open CycleQ2LiteralAbelJacobiQPullback (toThreefold qAdd toThreefold_overComplex)
open CycleQ2MarkedGradientCover (Vertex projectiveOne)
open CycleQ2RelativeColumn (markedIndex markedIndex_patch incidenceSeed markedToProjective_over
  markedNativeEdges markedNativeOpens fixed_projective_column nativePull refinedColumn refinedColumn_pull
  nativeTwoRealization realizedRow fiberRow)
open CycleQ2FiniteCechOrbitPullback (pullOne cover)
open CycleQ2FiniteInjectiveCech (edgeValue)
open CycleQ2GeometricModuleLocalIso (addSheaf)
open CycleQ2GeometricSheafLocalIso (res_comp)
open CycleQ2CartierResidueComparison (movingVertex movingVertex_gradient)
variable (t : Fin 3 → ℂ) (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)

private abbrev qStructure := CycleQ2LiteralAbelJacobiTimeFamily.projection V t ≫
  (CycleQ2LiteralAbelJacobiTimeFamily.timeOpen V).ι ≫ CycleQ2LiteralIncidenceTimeCurve.toComplex
private abbrev midMap := toThreefold V t ≫ fromFixed
abbrev proj := germToTime t V hV ≫ midMap t V

private theorem q_over : midMap t V ≫ toBase φ =
    qStructure t V ≫ Spec.map (CommRingCat.ofHom incidenceSeed) := by
  rw [midMap, Category.assoc, markedToProjective_over, ← Category.assoc, toThreefold_overComplex]

private theorem germ_over : proj t V hV ≫ toBase φ =
    germStructure t ≫ Spec.map (CommRingCat.ofHom incidenceSeed) := by
  rw [proj, Category.assoc, q_over, ← Category.assoc, germToTime_overComplex]

private abbrev gradPatch := CycleQ2MarkedGradientCover.patch
private abbrev midCover := cover (toThreefold V t).base gradPatch
abbrev gradCover := cover (germToTime t V hV).base (midCover t V)
abbrev nativeCover (i : Fin 16) := proj t V hV ⁻¹ᵁ CycleQ2RelativeColumn.patch φ i

private theorem preimage_eq {X Y Z : Scheme} (f : X ⟶ Y) (g : Y ⟶ Z)
    (U : Z.Opens) (W : Y.Opens) (e : g ⁻¹ᵁ U = W) :
    (f ≫ g) ⁻¹ᵁ U = f ⁻¹ᵁ W := congrArg (fun P => f ⁻¹ᵁ P) e

private theorem mid_eq (v : Vertex) :
    midMap t V ⁻¹ᵁ CycleQ2RelativeColumn.patch φ (markedIndex v) = midCover t V v :=
  preimage_eq (toThreefold V t) fromFixed _ _ (markedIndex_patch v)

theorem grad_eq (v : Vertex) : nativeCover t V hV (markedIndex v) = gradCover t V hV v :=
  preimage_eq (germToTime t V hV) (midMap t V) _ _ (mid_eq t V v)

section Identified
open CycleQ2GeometricHodgeThreefold (threefold)
open CycleQ2RelativeColumn (patch)
variable {R : Type} [CommRing R] (ψ : CycleQ2GenericSexticGradient.CoeffRing →+* R) (c : R →+* ℂ)
  {X Y : Scheme} {s : X ⟶ Spec (CommRingCat.of ℂ)} {b : Y ⟶ Spec (CommRingCat.of ℂ)}
  {g : Y ⟶ threefold ψ} (hg : g ≫ toBase ψ = b ≫ Spec.map (CommRingCat.ofHom c))
  {ι : Type} (U : ι → Y.Opens) (ρ : ι → Fin 16) (eu : ∀ i, g ⁻¹ᵁ patch ψ (ρ i) = U i)

private abbrev onIdentified (n : Fin 33) := refinedColumn ψ c hg U ρ (fun i => (eu i).ge) n

private abbrev transportIdentified {j : X ⟶ Y} (hj : j ≫ b = s) {f : X ⟶ threefold ψ}
    (ef : j ≫ g = f) (hf : f ≫ toBase ψ = s ≫ Spec.map (CommRingCat.ofHom c))
    (ev : ∀ i, f ⁻¹ᵁ patch ψ (ρ i) = j ⁻¹ᵁ U i) (n : Fin 33) :=
  refinedColumn_pull ψ c hg hj ef hf U ρ (fun i => (eu i).ge) (fun i => (ev i).ge) n

private theorem transportWithMap {j : X ⟶ Y} (hj : j ≫ b = s) {f : X ⟶ threefold ψ}
    (ef : j ≫ g = f) (hf : f ≫ toBase ψ = s ≫ Spec.map (CommRingCat.ofHom c))
    (ev : ∀ i, f ⁻¹ᵁ patch ψ (ρ i) = j ⁻¹ᵁ U i) (n : Fin 33)
    (P : type_of% (nativePull j hj)) (eP : P = nativePull j hj) :
    pullOne j.base P U (onIdentified ψ c hg U ρ eu n) = onIdentified ψ c hf (fun i => j ⁻¹ᵁ U i) ρ ev n := by
  subst P
  exact transportIdentified ψ c hg U ρ eu hj ef hf ev n

private theorem evaluateIdentified (n : Fin 33) (u v : ι) (W : Y.Opens)
    (hu : W ≤ U u) (hv : W ≤ U v) :
    edgeValue _ U (onIdentified ψ c hg U ρ eu n) u v W hu hv =
      edgeValue _ (fun i => g ⁻¹ᵁ patch ψ i)
        (realizedRow b _ 2 (CycleQ2RelativeColumn.nativeForms b) (nativeTwoRealization b) (fiberRow ψ c b g hg n)) (ρ u) (ρ v)
        W (hu.trans (eu u).ge) (hv.trans (eu v).ge) := by
  simp only [onIdentified, refinedColumn, CycleQ2RelativeColumn.fiberEdgeOnOpen, edgeValue]
  exact res_comp _ _ _ _

private theorem row_change (c' : R →+* ℂ) (ec : c = c')
    (hg' : g ≫ toBase ψ = b ≫ Spec.map (CommRingCat.ofHom c')) (n : Fin 33) :
    fiberRow ψ c b g hg n = fiberRow ψ c' b g hg' n := by subst c'; rfl

end Identified

private theorem q_add_native : qAdd V t = nativePull (toThreefold V t) (toThreefold_overComplex V t) := rfl

private abbrev pull_fixed {Y : TopCat.{0}} (j : Y ⟶ Threefold.carrier)
    (G : CycleQ2InjectiveCech.AbSheaf Y)
    (f : HodgeSheaf ⟶ (TopCat.Sheaf.pushforward AddCommGrpCat j).obj G) :=
  congrArg (pullOne j f CycleQ2MarkedGradientCover.patch) CycleQ2RelativeColumn.fixed_projective_cochain

private abbrev q_projective := pull_fixed (toThreefold V t).base _ (qAdd V t)

private abbrev q_transport :=
  transportWithMap (Y := Threefold) (b := CycleQ2RelativeColumn.markedBase) (s := qStructure t V)
    (g := CycleQ2RelativeColumn.markedToProjective) φ incidenceSeed markedToProjective_over
    CycleQ2MarkedGradientCover.patch markedIndex markedIndex_patch
    (toThreefold_overComplex V t) (f := midMap t V) rfl (q_over t V) (mid_eq t V) 0
    (qAdd V t) (q_add_native t V)

private abbrev q_fixed := (q_projective t V).trans (q_transport t V)

abbrev edges := pullOne (germToTime t V hV).base
  ((SheafOfModules.toSheaf _).map (toGerm t V hV)) (midCover t V)
  (pullOne (toThreefold V t).base (qAdd V t) gradPatch projectiveOne)

private abbrev germ_fixed :=
  (congrArg (pullOne (germToTime t V hV).base ((SheafOfModules.toSheaf _).map (toGerm t V hV)) (midCover t V))
    (q_fixed t V)).trans
    (transportIdentified φ incidenceSeed (q_over t V) (midCover t V) markedIndex (mid_eq t V)
      (germToTime_overComplex t V hV) (f := proj t V hV) rfl (germ_over t V hV) (grad_eq t V hV) 0)

abbrev row := fiberRow φ incidenceSeed (germStructure t) (proj t V hV) (germ_over t V hV) 0
abbrev realized := realizedRow (germStructure t) (nativeCover t V hV) 2
  (addSheaf (germTwoForms t)) (nativeTwoRealization (germStructure t)) (row t V hV)

/-- Restrictions of the pulled projective edge on the original thick curve. -/
abbrev edge_on_germ (u v : Vertex) (Z : (firstOrderCurve t).Opens)
    (hu : Z ≤ gradCover t V hV u) (hv : Z ≤ gradCover t V hV v) :=
  (congrArg (fun c => edgeValue (addSheaf (germTwoForms t)) (gradCover t V hV) c u v Z hu hv)
    (germ_fixed t V hV)).trans
    (evaluateIdentified φ incidenceSeed (germ_over t V hV) (gradCover t V hV) markedIndex (grad_eq t V hV) 0 u v Z hu hv)

private theorem projection_eq :
    (firstOrderCurveToSurface t ≫ firstOrderSurfaceToSurface) ≫ ambient = proj t V hV :=
  (Category.assoc _ _ _).trans ((projection_eq_evaluated t V hV).trans (Category.assoc _ _ _))

private theorem marked_over : proj t V hV ≫ toBase φ = germStructure t ≫ Spec.map (CommRingCat.ofHom mark) :=
  (congrArg (fun g => g ≫ toBase φ) (projection_eq t V hV).symm).trans (CycleQ2CartierGermEdge.projection_over t)

/-- Restricting the actual affine moving edge before evaluation gives the row for the marked coefficient map. -/
abbrev pull_edge (α : Fin 3 → Fin N) {O : firstOrderSurface.Opens} (h : O ≤ overlap α)
    (a k : Fin 3) (β : Fin 2 → Fin 16) (hβ : grad ∘ ![α a, α k] = β)
    (hp : germOpen t O ≤ opensInter (nativeCover t V hV) β) :=
  let ec := row_change φ incidenceSeed (germ_over t V hV) mark
    CycleQ2LiteralIncidenceNormalizedSlice.monicSeedEval_comp (marked_over t V hV) 0
  (pull_affine_native_row t α h a k (projection_eq t V hV) (marked_over t V hV) β hβ hp).trans
    (congrArg (fun c => deRhamSecRes (germStructure t) hp 2 (c β)) ec.symm)

end CycleQ2CartierGermProjective
end
#print axioms CycleQ2CartierGermProjective.edge_on_germ
#print axioms CycleQ2CartierGermProjective.pull_edge

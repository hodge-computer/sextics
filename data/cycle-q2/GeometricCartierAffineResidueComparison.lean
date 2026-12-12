import Proposal.GeometricCartierGermProjective
import Proposal.GeometricCartierNativeResidueVertices
import Proposal.GeometricCartierPoleResidueLift

/-! The divided pole and the native representative of the signed residue
on every framed affine overlap. Prepared for fqlx with OpenAI ChatGPT
assistance. See solution.md. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2CartierResidueComparison
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2CartierCommonCover (Index closedOpen)
open CycleQ2ProjectiveColumnFaces (N φ grad ambient)
open CycleQ2ProjectiveCartierSpecialization (markedAtlas)
open CycleQ2FirstOrderSurface (firstOrderSurface firstOrderSurfaceToSurface)
open CycleQ2FirstOrderCurve (firstOrderCurve firstOrderCurveToSurface)
open CycleQ2FirstOrderCurveSeedFiber (seedCurveToFirstOrderCurve)
open CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiberCover
open CycleQ2CartierGermEdge (fromFixed projection_eq_evaluated over_germ realized_native_edge surfacePull)
open CycleQ2CartierGermProjective (gradCover nativeCover edges realized row edge_on_germ grad_eq pull_edge)
open CycleQ2LiteralAbelJacobiEvaluationGerm (germStructure germTwoForms toGerm)
open CycleQ2LiteralAbelJacobiEvaluationGlobal (germEvaluation)
open CycleQ2LiteralAbelJacobiQPullback (toThreefold qAdd)
open CycleQ2LiteralAbelJacobiEvaluationFiber (seedToTime germToTime seed_germ_to_time)
open CycleQ2LiteralThreefoldHodgeCech (Threefold HodgeSheaf)
open CycleQ2LiteralNativeDifferentialSections (Surface)
open CycleQ2LiteralMovingResidueCurve (curveForms curveResidue)
open CycleQ2SeedSectionAffineInjective (ChartRegular)
open CycleQ2GeometricSheafLocalIso (res)
open CycleQ2CechTwoToDerived (app)
open CycleQ2FiniteInjectiveCech (edgeValue)
open CycleQ2MarkedGradientCover (patch projectiveOne)
open CycleQ2RelativeColumn (markedIndex nativeTwoRealization)
open CycleQ2CartierCurveVelocity (germOpen)
open CycleQ2CartierFaceEvaluation (overlap)
open CycleQ2CartierContractedEdges (affineEdge)
open CycleQ2CartierMovingPoles (poleOn)
open CycleQ2SeedSectionDivisorTransitions (FrameData)
open CycleQ2LiteralMovingResidueExact (residueComplex)
variable (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t)
  (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)

theorem movingVertex_index (m : Fin N) : markedIndex (movingVertex m) = grad m :=
  movingVertex_gradient m

private theorem germ_chart_le {A B C D T Y : Scheme}
    (j : A ⟶ B) (k : B ⟶ C) (n : C ⟶ D) (a : A ⟶ T) (b : T ⟶ Y) (c : Y ⟶ D)
    (e : j ≫ k ≫ n = (a ≫ b) ≫ c) (O U : B.Opens) (P : D.Opens) (Q : C.Opens) (L : Y.Opens)
    (hu : U = k ⁻¹ᵁ (n ⁻¹ᵁ P ⊓ Q)) (hO : O ≤ U) (hp : c ⁻¹ᵁ P = L) :
    j ⁻¹ᵁ O ≤ a ⁻¹ᵁ (b ⁻¹ᵁ L) := by
  have h := j.preimage_mono ((hO.trans hu.le).trans (k.preimage_mono inf_le_left))
  exact h.trans ((congrArg (fun f : A ⟶ D => f ⁻¹ᵁ P) e).le.trans
    (a.preimage_mono (b.preimage_mono hp.le)))

theorem germ_within_gradient (m : Fin N) (O : firstOrderSurface.Opens) (h : O ≤ markedAtlas m) :
    germOpen t O ≤ gradCover t V hV (movingVertex m) :=
  germ_chart_le (firstOrderCurveToSurface t) firstOrderSurfaceToSurface ambient
    (germToTime t V hV) (toThreefold V t) fromFixed (projection_eq_evaluated t V hV)
    O (markedAtlas m) (CycleQ2RelativeColumn.patch φ (grad m))
    (CycleQ2RelativeConstantCurve.relativePivotOpen incidencePoint (CycleQ2ProjectiveColumnFaces.pivot m))
    (patch (movingVertex m)) rfl h (fixed_gradient m)

private abbrev germAdd := (SheafOfModules.toSheaf (firstOrderCurve t).ringCatSheaf).map (germEvaluation t ht)

theorem evaluatedProjective_on_germ (i j : Index) (W : Surface.Opens) (hi : W ≤ closedOpen i) (hj : W ≤ closedOpen j)
    (Z : (firstOrderCurve t).Opens) (hz : curveOpen t W ≤ (seedCurveToFirstOrderCurve t) ⁻¹ᵁ Z)
    (hu : Z ≤ gradCover t V hV (movingVertex i.1)) (hv : Z ≤ gradCover t V hV (movingVertex j.1)) :
    evaluatedProjective t ht V hV i j W hi hj = res (curveForms t) hz
      (app (germAdd t ht) Z (edgeValue _ (nativeCover t V hV) (realized t V hV)
        (markedIndex (movingVertex i.1)) (markedIndex (movingVertex j.1)) Z
        (hu.trans (grad_eq t V hV _).ge) (hv.trans (grad_eq t V hV _).ge))) := by
  let P := patch (movingVertex i.1) ⊓ patch (movingVertex j.1)
  have e := CycleQ2LiteralAbelJacobiQEvaluationTransport.alongSquare_restrict
    (seedCurveToFirstOrderCurve t) (germToTime t V hV) (seedToTime t V hV) (seed_germ_to_time t V hV)
    (toGerm t V hV) (germEvaluation t ht) ((toThreefold V t) ⁻¹ᵁ P) Z (le_inf hu hv)
    (curveOpen t W) hz (gradientPair t V hV i j W hi hj)
    (app (qAdd V t) P (projectiveOne (movingVertex i.1) (movingVertex j.1)))
  exact e.trans (congrArg (fun x => res (curveForms t) hz (app (germAdd t ht) Z x))
    (edge_on_germ t V hV _ _ Z hu hv))

variable (α : Fin 3 → Index) {O : firstOrderSurface.Opens} (h : O ≤ overlap (movingCharts α))
    (a k : Fin 3) (ha : fiberOpen O ≤ closedOpen (α a)) (hk : fiberOpen O ≤ closedOpen (α k))

private theorem within_pair {X : Scheme.{0}} {n : ℕ} (D : Fin n → X.Opens) (i j : Fin n) (Z : X.Opens)
    (hi : Z ≤ D i) (hj : Z ≤ D j) : Z ≤ opensInter D ![i,j] := by
  apply le_iInf
  intro n
  fin_cases n <;> assumption

private theorem map_pair {I J : Type} (f : I → J) (u v : I) (i j : J) (hi : f u = i) (hj : f v = j) :
    f ∘ ![u,v] = ![i,j] := by
  funext n
  fin_cases n <;> assumption

private abbrev onFiber (ω : (germTwoForms t).val.obj (.op (germOpen t O))) :=
  res (curveForms t) (CycleQ2CartierCurveVelocity.closed_square t O).le
    (app (germAdd t ht) (germOpen t O) ω)

private theorem evaluated_on_fiber (ω : deRhamSec CycleQ2ProjectiveCartierSpecialization.markedBase O 2) :
    CycleQ2CartierCurveEvaluation.evaluatedOnCurve t O ht ω =
      onFiber t ht (O := O) (nativeTwoRealization (germStructure t) (germOpen t O) (surfacePull t ω)) := rfl

private theorem germ_pair_realized (γ : Fin 3 → Fin N) (γh : O ≤ overlap γ) (l r : Fin 3)
    (u v : Fin 16) (hb : grad ∘ ![γ l, γ r] = ![u,v])
    (hu : germOpen t O ≤ nativeCover t V hV u) (hv : germOpen t O ≤ nativeCover t V hV v) :
    edgeValue _ (nativeCover t V hV) (realized t V hV) u v (germOpen t O) hu hv =
      nativeTwoRealization (germStructure t) (germOpen t O) (surfacePull t (affineEdge γ γh l r)) := by
  have hp := within_pair (nativeCover t V hV) u v (germOpen t O) hu hv
  exact (realized_native_edge t (nativeCover t V hV) (row t V hV) u v (germOpen t O) hu hv hp).trans
    (congrArg (nativeTwoRealization (germStructure t) (germOpen t O))
      (pull_edge t V hV γ γh l r ![u,v] hb hp).symm)

private theorem evaluate_common_pair (i j : Index) (hi : fiberOpen O ≤ closedOpen i)
    (hj : fiberOpen O ≤ closedOpen j)
    (hu : germOpen t O ≤ gradCover t V hV (movingVertex i.1))
    (hv : germOpen t O ≤ gradCover t V hV (movingVertex j.1))
    (ω : deRhamSec CycleQ2ProjectiveCartierSpecialization.markedBase O 2)
    (hw : edgeValue _ (nativeCover t V hV) (realized t V hV)
        (markedIndex (movingVertex i.1)) (markedIndex (movingVertex j.1)) (germOpen t O)
        (hu.trans (grad_eq t V hV _).ge) (hv.trans (grad_eq t V hV _).ge) =
      nativeTwoRealization (germStructure t) (germOpen t O) (surfacePull t ω)) :
    CycleQ2CartierCurveEvaluation.evaluatedOnCurve t O ht ω = evaluatedProjective t ht V hV i j _ hi hj := by
  have e := evaluatedProjective_on_germ t ht V hV i j _ hi hj (germOpen t O)
    (CycleQ2CartierCurveVelocity.closed_square t O).le hu hv
  exact (evaluated_on_fiber t ht ω).trans ((congrArg (onFiber t ht (O := O)) hw.symm).trans e.symm)

private theorem restrict_triple_slot {X Y : Scheme.{0}} {n : ℕ} (U : Fin n → X.Opens)
    (P : (Fin 3 → Fin n) → X.Opens) (ep : ∀ γ, P γ = opensInter U γ)
    (D : Fin n → Y.Opens) (f : X.Opens → Y.Opens) (hd : ∀ i O, O ≤ U i → f O ≤ D i)
    (γ : Fin 3 → Fin n) (O : X.Opens) (hO : O ≤ P γ) (l : Fin 3) (i : Fin n) (ei : γ l = i) :
    f O ≤ D i :=
  (hd (γ l) O ((hO.trans (ep γ).le).trans (opensInter_le U γ l))).trans (congrArg D ei).le

include h in
private theorem within_slot (l : Fin 3) : germOpen t O ≤ gradCover t V hV (movingVertex (α l).1) :=
  restrict_triple_slot (X := firstOrderSurface) (Y := firstOrderCurve t) (n := N) markedAtlas overlap
    CycleQ2CartierFaceEvaluation.overlap.eq_def (fun m => gradCover t V hV (movingVertex m)) (germOpen t)
    (germ_within_gradient t V hV) (movingCharts α) O h l (α l).1 (CycleQ2CartierResidueComparison.movingCharts.eq_def α l)

private theorem slot_indices :
    grad ∘ ![(movingCharts α) a, (movingCharts α) k] =
      ![markedIndex (movingVertex (α a).1), markedIndex (movingVertex (α k).1)] :=
  map_pair grad ((movingCharts α) a) ((movingCharts α) k) _ _
    (movingVertex_index _).symm (movingVertex_index _).symm

/-- Identification before adjunction, on the thick chart of the original moving edge. -/
theorem evaluated_affine_eq_projective :
    CycleQ2CartierCurveEvaluation.evaluatedOnCurve t O ht (affineEdge (movingCharts α) h a k) =
      evaluatedProjective t ht V hV (α a) (α k) _ ha hk := by
  have hi := within_slot t V hV α (O := O) h a
  have hj := within_slot t V hV α (O := O) h k
  exact evaluate_common_pair t ht V hV (O := O) (α a) (α k) ha hk hi hj (affineEdge (movingCharts α) h a k)
    (germ_pair_realized t V hV (O := O) (movingCharts α) h a k (markedIndex (movingVertex (α a).1))
      (markedIndex (movingVertex (α k).1)) (slot_indices α a k)
      (hi.trans (grad_eq t V hV _).ge) (hj.trans (grad_eq t V hV _).ge))

/-- Cartier adjunction of the time-evaluated projective edge computes the
original divided pole on this framed affine pair. -/
theorem poleOn_eq_projective (reg : ∀ d, ChartRegular t d) (hO : IsAffineOpen O) (f : FrameData (fiberOpen O)) :
    app (residueComplex t).g (fiberOpen O) (poleOn (movingCharts α) hO h t reg f a k) =
      -app (curveResidue t reg) (fiberOpen O) (evaluatedProjective t ht V hV (α a) (α k) _ ha hk) :=
  (poleOn_evaluated_edge t ht reg α hO h f a k ha).trans
    (congrArg (fun s => -app (curveResidue t reg) (fiberOpen O) s) (evaluated_affine_eq_projective t ht V hV α h a k ha hk))

/-- The residue of the actual divided pole and the native signed test edge have
the same sum as the restrictions of the vertex sections, on every framed affine. -/
theorem poleOn_add_nativeTest (reg : ∀ d, ChartRegular t d) (hO : IsAffineOpen O) (f : FrameData (fiberOpen O)) :
    app (residueComplex t).g (fiberOpen O) (poleOn (movingCharts α) hO h t reg f a k) +
        (show CycleQ2InjectiveCech.Sections (residueComplex t).X₃ (fiberOpen O) from
          app (curveResidue t reg) (fiberOpen O) (testEdge t ht V hV (nativeChart (α a)) (nativeChart (α k)) (curveOpen t (fiberOpen O))
          ((curveLE t ha).trans (withinNative t V hV _)) ((curveLE t hk).trans (withinNative t V hV _)))) =
      res (residueComplex t).X₃ ha (vertexSections t ht V hV reg (α a)) -
        res (residueComplex t).X₃ hk (vertexSections t ht V hV reg (α k)) := by
  let y := app (curveResidue t reg) (fiberOpen O)
    (testEdge t ht V hV (nativeChart (α a)) (nativeChart (α k)) (curveOpen t (fiberOpen O))
      ((curveLE t ha).trans (withinNative t V hV _)) ((curveLE t hk).trans (withinNative t V hV _)))
  exact (congrArg (fun x => x + y) (poleOn_eq_projective t ht V hV α h a k ha hk reg hO f)).trans
    (evaluated_native_sum t ht V hV reg _ _ _ ha hk)

/-- The global moving cochain has the actual residue of each divided affine pole. -/
theorem affineMovingResidue (reg : ∀ d, ChartRegular t d) (hO : IsAffineOpen O) (f : FrameData (fiberOpen O)) :
    edgeValue (residueComplex t).X₃ closedOpen (movingResidue t ht V hV reg) (α a) (α k) _ ha hk =
      app (residueComplex t).g _ (poleOn (movingCharts α) hO h t reg f a k) :=
  (movingResidue_restrict t ht V hV reg (α a) (α k) _ ha hk).trans
    (poleOn_eq_projective t ht V hV α h a k ha hk reg hO f).symm

end CycleQ2CartierResidueComparison
end
#print axioms CycleQ2CartierResidueComparison.evaluated_affine_eq_projective
#print axioms CycleQ2CartierResidueComparison.poleOn_add_nativeTest

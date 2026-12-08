import Proposal.GeometricMarkedEdgeComparison
import Proposal.GeometricColumnLocalization

/-! Detection of the native column on the first-order curve and its moving incidence family.
Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/

noncomputable section
namespace CycleQ2RelativeColumn
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2GeometricHodgeThreefold (threefold toBase)
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2FiniteInjectiveCech CycleQ2GeometricSheafLocalIso CycleQ2FiniteCechDescent CycleQ2FiniteCechOrbitPullback
open CycleQ2LiteralThreefoldHodgeCech (Threefold)
open CycleQ2MarkedGradientCover (Vertex)
open CycleQ2LiteralAbelJacobiEvaluationGerm CycleQ2LiteralAbelJacobiQPullback
open CycleQ2LiteralAbelJacobiEvaluationFiber CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiberCover
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

section Transport
variable {R : Type} [CommRing R] (φ : CoeffRing →+* R) (a : R →+* ℂ)
 {X Y : Scheme} {s : X ⟶ Spec (CommRingCat.of ℂ)} {t : Y ⟶ Spec (CommRingCat.of ℂ)}
 {g : Y ⟶ threefold φ} (hg : g ≫ toBase φ = t ≫ Spec.map (CommRingCat.ofHom a))

abbrev refinedColumn {ι : Type} (V : ι → Y.Opens) (ρ : ι → Fin 16)
    (hρ : ∀ i, V i ≤ g ⁻¹ᵁ patch φ (ρ i)) (n : Fin 33) :=
  refined t (fun i => g ⁻¹ᵁ patch φ i) V ρ hρ (fiberRow φ a t g hg n)

theorem refinedColumn_pull {j : X ⟶ Y} (hj : j ≫ t = s) {f : X ⟶ threefold φ}
    (e : j ≫ g = f) (hf : f ≫ toBase φ = s ≫ Spec.map (CommRingCat.ofHom a))
    {ι : Type} (V : ι → Y.Opens) (ρ : ι → Fin 16) (hρ : ∀ i, V i ≤ g ⁻¹ᵁ patch φ (ρ i))
    (hρ' : ∀ i, j ⁻¹ᵁ V i ≤ f ⁻¹ᵁ patch φ (ρ i)) (n : Fin 33) :
    pullOne j.base (nativePull j hj) V (refinedColumn φ a hg V ρ hρ n) =
      refinedColumn φ a hf (fun i => j ⁻¹ᵁ V i) ρ hρ' n := by
  subst f
  unfold refinedColumn
  refine (refined_pull hj _ V ρ hρ (fiberRow φ a t g hg n)).trans ?_
  exact congrArg (refined s (fun i => (j ≫ g) ⁻¹ᵁ patch φ i) (fun i => j ⁻¹ᵁ V i) ρ hρ')
    (fiberRow_pull a hj φ hg n)
end Transport

abbrev nativeMarkedColumn := refinedColumn coefficients incidenceSeed markedToProjective_over
  CycleQ2MarkedGradientCover.patch markedIndex (fun i => (markedIndex_patch i).ge) 0

variable (t : Fin 3 → ℂ) (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)
private abbrev qStructure := CycleQ2LiteralAbelJacobiTimeFamily.projection V t ≫
  (CycleQ2LiteralAbelJacobiTimeFamily.timeOpen V).ι ≫ CycleQ2LiteralIncidenceTimeCurve.toComplex

private theorem germ_projection :
    germToTime t V hV ≫ (toThreefold V t ≫ markedToProjective) = markedProjection V t hV := by
  simpa only [markedProjection, germToTime, Category.assoc] using (markedToMoving_traceProjection V t hV).symm

private theorem q_over :
    (toThreefold V t ≫ markedToProjective) ≫ toBase coefficients =
      qStructure t V ≫ Spec.map (CommRingCat.ofHom incidenceSeed) := by
  rw [Category.assoc, markedToProjective_over, ← Category.assoc, toThreefold_overComplex]

private abbrev midCover := fun i : Vertex => toThreefold V t ⁻¹ᵁ CycleQ2MarkedGradientCover.patch i
private abbrev midProj := toThreefold V t ≫ markedToProjective
private theorem midRef (i : Vertex) :
    midCover t V i ≤ midProj t V ⁻¹ᵁ patch coefficients (markedIndex i) := by
  rw [midProj, Scheme.Hom.comp_preimage]
  exact (toThreefold V t).preimage_mono (markedIndex_patch i).ge
private abbrev midRow := refinedColumn coefficients incidenceSeed (q_over t V) (midCover t V) markedIndex (midRef t V) 0
private theorem q_fixed : pullOne (toThreefold V t).base
    (nativePull (s := qStructure t V) (t := markedBase) _ (toThreefold_overComplex V t))
    CycleQ2MarkedGradientCover.patch nativeMarkedColumn = midRow t V :=
  refinedColumn_pull (s := qStructure t V) (t := markedBase) (g := markedToProjective)
    coefficients incidenceSeed markedToProjective_over (j := toThreefold V t)
    (toThreefold_overComplex V t) (f := midProj t V) rfl (q_over t V) CycleQ2MarkedGradientCover.patch
    markedIndex (fun i => (markedIndex_patch i).ge) (midRef t V) 0
private theorem germ_over_native : markedProjection V t hV ≫ toBase coefficients =
    germStructure t ≫ Spec.map (CommRingCat.ofHom incidenceSeed) :=
  (markedProjection_over V t hV).trans (congrArg (fun s => s ≫ _) (markedStructure_eq_germ V t hV))
private abbrev onGerm := refinedColumn coefficients incidenceSeed (germ_over_native t V hV)
  (markedGermCover t V hV) markedIndex (fun i => (markedGerm_patch t V hV i).le) 0
private theorem germ_fixed : pullOne (germToTime t V hV).base
    (nativePull (t := qStructure t V) (s := germStructure t) _ (germToTime_overComplex t V hV))
    (midCover t V) (midRow t V) = onGerm t V hV :=
  refinedColumn_pull (s := germStructure t) (t := qStructure t V) (g := midProj t V)
    coefficients incidenceSeed (q_over t V) (j := germToTime t V hV) (germToTime_overComplex t V hV)
    (f := markedProjection V t hV) (germ_projection t V hV) (germ_over_native t V hV) (midCover t V)
    markedIndex (midRef t V) (fun i => (markedGerm_patch t V hV i).le) 0
private theorem hodge_pull (eq : CycleQ2MarkedColumnSpread.markedCochain = nativeMarkedColumn) :
    pullOne (toThreefold V t).base (qAdd V t) CycleQ2MarkedGradientCover.patch CycleQ2MarkedColumnSpread.markedCochain = midRow t V := by
  rw [eq]
  exact q_fixed t V
private theorem germ_edges (eq : CycleQ2MarkedColumnSpread.markedCochain = nativeMarkedColumn) :
    markedGermEdges t V hV = onGerm t V hV := by
  unfold markedGermEdges
  rw [hodge_pull t V eq]
  exact germ_fixed t V hV

/-- The pulled marked edge and the realized native column agree as sections
on each subopen of a pair of marked gradient charts on the thick curve. -/
theorem markedGerm_edgeValue (i j : Vertex) (W : (CycleQ2FirstOrderCurve.firstOrderCurve t).Opens)
    (hi : W ≤ markedGermCover t V hV i) (hj : W ≤ markedGermCover t V hV j) :
    edgeValue _ (markedGermCover t V hV) (markedGermEdges t V hV) i j W hi hj =
      edgeValue _ (nativeGermCover t V hV) (realizedGermRow t V hV) (markedIndex i) (markedIndex j) W
        (hi.trans (markedGerm_patch t V hV i).le) (hj.trans (markedGerm_patch t V hV j).le) := by
  rw [germ_edges t V hV (funext fun u => funext fun v => fixedEdgeComparison u v)]
  unfold edgeValue onGerm refinedColumn refined
  exact res_comp _ _ _ _

theorem germ_detect_of_fixed (eq : CycleQ2MarkedColumnSpread.markedCochain = nativeMarkedColumn)
    (ht : AlgebraicIndependent ℚ t) (hreg : ∀ i, CycleQ2SeedSectionAffineInjective.ChartRegular t i) :
    ¬ ∃ x, cechDiff (germStructure t) (nativeGermCover t V hV) 2 0 x = nativeGermRow t V hV := by
  apply nativeGerm_no_boundary_of_comparison t V hV ht hreg (fun _ => 0)
  intro i k W hi hk
  rw [germ_edges t V hV eq]
  simp only [map_zero, sub_self, add_zero]
  unfold edgeValue onGerm refinedColumn refined
  exact res_comp _ _ _ _

/-- On the original marked first-order curve, column zero has no native Čech primitive. -/
theorem nativeGerm_no_boundary (ht : AlgebraicIndependent ℚ t)
    (hreg : ∀ i, CycleQ2SeedSectionAffineInjective.ChartRegular t i) :
    ¬ ∃ x, cechDiff (germStructure t) (nativeGermCover t V hV) 2 0 x = nativeGermRow t V hV :=
  germ_detect_of_fixed t V hV (funext fun i => funext fun j => fixedEdgeComparison i j) ht hreg

end CycleQ2RelativeColumn
#print axioms CycleQ2RelativeColumn.germ_detect_of_fixed

noncomputable section
namespace CycleQ2RelativeColumn
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiberCover
open CycleQ2LiteralAbelJacobiEvaluationGerm (germStructure)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (t : Fin 3 → ℂ) (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)
private theorem moving_over_germ :
    markedToMoving V t hV ≫ structureMap V t =
    germStructure t ≫ Spec.map (CommRingCat.ofHom incidenceSeed) :=
  (markedToMoving_over V t hV).trans (congrArg (fun s => s ≫ _) (markedStructure_eq_germ V t hV))
private theorem projective_over_germ : markedProjection V t hV ≫ CycleQ2GeometricHodgeThreefold.toBase coefficients =
    germStructure t ≫ Spec.map (CommRingCat.ofHom incidenceSeed) :=
  (markedProjection_over V t hV).trans (congrArg (fun s => s ≫ _) (markedStructure_eq_germ V t hV))

include hV in
/-- The native upper column is nonzero in coherent cohomology on the moving incidence family. -/
theorem incidence_column_ne_zero (ht : AlgebraicIndependent ℚ t)
    (hreg : ∀ i, CycleQ2SeedSectionAffineInjective.ChartRegular t i) :
    projectivePullClass coefficients (structureMap V t) (projection V t) (projection_over V t) 0 ≠ 0 :=
  pullClass_nonzero_of_fiber coefficients (structureMap V t) (projection V t) (projection_over V t)
    incidenceSeed (germStructure t) (markedToMoving V t hV) (moving_over_germ t V hV) 0
    (markedProjection V t hV) rfl (projective_over_germ t V hV) (nativeGerm_no_boundary t V hV ht hreg)
/-- Coefficients that are nonzero at the marked point. -/
abbrev seedPrimeComplement := @Ideal.primeCompl _ _ (RingHom.ker incidenceSeed) (RingHom.ker_isPrime _)

include hV in
/-- The first moving column survives localization at the coefficient prime of the marked point. -/
theorem incidence_column_at_seed (ht : AlgebraicIndependent ℚ t)
    (hreg : ∀ i, CycleQ2SeedSectionAffineInjective.ChartRegular t i) :
    LocalizedModule.mkLinearMap seedPrimeComplement _
      (projectivePullClass coefficients (structureMap V t) (projection V t) (projection_over V t) 0) ≠ 0 :=
  column_localized_ne_zero coefficients (structureMap V t) (projection V t) (projection_over V t)
    incidenceSeed (germStructure t) (markedToMoving V t hV) (moving_over_germ t V hV) 0
    (markedProjection V t hV) rfl (projective_over_germ t V hV) (nativeGerm_no_boundary t V hV ht hreg)
    seedPrimeComplement (fun r => r.property)
end CycleQ2RelativeColumn
#print axioms CycleQ2RelativeColumn.incidence_column_ne_zero

#print axioms CycleQ2RelativeColumn.nativeGerm_no_boundary

#print axioms CycleQ2RelativeColumn.incidence_column_at_seed

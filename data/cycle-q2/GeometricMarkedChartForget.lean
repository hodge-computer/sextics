import Proposal.GeometricSmoothSurfaceGysin

/-! Forgetting support on a two-equation chart. See solution.md. -/

set_option autoImplicit false

noncomputable section

namespace CycleQ2SmoothSurfaceGysin

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
open CycleQ2ClosedGraphSupport (complement)
open CycleQ2InjectiveCech (AbSheaf)
open CycleQ2RelativeOpenSupport (shortExact sequence)
open CycleQ2RelativeSupportRefinement (supportMap)

private theorem comp_through_boundary {C : Type*} [Category C] [HasZeroMorphisms C]
    {A B D P Q Z : C} {u : A ⟶ B} {v : B ⟶ D} {w : A ⟶ P} {g : P ⟶ D} {d : D ⟶ Q}
    (square : u ≫ v = w ≫ g) (zero : g ≫ d = 0) (tail : Q ⟶ Z) :
    u ≫ v ≫ d ≫ tail = 0 := by
  rw [← Category.assoc, square, Category.assoc, ← Category.assoc g, zero, zero_comp, comp_zero]

variable {k : Type} [Field k] [CharZero k] {X Y : Scheme.{0}}
  (f : Y ⟶ Spec (CommRingCat.of k)) (i : X ⟶ Y) [IsClosedImmersion i]
  [SmoothOfRelativeDimension 4 f]

local instance : HasExt.{1} (AbSheaf (show TopCat from Y)) :=
  HasExt.standard _
local instance : HasDerivedCategory.{1} (AbSheaf (show TopCat from Y)) := HasDerivedCategory.standard _
private abbrev chartSingle := DerivedCategory.singleFunctor (AbSheaf (show TopCat from Y)) 0

/-- Forgetting support kills the chart class on its entire two-equation chart. -/
theorem chartClass_forget_zero (A : Chart f i) :
    (chartSingle (Y := Y)).map (CycleQ2SupportMV.π (complement i) A.U.1) ≫ chartClass f i A = 0 := by
  let E := chartSingle (Y := Y)
  let h := CycleQ2LocalPrincipalGysin.union_le A.f A.g
  let hu := CycleQ2ClosedGraphSupport.union_eq_complement i A.f A.g
    (CycleQ2SmoothTwoChartAgreement.locus_of_span _ A.U A.f A.g A.equations)
  let m := supportMap (show A.U.1 ⊓ complement i ≤ A.U.1 from inf_le_left) h hu.ge le_rfl
  have hz : E.map (sequence h).g ≫ (shortExact h).extClass.hom = 0 := by
    rw [(shortExact h).extClass_hom]
    exact comp_distTriang_mor_zero₂₃ _ (shortExact h).singleTriangle_distinguished
  let π := CycleQ2SupportMV.π (complement i) A.U.1
  have hm : E.map π ≫ E.map m.τ₃ = E.map m.τ₂ ≫ E.map (sequence h).g := by
    rw [← E.map_comp, ← E.map_comp]
    exact congrArg E.map m.comm₂₃.symm
  exact comp_through_boundary hm hz _

end CycleQ2SmoothSurfaceGysin

#print axioms CycleQ2SmoothSurfaceGysin.chartClass_forget_zero

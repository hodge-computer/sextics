import Proposal.GeometricMarkedUpperInvariance
import Proposal.GeometricMarkedProjectiveTrace
import Proposal.GeometricMarkedUpperFamily
import Proposal.GeometricLiteralNonzeroSweptRestriction

/-!
# The upper residue columns and the marked curve trace from common representatives

On the hypersurface over the sextic coefficient ring, invert a pair of homogeneous derivatives.
Each of the thirty-three upper columns comes from forms on these charts. The two-forms
for column zero specialize to the class with signed nonzero trace on the marked curve.

Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md.
-/

noncomputable section
namespace CycleQ2MarkedColumnSpread
open MvPolynomial AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2MonicGenericAmbientChart (K genericCoeff rawPoint)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2LiteralIncidenceNormalizedSlice (MonicRing rawToMonic)
open CycleQ2GenericSexticGradient (CoeffRing universalF)
open CycleQ2IncidenceEquations CycleQ2IncidenceNormalForm CycleQ2GeometricIncidenceProj
open CycleQ2GeometricHodgeThreefold (equation)
open CycleQ2NativeDoublePoleVertex (generic)
open CycleQ2NativeUpperFrame (upperPolynomial)
open CycleQ2MarkedHomogeneousLifts

def genericCoefficients : CoeffRing →ₐ[ℂ] K where
  toRingHom := coeff
  commutes' z := by
    change algebraMap MonicRing K (rawToMonic (rawPoint (C z))) = _
    rw [show rawPoint (C z) = C z from aeval_C _ _]
    rw [CycleQ2LiteralIncidenceNormalizedSlice.rawToMonic,eval₂Hom_C]
    exact (IsScalarTower.algebraMap_apply ℂ MonicRing K z).symm

theorem generic_equation : MvPolynomial.map genericCoefficients.toRingHom universalF = equation coeff := rfl
theorem generic_numerator : MvPolynomial.map genericCoefficients.toRingHom numerator = generic (upperPolynomial 0) := by
  rw [CycleQ2MarkedUpperInvariance.marked_upper_numerator]
  simp [numerator]

end CycleQ2MarkedColumnSpread
end

noncomputable section
namespace CycleQ2MarkedColumnSpread
open MvPolynomial AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2MonicGenericAmbientChart (K)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2GenericSexticGradient (CoeffRing universalF)
open CycleQ2GeometricHodgeThreefold (equation coordinateOpen)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2NativeDoublePoleVertex (generic)
open CycleQ2NativeUpperFrame (upperPolynomial)
open CycleQ2MarkedResidueSpread
open CycleQ2MarkedRelativeResidue (relative)
open CycleQ2MarkedHomogeneousLifts
open CycleQ2GenericDoublePoleResidue
open CycleQ2GenericDoublePoleAtlas (gradientPatch normalIndex)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem upper_generic (n : Fin 33) : MvPolynomial.map genericCoefficients.toRingHom (upperNumerator n) =
    generic (upperPolynomial n) := by
  classical
  ext d
  simp only [upperNumerator,upperPolynomial,generic,coeff_map,coeff_weightedHomogeneousComponent,coeff_monomial]
  rw [CycleQ2WeightedPoleJets.labelExponent, CycleQ2GeometricHiggsGradedIndices.exp_upperIndex]
  split_ifs <;> simp

private theorem value_eq {L S : Type} [Field L] [CommRing S] [Algebra ℂ L] [Algebra L S]
    (e : CoeffRing →ₐ[ℂ] L) (y : Fin 5 → S) (p : P CoeffRing) :
    value ℂ e y p = aeval y (MvPolynomial.map e.toRingHom p) := by
  rw [aeval_def,eval₂_map]
  rfl

section Generic
variable (a : Fin 4) (W : ambient.Opens) (h : W ≤ coordinateOpen coeff a)
local instance baseAlgebra : Algebra ℂ (Sec structureMap W) :=
  ((algebraMap K (Sec structureMap W)).comp (algebraMap ℂ K)).toAlgebra
local instance baseTower : IsScalarTower ℂ K (Sec structureMap W) :=
  IsScalarTower.of_algebraMap_eq' rfl
private theorem generic_zero :
    value ℂ genericCoefficients (coordinates a W h) universalF = 0 := by
  rw [value_eq,generic_equation]; exact equation_zero a W h
private theorem generic_deriv (i : Fin 5) :
    value ℂ genericCoefficients (coordinates a W h) (pderiv i universalF) =
      (CycleQ2WeightedChartTransition.evaluateAlg coeff a W h) (pderiv i (equation coeff)) := by
  rw [value_eq,←pderiv_map,generic_equation,evaluateCoordinates]
private theorem generic_unit (i : Fin 16) (hi : W ≤ gradientPatch i) :
    IsUnit (value ℂ genericCoefficients (coordinates a W h) (pderiv (normalIndex i) universalF)) := by
  rw [generic_deriv,←evaluateCoordinates]
  exact isUnit_iff_exists_inv'.mpr ⟨_,normalInverses_mul i a W h hi⟩
variable (i j : Fin 16) (hi : W ≤ gradientPatch i) (hj : W ≤ gradientPatch j)
def genericPoint : Chart universalF (normalIndex i) (normalIndex j) →ₐ[ℂ] Sec structureMap W :=
  evaluate ℂ universalF _ _ genericCoefficients (coordinates a W h) (generic_zero a W h)
    (generic_unit a W h i hi) (generic_unit a W h j hj)

theorem upper_column_vertex (n : Fin 33) :
    relative ℂ K 3 (deRhamMap (genericPoint a W h i j hi hj) 3 (upperVertexSection n (normalIndex i) (normalIndex j))) =
      chartVertex (generic (upperPolynomial n)) a W h i := by
  have e := upper_vertex_on_fiber genericCoefficients (coordinates a W h) (generic_zero a W h)
    (normalIndex i) (normalIndex j) (generic_unit a W h i hi) (generic_unit a W h j hj) n
  rw [generic_equation,upper_generic,generic_deriv] at e
  exact e
theorem upper_column_edge (n : Fin 33) :
    relative ℂ K 2 (deRhamMap (genericPoint a W h i j hi hj) 2 (upperEdgeSection n (normalIndex i) (normalIndex j))) =
      chartEdge (generic (upperPolynomial n)) a W h i j := by
  have e := upper_edge_on_fiber genericCoefficients (coordinates a W h) (generic_zero a W h)
    (normalIndex i) (normalIndex j) (generic_unit a W h i hi) (generic_unit a W h j hj) n
  simp only [upper_generic,generic_deriv] at e
  exact e
end Generic

section Seed
open CycleQ2LiteralAbelJacobiContraction (T)
open CycleQ2GeometricLiteralDirection (ambientTest)
open CycleQ2IncidenceEquations (smoothF)
open CycleQ2WeightedCechEdges (edgeForm)
open CycleQ2WeightedVertexOrientation (vertexForm)
variable {S : Type} [CommRing S] [Algebra ℂ S] (a : Fin 4) (f : T a →ₐ[ℂ] S)
local notation "y" => (fun l => physical a f (X l))
private theorem seed_zero : value ℂ seedCoefficients y universalF = 0 := by
  rw [value_eq,seed_equation,physical_aeval,physical_seed]
private theorem seed_deriv (l : Fin 5) :
    value ℂ seedCoefficients y (pderiv l universalF) = physicalPartial a f l := by
  rw [value_eq,←pderiv_map,seed_equation,physical_aeval]
variable (i j : Fin 5) (hi : IsUnit (physicalPartial a f i)) (hj : IsUnit (physicalPartial a f j))
def markedPoint : Chart universalF i j →ₐ[ℂ] S :=
  evaluate ℂ universalF i j seedCoefficients y (seed_zero a f)
    ((seed_deriv a f i).symm ▸ hi) ((seed_deriv a f j).symm ▸ hj)

theorem marked_vertex :
    relative ℂ ℂ 3 (deRhamMap (markedPoint a f i j hi hj) 3 (vertexSection i j)) =
      vertexForm ℂ geometricWeight y (smoothF 57 Complex.I) ambientTest i (Ring.inverse (physicalPartial a f i)) := by
  have e := vertex_fiber ℂ universalF i j geometricWeight numerator seedCoefficients y (seed_zero a f)
    ((seed_deriv a f i).symm ▸ hi) ((seed_deriv a f j).symm ▸ hj)
  simp only [seed_equation,seed_numerator,seed_deriv] at e
  exact e
theorem marked_edge :
    relative ℂ ℂ 2 (deRhamMap (markedPoint a f i j hi hj) 2 (edgeSection i j)) =
      residueEdge a f (fun l => Ring.inverse (physicalPartial a f l)) i j := by
  have e := edge_fiber ℂ universalF i j geometricWeight numerator seedCoefficients y (seed_zero a f)
    ((seed_deriv a f i).symm ▸ hi) ((seed_deriv a f j).symm ▸ hj)
  simp only [seed_numerator,seed_deriv,physical_aeval] at e
  exact e
end Seed
end CycleQ2MarkedColumnSpread
end

noncomputable section
namespace CycleQ2MarkedColumnSpread
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2GeometricHodgeThreefold (coordinateOpen)
open CycleQ2GenericDoublePoleAtlas (gradientPatch gradientPatch_le_chart chartIndex normalIndex gradientCover)
open CycleQ2GenericDoublePoleResidue
open CycleQ2MonicGenericAmbientChart (K)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2NativeUpperFrame (upperClass upperPolynomial upperPolynomial_homogeneous)
open CycleQ2NativeDoublePoleVertex (generic)
open CycleQ2DoublePoleCech (ResidueSections)
open CycleQ2MarkedRelativeResidue (relative)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] baseAlgebra baseTower
variable (n : Fin 33)
private abbrev nativeSections (n : Fin 33) := residueSections (generic (upperPolynomial n)) (upperPolynomial_homogeneous n)
def genericVertex (i : Fin 16) (W : ambient.Opens) (hi : W ≤ gradientPatch i) :=
  relative ℂ K 3 (deRhamMap (genericPoint (chartIndex i) W (hi.trans (gradientPatch_le_chart i)) i i hi hi)
    3 (upperVertexSection n (normalIndex i) (normalIndex i)))
def genericEdge (i j : Fin 16) (W : ambient.Opens) (hi : W ≤ gradientPatch i) (hj : W ≤ gradientPatch j) :=
  relative ℂ K 2 (deRhamMap (genericPoint (chartIndex i) W (hi.trans (gradientPatch_le_chart i)) i j hi hj)
    2 (upperEdgeSection n (normalIndex i) (normalIndex j)))

theorem genericVertex_eq (i W hi) : genericVertex n i W hi = (nativeSections n).vertex i W hi :=
  upper_column_vertex _ _ _ i i hi hi n
theorem genericEdge_eq (i j W hi hj) : genericEdge n i j W hi hj = (nativeSections n).edge i j W hi hj :=
  upper_column_edge _ _ _ i j hi hj n

def sections : ResidueSections structureMap gradientCover where
  vertex := genericVertex n
  edge := genericEdge n
  vertex_res i W U hi h := by simp only [genericVertex_eq,(nativeSections n).vertex_res]
  edge_res i j W U hi hj h := by simp only [genericEdge_eq,(nativeSections n).edge_res]
  vertex_closed i W hi := by rw [genericVertex_eq]; exact (nativeSections n).vertex_closed i W hi
  edge_diff i j W hi hj := by rw [genericEdge_eq,genericVertex_eq,genericVertex_eq]; exact (nativeSections n).edge_diff i j W hi hj
  triangle i j k W hi hj hk := by simp only [genericEdge_eq]; exact (nativeSections n).triangle i j k W hi hj hk

private theorem sections_ext {A B : ResidueSections structureMap gradientCover}
    (hv : A.vertex = B.vertex) (he : A.edge = B.edge) : A=B := by
  cases A; cases B; cases hv; cases he; rfl

theorem sections_eq : sections n = nativeSections n :=
  sections_ext (funext fun i => funext fun W => funext (genericVertex_eq n i W))
    (funext fun i => funext fun j => funext fun W => funext fun hi => funext (genericEdge_eq n i j W hi))

open CycleQ2NativeWeightedCover (ambientToField)
open CycleQ2NativeGenericDoublePoleResidue (hasCover)
open CycleQ2GenericHodgeModel (genericHodgeIso_inv_over)
local instance nativeSeparated : CycleQ2LiteralIncidenceGenericCorrespondence.genericAmbient.IsSeparated :=
  CycleQ2NativeWeightedCover.ambient_separated

/-- Specializing the common representatives on the generic fiber, then taking their ordinary
de Rham class on the native incidence model, recovers the specified native upper column. -/
theorem generic_class :
    H_dR_pullback genericHodgeIso_inv_over hasCover ⟨gradientCover⟩ 3 ((sections n).cohomologyClass ⟨gradientCover⟩) =
      upperClass n := by
  rw [sections_eq]
  rfl
end CycleQ2MarkedColumnSpread
end

noncomputable section
namespace CycleQ2MarkedColumnSpread
open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (universalF)
open CycleQ2MarkedHomogeneousLifts CycleQ2MarkedGradientCover
open CycleQ2LiteralThreefoldHodgeCech CycleQ2LiteralAmbientCharts
open CycleQ2IncidenceChartDerivatives CycleQ2LiteralThreefoldResidueChartMaps
open CycleQ2LiteralThreefoldLiftTransition CycleQ2LiteralThreefoldTestEdges CycleQ2LiteralThreefoldLiftDifference
open CycleQ2GeometricSheafLocalIso CycleQ2FiniteInjectiveCech CycleQ2FiniteCechHOne
open CycleQ2MarkedRelativeResidue (relative)
attribute [local instance] complexOn sourceFixedAlgebra sourceFixedTower
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance : HasExt.{1} (CycleQ2InjectiveCech.AbSheaf (show TopCat from Threefold)) := HasExt.standard _

private theorem normal_unit (v : Vertex) (W : Threefold.Opens) (hv : W ≤ patch v) :
    IsUnit (physicalPartial v.1 (point v W hv) (idx v)) :=
  isUnit_iff_exists_inv'.mpr ⟨_,(physical_gradientUnit v.1 v.2 _ _).mp (valid v W hv)⟩

private theorem other_unit (u v : Vertex) (h : u.1 ≤ v.1) (W : Threefold.Opens)
    (hu : W ≤ patch u) (hv : W ≤ patch v) : IsUnit (physicalPartial v.1 (point v W hv) (idx u)) := by
  rcases u with ⟨i,a⟩; rcases v with ⟨j,b⟩
  change i ≤ j at h
  rcases h.eq_or_lt with h | h
  · subst j
    exact normal_unit (i,a) W hu
  · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq (ne_of_gt h)
    let H := le_inf (hu.trans (patch_le _)) (hv.trans (patch_le _))
    let g := overlapAlgebraMap i k W H
    have hs : g.comp (sourceMap i k) = point (i,a) W hu := overlapAlgebraMap_source i k W H
    have ht : g.comp (fixedTargetMap i k) = point (i.succAbove k,b) W hv := overlapAlgebraMap_target i k W H
    have e := (physical_gradientUnit i a _ _).mp (valid (i,a) W hu)
    have ha : physicalUnit i (g.comp (sourceMap i k)) (idx (i,a)) _ := hs.symm ▸ e
    have hh := transport_inverse i k g (idx (i,a)) _ ha
    change _ * physicalPartial _ (g.comp (fixedTargetMap i k)) (idx (i,a)) = 1 at hh
    rw [ht] at hh
    exact isUnit_iff_exists_inv'.mpr ⟨_,hh⟩

def positive (u v : Vertex) (h : u.1 ≤ v.1) (W : Threefold.Opens) (hu : W ≤ patch u) (hv : W ≤ patch v) :=
  realize W (relative ℂ ℂ 2 (deRhamMap (markedPoint v.1 (point v W hv) (idx u) (idx v)
    (other_unit u v h W hu hv) (normal_unit v W hv)) 2 (upperEdgeSection 0 (idx u) (idx v))))

theorem positive_eq (u v : Vertex) (h : u.1 ≤ v.1) (W : Threefold.Opens) (hu : W ≤ patch u) (hv : W ≤ patch v) :
    positive u v h W hu hv = projectiveValue u v W hv := by
  unfold positive
  rw [upper_zero_edge]
  exact congrArg (realize W) (marked_edge v.1 (point v W hv) (idx u) (idx v) (other_unit u v h W hu hv)
    (normal_unit v W hv))

def markedCochain : One HodgeSheaf patch := fun u v =>
  if h : v.1 < u.1 then -positive v u h.le _ inf_le_right inf_le_left
  else positive u v (le_of_not_gt h) _ inf_le_left inf_le_right

theorem markedCochain_eq : markedCochain = projectiveOne := by
  funext u v
  unfold markedCochain projectiveOne orderedValue
  split_ifs with h
  · exact congrArg Neg.neg (positive_eq _ _ _ _ _ _)
  · exact positive_eq _ _ _ _ _ _

theorem marked_closed : IsOneCocycle HodgeSheaf patch markedCochain :=
  markedCochain_eq.symm ▸ projectiveOne_closed

def markedClass : Hodge21 := cechOneClass patch cover markedCochain marked_closed

theorem markedClass_eq : markedClass = projectiveTestClass := by
  unfold markedClass projectiveTestClass
  congr 1
  exact markedCochain_eq

open CycleQ2LiteralAbelJacobiEvaluationDerived CycleQ2LiteralAbelJacobiQPullbackDerived
  CycleQ2LiteralMovingResidueCurve CycleQ2LiteralMovingCurveDifferentialNonzero
  CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiberCover
  CycleQ2LiteralMovingResidueAdjunction.AffineFrame CycleQ2LiteralProjectiveIntersections

theorem marked_trace (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t)
    (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)
    (hreg : ∀ i, CycleQ2SeedSectionAffineInjective.ChartRegular t i) :
    differentialTrace t hreg (timeHodge t ht V hV (qHodge V t markedClass)) =
      -differentialTrace t hreg (curveClass t) ∧
    differentialTrace t hreg (timeHodge t ht V hV (qHodge V t markedClass)) ≠ 0 := by
  rw [markedClass_eq]
  exact projective_trace t ht V hV hreg

end CycleQ2MarkedColumnSpread
end

#print axioms CycleQ2MarkedColumnSpread.generic_class
#print axioms CycleQ2MarkedColumnSpread.marked_trace

noncomputable section
open CategoryTheory AlgebraicGeometry
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2IncidenceSeedFiberCover (seedBasePoint)
open CycleQ2SeedSectionAffineInjective (ChartRegular)
open CycleQ2LiteralCompletedHodgePullback
namespace CycleQ2MarkedColumnSpread
local instance (X : Scheme.{0}) : HasExt.{1} (CycleQ2InjectiveCech.AbSheaf (show TopCat from X)) :=
  HasExt.standard _

/-- The common representative of the first native column detects both proper
models of the marked surface by pullback in coherent cohomology. -/
theorem marked_surface_restrictions (t : Fin 3 → ℂ) (hi : AlgebraicIndependent ℚ t)
    (hreg : ∀ i, ChartRegular t i) (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V) :
    pullToModel (completionMap V t) markedClass ≠ 0 ∧
    pullToModel (sweptMap V t) markedClass ≠ 0 := by
  rw [markedClass_eq, CycleQ2MarkedGradientCover.projectiveTestClass_eq]
  exact CycleQ2LiteralNonzeroSweptRestriction.proper_restrictions_nonzero t hi hreg V hV
end CycleQ2MarkedColumnSpread
#print axioms CycleQ2MarkedColumnSpread.marked_surface_restrictions

end

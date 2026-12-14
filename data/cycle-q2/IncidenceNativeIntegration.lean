import Proposal.GeometricMarkedUpperInvariance
import Proposal.MarkedCoefficient
import Proposal.GeometricMarkedUpperFamily
import Proposal.GeometricHodgeTwistConstantSections
import Proposal.GeometricRelativeRowSpecialization
import Proposal.GenericNativeHodgeComparison
import Proposal.IncidenceLaurentSpecialization
import Proposal.IncidenceTraceRow
import Proposal.IncidenceCurveIntegration

/-!
# Specializing the upper residue columns on the marked and generic fibers

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-!
## The upper residue columns and the marked curve trace from common representatives

On the hypersurface over the sextic coefficient ring, invert a pair of homogeneous derivatives.
Each of the thirty-three upper columns comes from forms on these charts. The two-forms
for column zero specialize to the class with signed nonzero trace on the marked curve.

Adapted from the common chart comparison in commit 91856969.
Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

section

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
attribute [local instance] baseAlgebra baseTower
variable (n : Fin 33)
private abbrev nativeSections (n : Fin 33) := residueSections (generic (upperPolynomial n)) (upperPolynomial_homogeneous n)
def genericVertex (i : Fin gradientCover.m) (W : ambient.Opens) (hi : W ≤ gradientCover.open_ i) :=
  relative ℂ K 3 (deRhamMap (genericPoint (chartIndex i) W (hi.trans (gradientPatch_le_chart i)) i i hi hi)
    3 (upperVertexSection n (normalIndex i) (normalIndex i)))
def genericEdge (i j : Fin gradientCover.m) (W : ambient.Opens) (hi : W ≤ gradientCover.open_ i)
    (hj : W ≤ gradientCover.open_ j) :=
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
  unfold upperClass CycleQ2NativeGenericDoublePoleResidue.nativeResidue residueClass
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
  exact CycleQ2MarkedCoefficient.marked_trace t ht V hV hreg

end CycleQ2MarkedColumnSpread
end

end

/-!
## The gradient opens after coefficient change

On every subopen of a weight-one chart, pulling a homogeneous polynomial
along the projective coefficient morphism evaluates the coefficientwise
image in the new chart. In particular the gradient opens pull back exactly.

Adapted from the torus calculation in GeometricHodgeTwistConstantSections.
-/

section

noncomputable section
namespace CycleQ2IncidenceTimeTrace

open CategoryTheory AlgebraicGeometry HomogeneousLocalization MvPolynomial
open CycleQ2GeometricHodgeThreefold CycleQ2HodgeTwistCoefficientChange
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2HodgeTwistRatios (normalized)
open CycleQ2WeightedChartTransition (gradientOpen normalOn gradientOpen_le evaluate evaluate_eq_normalized)
open CycleQ2GradedAwaySpecialization (awayMapOfEq_mk)

variable {R S : Type} [CommRing R] [CommRing S] (φ : CoeffRing →+* R) (ρ : R →+* S)
  (i : Fin 4) (U : (threefold φ).Opens) (W : (threefold (ρ.comp φ)).Opens)
  (hU : U ≤ coordinateOpen φ i) (hW : W ≤ coordinateOpen (ρ.comp φ) i)
  (h : W ≤ morphism φ ρ ⁻¹ᵁ U)

theorem pull_normalized {n : ℕ} (p : cone φ) (hp : p ∈ grade φ n) :
    (morphism φ ρ).appLE U W h (normalized φ i p hp U hU) =
      normalized (ρ.comp φ) i (gradedMap φ ρ p) ((gradedMap φ ρ).map_mem hp) W hW := by
  let z : ChartRing φ i := Away.mk (grade φ) (weightOne_mem_grade φ i) n p (by simpa using hp)
  have ht := ConcreteCategory.congr_hom (chart_section_square φ ρ i) z
  change (morphism φ ρ).appLE (coordinateOpen φ i) (coordinateOpen (ρ.comp φ) i)
      (morphism_preimage_coordinate φ ρ i).ge
      (Proj.awayToSection (grade φ) (coord φ i.castSucc) z) =
    Proj.awayToSection (grade (ρ.comp φ)) (coord (ρ.comp φ) i.castSucc) (chartMap φ ρ i z) at ht
  refine (CycleQ2ChartSectionPullback.restriction_square (morphism φ ρ) hU
    (morphism_preimage_coordinate φ ρ i).ge hW h
    (Proj.awayToSection (grade φ) (coord φ i.castSucc) z)).trans ?_
  rw [ht]
  apply congrArg ((threefold (ρ.comp φ)).presheaf.map (homOfLE hW).op)
  apply congrArg (Proj.awayToSection (grade (ρ.comp φ)) (coord (ρ.comp φ) i.castSucc))
  exact awayMapOfEq_mk (gradedMap φ ρ) (coord φ i.castSucc)
    (coord (ρ.comp φ) i.castSucc) (gradedMap_coord φ ρ i.castSucc)
    (weightOne_mem_grade φ i) (weightOne_mem_grade (ρ.comp φ) i) n p (by simpa using hp)

theorem pull_polynomial {n : ℕ} (p : MvPolynomial (Fin 5) R)
    (hp : p.IsWeightedHomogeneous geometricWeight n) :
    (morphism φ ρ).appLE U W h (evaluate φ i U hU p) =
      evaluate (ρ.comp φ) i W hW (MvPolynomial.map ρ p) := by
  have hs : (MvPolynomial.map ρ p).IsWeightedHomogeneous geometricWeight n := by
    intro d hd
    apply hp
    intro hz
    apply hd
    rw [MvPolynomial.coeff_map, hz, map_zero]
  rw [evaluate_eq_normalized φ i U hU p hp, evaluate_eq_normalized (ρ.comp φ) i W hW _ hs]
  exact pull_normalized φ ρ i U W hU hW h (quotient φ p) (quotient_mem_grade φ p hp)

theorem pull_coordinate (j : Fin 5) :
    (morphism φ ρ).appLE U W h (evaluate φ i U hU (X j)) =
      evaluate (ρ.comp φ) i W hW (X j) := by
  rw [pull_polynomial φ ρ i U W hU hW h _ (isWeightedHomogeneous_X R geometricWeight j),
    MvPolynomial.map_X]

private theorem normal_eq (k : Fin 4) : normalOn φ i k =
    evaluate φ i (coordinateOpen φ i) le_rfl (pderiv (i.castSucc.succAbove k) (equation φ)) := by
  rw [normalOn, ← CycleQ2HodgeEuler.partial_succAbove]
  rfl

theorem pull_normal (k : Fin 4) :
    (morphism φ ρ).appLE _ _ (morphism_preimage_coordinate φ ρ i).ge (normalOn φ i k) =
      normalOn (ρ.comp φ) i k := by
  let j := i.castSucc.succAbove k
  have hb : ∀ l : Fin 5, geometricWeight l ≤ 6 := by intro l; fin_cases l <;> decide
  have hp : (pderiv j (equation φ)).IsWeightedHomogeneous geometricWeight (6 - geometricWeight j) :=
    (equation_homogeneous φ).pderiv (Nat.sub_add_cancel (hb j))
  rw [normal_eq, normal_eq, pull_polynomial φ ρ i _ _ le_rfl le_rfl _ _ hp,
    ← pderiv_map, equation_map]

theorem pull_gradient (k : Fin 4) :
    morphism φ ρ ⁻¹ᵁ gradientOpen φ i k = gradientOpen (ρ.comp φ) i k := by
  have he := Scheme.basicOpen_appLE (morphism φ ρ) _ _ (morphism_preimage_coordinate φ ρ i).ge (normalOn φ i k)
  rw [pull_normal] at he
  have hu : morphism φ ρ ⁻¹ᵁ gradientOpen φ i k ≤ coordinateOpen (ρ.comp φ) i :=
    ((morphism φ ρ).preimage_mono (gradientOpen_le φ i k)).trans (morphism_preimage_coordinate φ ρ i).le
  exact (inf_eq_right.mpr hu).symm.trans he.symm

end CycleQ2IncidenceTimeTrace
end

/-!
### The generic specialized column is the native incidence edge

The pullback of the projective test row from the raw coefficient family
is the edge of the original normalized column in the generic Hodge model,
on the same sixteen opens and in their specified order.
-/

noncomputable section
namespace CycleQ2IncidenceTimeTrace

open CategoryTheory AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham
open CycleQ2MonicGenericAmbientChart (K genericCoeff rawPoint)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2GeometricHodgeThreefold (threefold toBase coordinateOpen)
open CycleQ2RelativeColumn (patch fiberRow fiberRow_appLE chartEdge edge_eq_chart)
open CycleQ2GenericDoublePoleAtlas (gradientPatch gradientPatch_le_chart gradientCover indices chartIndex normalIndex)
open CycleQ2WeightedChartTransition (gradientOpen_le evaluate)
open CycleQ2HodgeTwistCoefficientChange (morphism)
open CycleQ2IncidenceTraceRow (column)
open CycleQ2GenericHodgeModel (generic_cartesian)

abbrev rawMap := morphism rawPoint genericCoeff
abbrev raw_over : rawMap ≫ toBase rawPoint = toBase coeff ≫ Spec.map (CommRingCat.ofHom genericCoeff) :=
  generic_cartesian.w.symm

theorem generic_patch (i : Fin 16) : rawMap ⁻¹ᵁ patch rawPoint i = gradientPatch i :=
  pull_gradient rawPoint genericCoeff (indices i).1 (indices i).2

private theorem native_edge (i j : Fin 16) (W : (threefold coeff).Opens) (hi : W ≤ gradientPatch i)
    (hj : W ≤ gradientPatch j) :
    chartEdge (B := Sec (toBase coeff) W) coeff
      (fun k => evaluate coeff (chartIndex i) W (hi.trans (gradientPatch_le_chart i)) (MvPolynomial.X k))
      0 (normalIndex i) (normalIndex j) = column.edge i j W hi hj := by
  refine (edge_eq_chart coeff 0 (chartIndex i) W (hi.trans (gradientPatch_le_chart i)) i j).symm.trans ?_
  unfold CycleQ2RelativeColumn.edge
  have he : CycleQ2RelativeColumn.numerator coeff 0 =
      CycleQ2NativeDoublePoleVertex.generic (CycleQ2NativeUpperFrame.upperPolynomial 0) :=
    CycleQ2MarkedColumnSpread.upper_generic 0
  rw [he]
  rfl

abbrev source := fun i => rawMap ⁻¹ᵁ patch rawPoint i

theorem native_row (α : Fin 2 → Fin 16)
    (h : opensInter gradientPatch α ≤ opensInter source α) :
    deRhamSecRes (toBase coeff) h 2 (fiberRow rawPoint genericCoeff (toBase coeff) rawMap raw_over 0 α) =
      column.edges α := by
  let i := α 0
  let j := α 1
  let W := opensInter gradientPatch α
  let O := opensInter (patch rawPoint) α
  have hO : O ≤ coordinateOpen rawPoint (chartIndex i) :=
    (opensInter_le (patch rawPoint) α 0).trans (gradientOpen_le _ _ _)
  have hi := opensInter_le gradientPatch α 0
  have hj := opensInter_le gradientPatch α 1
  have hW : W ≤ coordinateOpen coeff (chartIndex i) := hi.trans (gradientPatch_le_chart i)
  have hwf : W ≤ rawMap ⁻¹ᵁ O := opensInter_preimage_le (f := rawMap) (V := gradientPatch)
    (W := patch rawPoint) (fun l => (generic_patch l).ge) α
  rw [fiberRow_appLE rawPoint genericCoeff (toBase coeff) rawMap raw_over 0 α (chartIndex i) hO W h hwf]
  refine Eq.trans ?_ (native_edge i j W hi hj)
  apply congrArg (fun z : Fin 5 → Sec (toBase coeff) W => chartEdge coeff z 0 (normalIndex i) (normalIndex j))
  funext l
  exact pull_coordinate rawPoint genericCoeff (chartIndex i) O W hO hW hwf l

open CycleQ2RelativeHodgePullback (pull inter_le)
open CycleQ2RelativeColumn (fiberRow_pull pullback_restrict)

variable {X : Scheme} (s : X ⟶ Spec (CommRingCat.of K))
    (q : X ⟶ threefold coeff) (hq : q ≫ toBase coeff = s)
    (r : X ⟶ threefold rawPoint) (hr : r ≫ toBase rawPoint = s ≫ Spec.map (CommRingCat.ofHom genericCoeff))
    (he : q ≫ rawMap = r)

include he in
theorem patch_eq (i : Fin 16) :
    r ⁻¹ᵁ patch rawPoint i = q ⁻¹ᵁ gradientPatch i := by
  subst r
  rw [Scheme.Hom.comp_preimage, generic_patch]

theorem native_pull :
    let W := fun i => r ⁻¹ᵁ patch rawPoint i
    pull hq W gradientPatch id (fun i => (patch_eq q r he i).le) 2 1 column.edges =
      fiberRow rawPoint genericCoeff s r hr 0 := by
  subst r
  intro W
  refine Eq.trans ?_ (fiberRow_pull genericCoeff hq rawPoint raw_over 0)
  funext α
  let hV := opensInter_mono (V := gradientPatch) (V' := source) (fun i => (generic_patch i).ge) α
  let hw := opensInter_preimage_le q (V := W) (W := gradientPatch)
    (fun i => (patch_eq q _ rfl i).le) α
  change deRhamMap (secPullback hq hw) 2 (column.edges α) = _
  rw [← native_row α hV]
  exact pullback_restrict hq hV hw 2 _

end CycleQ2IncidenceTimeTrace
end

/-!
### The finite pencil test on the native generic incidence edge

Identify the row specialized from the marked time chart with the coherent
class used to define component values on the generic graph. The comparison uses the
canonical Cartesian square of generic threefolds.
-/

noncomputable section
namespace CycleQ2IncidenceTimeTrace
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham
open CycleQ2LiteralIncidenceNormalizedSlice (MonicRing)

local notation "K" => FractionRing MonicRing

open CycleQ2RelativeColumn (patch projectivePullClass columnPullAgrees specialize_hodgeClass)
open CycleQ2GeometricHodgeThreefold (threefold toBase)
open CycleQ2MonicGenericAmbientChart (rawPoint genericCoeff)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2GenericDoublePoleAtlas (gradientCover gradientPatch gradientPatch_cover)
open CycleQ2IncidenceBoundaryColumn (edgeClass edge_closed)
open CycleQ2IncidenceTraceRow (column)
open CycleQ2RelativeRowSpecialization (onClass)
open CycleQ2MarkedTimeCohomology (forgetTime)
open CycleQ2GenericHodgeModel (generic_cartesian)

section Comparison

variable {X Y : Scheme} (s : X ⟶ Spec (CommRingCat.of K))
    (g : Y ⟶ threefold rawPoint) (f : X ⟶ Y)
    (hf : f ≫ g ≫ toBase rawPoint = s ≫ Spec.map (CommRingCat.ofHom genericCoeff))

include hf in
/-- The induced spatial morphism to the generic threefold in its Hodge model. -/
def modelMap : X ⟶ threefold coeff := generic_cartesian.lift s (f ≫ g) ((Category.assoc _ _ _).trans hf).symm

theorem modelMap_over : modelMap s g f hf ≫ toBase coeff = s := generic_cartesian.lift_fst _ _ _

theorem modelMap_raw : modelMap s g f hf ≫ rawMap = f ≫ g := generic_cartesian.lift_snd _ _ _

include hf in
theorem generic_cover :
    (⨆ i, f ⁻¹ᵁ g ⁻¹ᵁ patch rawPoint i) = ⊤ := by
  apply top_unique
  intro x _
  have h : modelMap s g f hf x ∈ ⨆ i, gradientPatch i := by rw [gradientPatch_cover]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp h
  exact Opens.mem_iSup.mpr ⟨i, (patch_eq _ _ (modelMap_raw s g f hf) i).ge hi⟩

variable (hA : ∀ i, IsAffineOpen (f ⁻¹ᵁ g ⁻¹ᵁ patch rawPoint i))

include hf hA in
def genericCover : FinAffineCover X :=
  ⟨16, fun i => f ⁻¹ᵁ g ⁻¹ᵁ patch rawPoint i, hA, generic_cover s g f hf⟩

/-- The native edge of the generic spatial map on the full gradient cover. -/
abbrev nativeEdge :=
  edgeClass (modelMap_over s g f hf) (genericCover s g f hf hA) gradientCover id
    (fun i => (patch_eq _ _ (modelMap_raw s g f hf) i).le) column

theorem native_class :
    let r := g ≫ toBase rawPoint
    let W := fun i => g ⁻¹ᵁ patch rawPoint i
    let U := fun i => f ⁻¹ᵁ W i
    onClass genericCoeff s r hf U W id (fun _ => le_rfl) 2 (projectivePullClass rawPoint r g rfl 0) =
      nativeEdge s g f hf hA := by
  intro r W U
  have hr : (f ≫ g) ≫ toBase rawPoint = s ≫ Spec.map (CommRingCat.ofHom genericCoeff) :=
    (Category.assoc _ _ _).trans hf
  obtain ⟨hz, he⟩ := specialize_hodgeClass rawPoint genericCoeff s (f ≫ g) hr 0
  have eq := columnPullAgrees rawPoint r g rfl genericCoeff s f hf 0
  have h := native_pull s _ (modelMap_over s g f hf) _ hr (modelMap_raw s g f hf)
  let C := cechCohomComplex s U 2
  refine (eq.trans he).trans ?_
  exact (C.mkH_eq_mkH_iff 1 _ _ hz (edge_closed (modelMap_over s g f hf) (genericCover s g f hf hA)
    gradientCover id (fun i => (patch_eq _ _ (modelMap_raw s g f hf) i).le) column)).mpr
    ((sub_eq_zero.mpr h.symm).symm ▸ Submodule.zero_mem _)

end Comparison

end CycleQ2IncidenceTimeTrace
end

end

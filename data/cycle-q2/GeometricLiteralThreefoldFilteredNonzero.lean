import Proposal.GeometricLiteralThreefoldFilteredCechQuotient
import Proposal.GeometricLiteralNonzeroSweptRestriction

/-!
# Detection of the filtered threefold test by the original moving curve

The total Cech cocycle retains both its vertex three-forms and its overlap
two-forms. Projection to ordinary H-one of two-forms is detected by the
signed trace of the genuine marked moving curve. This proves nonvanishing
in the actual filtration-two Cech quotient. No comparison with unfiltered
de Rham cohomology or with the protected rational four-form is asserted.

Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md.
-/

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2LiteralThreefoldFilteredNonzero

open AlgebraicGeometry CategoryTheory
open CycleQ2LiteralThreefoldFilteredCechQuotient
open CycleQ2LiteralThreefoldTestClass (ambientTestClass)
open CycleQ2LiteralAbelJacobiEvaluationDerived (timeHodge)
open CycleQ2LiteralAbelJacobiQPullbackDerived (qHodge)
open CycleQ2LiteralMovingCurveDifferentialNonzero
open CycleQ2LiteralThreefoldCurvePairing (signed_class)
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2IncidenceSeedFiberCover (seedBasePoint)
open CycleQ2SeedSectionAffineInjective (ChartRegular)

local instance (X : Scheme.{0}) : HasExt.{1} (CycleQ2InjectiveCech.AbSheaf (show TopCat from X)) :=
  HasExt.standard _

variable (t : Fin 3 → ℂ) (hi : AlgebraicIndependent ℚ t) (hr : ∀ i, ChartRegular t i)
  (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)

/-- The actual curve trace after the genuine sheaf-cohomology projection. -/
def detector : FilteredCechHThree →+ ℂ :=
  (differentialTrace t hr).comp ((timeHodge t hi V hV).comp
    ((qHodge V t).comp hodgeProjection))

theorem detector_testClass :
    detector t hi hr V hV testClass = -differentialTrace t hr (curveClass t) := by
  change differentialTrace t hr (timeHodge t hi V hV (qHodge V t (hodgeProjection testClass))) = _
  rw [hodgeProjection_testClass, signed_class t hi V hV, map_neg]

theorem detector_testClass_ne_zero : detector t hi hr V hV testClass ≠ 0 := by
  rw [detector_testClass]
  exact neg_ne_zero.mpr (differentialTrace_curveClass_ne_zero t hr)

/-- The corrected ambient test is nonzero already in the filtered total Cech quotient. -/
theorem testClass_ne_zero : testClass ≠ 0 := by
  intro h
  exact CycleQ2LiteralNonzeroSweptRestriction.ambient_nonzero
    (hodgeProjection_testClass.symm.trans
      ((congrArg hodgeProjection h).trans hodgeProjection.map_zero))

/-- No four vertex two-forms have the actual total test as their coboundary. -/
theorem testCochain_not_boundary :
    ¬ ∃ v : TotalTwo, boundary v =
      CycleQ2LiteralThreefoldDeRhamTestClass.increasingTestCocycle := by
  rintro ⟨v, hv⟩
  apply testClass_ne_zero
  exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨v, hv⟩

section MarkedNonboundary

open Module CycleQ2GeometricExteriorSheaf CycleQ2GeometricAffineOverlap
  CycleQ2ExteriorSectionNaturality CycleQ2LiteralAbelJacobiContraction
open CycleQ2LiteralAbelJacobiEquations (seedF)
open CycleQ2IncidenceEtaleParameter (ParameterAlgebra)
open CycleQ2IncidenceSeedFiber (seedAlgHom)
open CycleQ2LiteralThreefoldChartLift.MarkedSpread
open CycleQ2LiteralThreefoldChartVolume CycleQ2LiteralThreefoldLiftDifference
  CycleQ2LiteralThreefoldLiftTransition CycleQ2LiteralThreefoldResidueChartMaps
  CycleQ2LiteralThreefoldResidueCoordinates CycleQ2LiteralThreefoldDeRhamTestClass
open CycleQ2LiteralThreefoldDeformedCocycle.MarkedEdge
open CycleQ2LiteralAmbientCharts CycleQ2LiteralThreefoldHodgeCech
  CycleQ2LiteralThreefoldTestEdges CycleQ2LiteralThreefoldTestClass
  CycleQ2LiteralThreefoldOrbitCech CycleQ2FiniteCechOneAdditivity CycleQ2FiniteInjectiveCech
open CycleQ2LiteralThreefoldOrbitGauge (vertexSection)

attribute [local instance] CycleQ2LiteralThreefoldHodgeCech.complexOn sourceFixedAlgebra sourceFixedTower

private theorem exterior_specialization_square
    {K A B C E : Type} [CommRing K] [CommRing A] [CommRing B] [CommRing C] [CommRing E]
    [Algebra K A] [Algebra K B] [Algebra ℂ C] [Algebra ℂ E]
    (r : A →+* B) (s : B →+* E) (p : A →+* C) (q : C →+* E)
    (hr : KaehlerDifferential K A →ₛₗ[r] KaehlerDifferential K B)
    (hs : KaehlerDifferential K B →ₛₗ[s] KaehlerDifferential ℂ E)
    (hp : KaehlerDifferential K A →ₛₗ[p] KaehlerDifferential ℂ C)
    (hq : KaehlerDifferential ℂ C →ₛₗ[q] KaehlerDifferential ℂ E)
    (dr : ∀ a, hr (KaehlerDifferential.D K A a) = KaehlerDifferential.D K B (r a))
    (ds : ∀ b, hs (KaehlerDifferential.D K B b) = KaehlerDifferential.D ℂ E (s b))
    (dp : ∀ a, hp (KaehlerDifferential.D K A a) = KaehlerDifferential.D ℂ C (p a))
    (dq : ∀ c, hq (KaehlerDifferential.D ℂ C c) = KaehlerDifferential.D ℂ E (q c))
    (h : ∀ a, s (r a) = q (p a)) (n : ℕ) (w : ⋀[A]^n (KaehlerDifferential K A)) :
    exteriorMap s hs n (exteriorMap r hr n w) = exteriorMap q hq n (exteriorMap p hp n w) := by
  have hd (x : KaehlerDifferential K A) : hs (hr x) = hq (hp x) := by
    have hx : x ∈ Submodule.span A (Set.range (KaehlerDifferential.D K A)) := by
      rw [KaehlerDifferential.span_range_derivation]
      trivial
    induction hx using Submodule.span_induction with
    | mem _ hx => obtain ⟨a,rfl⟩ := hx; rw [dr, ds, dp, dq, h]
    | zero => simp only [map_zero]
    | add x y _ _ hx hy => simp only [map_add, hx, hy]
    | smul a x _ hx => simp only [map_smulₛₗ, h, hx]
  have hw : w ∈ Submodule.span A (Set.range (exteriorPower.ιMulti A n)) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hw using Submodule.span_induction with
  | mem _ hw =>
      obtain ⟨v,rfl⟩ := hw
      simp only [exteriorMap_wedge, hd]
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul a x _ hx => simp only [map_smulₛₗ, h, hx]

private theorem fixedEdge_not_boundary (v : TotalTwo)
    (hv : ∀ (i : Fin 4) (k : Fin 3), i < i.succAbove k → edgeBoundary v i k = nativeEdge i k) :
    False := by
  apply CycleQ2LiteralNonzeroSweptRestriction.ambient_nonzero
  let C := oneCocycles (F := HodgeSheaf) fixedOpen
  have H := class_eq_of_vertex_corrections fixedOpen fixedOpen_cover 0 (hodgeCocycle nativeEdge face).val
    C.zero_mem (fun i j k W hi hj hk => ((hodgeCocycle nativeEdge face).condition i j k W hi hj hk).symm)
    (vertexSection v) (by
      intro i j hij W hi hj
      have he : edge nativeEdge i j hij W (le_inf hi hj) = edge (edgeBoundary v) i j hij W (le_inf hi hj) := by
        unfold edge
        rw [hv i (slot i j hij) (by simpa only [succAbove_slot] using hij)]
      rw [hodgeCocycle_edge_lt nativeEdge face i j hij W hi hj, he, edge_boundary v i j hij W hi hj]
      simp only [edgeValue, Pi.zero_apply, map_zero, zero_add]
      abel)
  exact H.trans ((cechOneClassHom (F := HodgeSheaf) fixedOpen fixedOpen_cover).map_zero)

private theorem vertex_overlap_square (i : Fin 4) (k : Fin 3) (j : Fin 4)
    (r : FamilyChart j →ₐ[ParameterAlgebra] MarkedDifference.Ring i k)
    (q : T j →ₐ[ℂ] FixedOverlap i k)
    (h : ∀ x, MarkedDifference.specialize i k (AlgHom.id ℂ _) (r x) = q (closedSeedMap j x))
    (w : MarkedTotal.Form (FamilyChart j) 2) :
    specializeForms i k (AlgHom.id ℂ _) 2 (MarkedTotal.pull r 2 w) =
      exteriorDifferentialMap q 2 (familyExteriorSpecialization j 2 w) := by
  let dr := Relative.baseChangeWithD (AlgHom.id ℂ ParameterAlgebra) r.toRingHom r.commutes
  let ds := overlapDifferential i k (AlgHom.id ℂ _)
  let dp := Relative.seedOne (familyEquation j) (seedF j) (seedWeights j) seedAlgHom
    (equation_seed j) (seedWeights_identity j)
  exact exterior_specialization_square r.toRingHom _ (closedSeedMap j) q.toRingHom
    dr.val ds.val dp (differentialSemilinearMap q) dr.property ds.property
    (Relative.seedOne_D _ _ _ _ _ _) (differentialMap_D q) h 2 w

private theorem source_square (i : Fin 4) (k : Fin 3) (x : FamilyChart i) :
    MarkedDifference.specialize i k (AlgHom.id ℂ _) (MarkedDifference.sourceRestrictionAlg i k x) =
      sourceMap i k (closedSeedMap i x) := by
  calc
    _ = MarkedOverlap.specialize i k (AlgHom.id ℂ _)
        (algebraMap (FamilyChart i) (MarkedDifference.localizedSource i k) x) :=
      IsLocalization.Away.lift_eq _ _ _
    _ = _ := IsLocalization.Away.lift_eq _ _ _

/-- Multiplication of a relative two-form by a scalar from the base. -/
def coefficientMultiple {K : Type} [CommRing K] (A : Type) [CommRing A] [Algebra K A]
    (s : K) (w : ⋀[A]^2 (KaehlerDifferential K A)) : ⋀[A]^2 (KaehlerDifferential K A) :=
  algebraMap K A s • w

private theorem coefficientMultiple_map {K L A B : Type} [CommRing K] [CommRing L]
    [CommRing A] [CommRing B] [Algebra K A] [Algebra L B] (σ : K →+* L) (φ : A →+* B)
    (f : (⋀[A]^2 (KaehlerDifferential K A)) →ₛₗ[φ] (⋀[B]^2 (KaehlerDifferential L B)))
    (h : ∀ c, φ (algebraMap K A c) = algebraMap L B (σ c))
    (s : K) (w : ⋀[A]^2 (KaehlerDifferential K A)) :
    f (coefficientMultiple A s w) = coefficientMultiple B (σ s) (f w) :=
  (f.map_smulₛₗ (algebraMap K A s) w).trans (congrArg (· • f w) (h s))

private theorem coefficientMultiple_sub {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
    (s : K) (v w : ⋀[A]^2 (KaehlerDifferential K A)) :
    coefficientMultiple A s (v-w) = coefficientMultiple A s v - coefficientMultiple A s w :=
  smul_sub _ _ _

private theorem coefficientMultiple_one {K : Type} [CommRing K] (A : Type) [CommRing A] [Algebra K A]
    (w : ⋀[A]^2 (KaehlerDifferential K A)) : coefficientMultiple A (1 : K) w = w := by
  simp only [coefficientMultiple, map_one, one_smul]

private theorem coefficientMultiple_cancel (A : Type) [CommRing A] [Algebra ℂ A] (c : ℂ) (hc : c ≠ 0)
    (w : ⋀[A]^2 (KaehlerDifferential ℂ A)) :
    coefficientMultiple A c⁻¹ (coefficientMultiple A c w) = w := by
  rw [coefficientMultiple, coefficientMultiple, smul_smul, ← map_mul, inv_mul_cancel₀ hc, map_one, one_smul]

private theorem edgeBoundary_scalar (c : ℂ) (v : TotalTwo) (i : Fin 4) (k : Fin 3) :
    edgeBoundary (fun j => coefficientMultiple (T j) c (v j)) i k =
      coefficientMultiple (FixedOverlap i k) c (edgeBoundary v i k) := by
  have hmap (j : Fin 4) (g : T j →ₐ[ℂ] FixedOverlap i k) :=
    coefficientMultiple_map (RingHom.id ℂ) g.toRingHom (exteriorDifferentialMap g 2) g.commutes c (v j)
  exact (congrArg₂ (· - ·) (hmap _ (fixedTargetMap i k)) (hmap i (sourceMap i k))).trans
    (coefficientMultiple_sub c _ _).symm

/-- Clearing a common coefficient denominator that survives the marked specialization
cannot turn the six increasing relative test edges into a Čech boundary. -/
theorem markedEdge_scalar_not_boundary (s : ParameterAlgebra) (hs : seedAlgHom s ≠ 0) :
    ¬ ∃ v : (i : Fin 4) → MarkedTotal.Form (FamilyChart i) 2,
      ∀ (i : Fin 4) (k : Fin 3), i < i.succAbove k →
        MarkedTotal.pull (MarkedDifference.targetRestrictionAlg i k) 2 (v (i.succAbove k)) -
        MarkedTotal.pull (MarkedDifference.sourceRestrictionAlg i k) 2 (v i) =
          coefficientMultiple (MarkedDifference.Ring i k) s (familyEdge i k) := by
  rintro ⟨v, hv⟩
  let w : TotalTwo := fun i => familyExteriorSpecialization i 2 (v i)
  apply fixedEdge_not_boundary (fun j => coefficientMultiple (T j) (seedAlgHom s)⁻¹ (w j))
  intro i k h
  have e := congrArg (specializeForms i k (AlgHom.id ℂ _) 2) (hv i k h)
  have he := coefficientMultiple_map seedAlgHom.toRingHom (MarkedDifference.specialize i k (AlgHom.id ℂ _))
    (specializeForms i k (AlgHom.id ℂ _) 2) (MarkedDifference.specialize_coefficientScalar i k (AlgHom.id ℂ _))
    s (familyEdge i k)
  have mapped := ((specializeForms i k (AlgHom.id ℂ _) 2).map_sub _ _).symm.trans
    (e.trans (he.trans (congrArg (coefficientMultiple (FixedOverlap i k) (seedAlgHom s))
      (familyEdge_seed i k (AlgHom.id ℂ _)))))
  have hw : edgeBoundary w i k = coefficientMultiple (FixedOverlap i k) (seedAlgHom s) (nativeEdge i k) :=
    (congrArg₂ (· - ·)
      (vertex_overlap_square i k (i.succAbove k) (MarkedDifference.targetRestrictionAlg i k)
        (fixedTargetMap i k) (MarkedDifference.specialize_targetRestriction i k (AlgHom.id ℂ _)) _).symm
      (vertex_overlap_square i k i (MarkedDifference.sourceRestrictionAlg i k) (sourceMap i k)
        (source_square i k) _).symm).trans mapped
  exact (edgeBoundary_scalar (seedAlgHom s)⁻¹ w i k).trans
    ((congrArg (coefficientMultiple (FixedOverlap i k) (seedAlgHom s)⁻¹) hw).trans
      (coefficientMultiple_cancel _ _ hs _))

/-- Four relative chart two-forms cannot have the marked test edge as their Čech
boundary on the six increasing pairs. -/
theorem markedEdge_not_boundary :
    ¬ ∃ v : (i : Fin 4) → MarkedTotal.Form (FamilyChart i) 2,
      ∀ (i : Fin 4) (k : Fin 3), i < i.succAbove k →
        MarkedTotal.pull (MarkedDifference.targetRestrictionAlg i k) 2 (v (i.succAbove k)) -
        MarkedTotal.pull (MarkedDifference.sourceRestrictionAlg i k) 2 (v i) =
          familyEdge i k := by
  rintro ⟨v, hv⟩
  apply markedEdge_scalar_not_boundary 1 (by simp)
  exact ⟨v, fun i k h => (hv i k h).trans (coefficientMultiple_one _ _).symm⟩


end MarkedNonboundary

end CycleQ2LiteralThreefoldFilteredNonzero
end

#print axioms CycleQ2LiteralThreefoldFilteredNonzero.detector_testClass
#print axioms CycleQ2LiteralThreefoldFilteredNonzero.testClass_ne_zero
#print axioms CycleQ2LiteralThreefoldFilteredNonzero.testCochain_not_boundary

#print axioms CycleQ2LiteralThreefoldFilteredNonzero.markedEdge_scalar_not_boundary
#print axioms CycleQ2LiteralThreefoldFilteredNonzero.markedEdge_not_boundary

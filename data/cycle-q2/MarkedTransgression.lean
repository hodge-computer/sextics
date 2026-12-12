import HodgeComputer.Constructions.CechDeRham.TraceSection
import HodgeComputer.Constructions.CechDeRham.RegularImmersionClass
import Proposal.GeometricFilteredCup
import Proposal.MarkedCoefficient
import Proposal.GeometricHodgeThreefoldLiteralGradient
import Proposal.SharedNativeTraceLinear

/-!
# The cubic connecting class on the shared top row of the marked threefold

The four-face cubic lift takes values in the degree-zero twist. The shared
Čech–de Rham trace reads a three-form in the oriented hypersurface volume.
On the ordered intersection 0123, the chart-zero frame identifies these
coefficients. We use the actual Mayer–Vietoris connecting map to retain
the sign of the cubic lift.

Prepared for fqlx with OpenAI Codex assistance.
-/

set_option autoImplicit false

noncomputable section
namespace CycleQ2MarkedTransgression

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite HodgeComputer.CechDeRham
open CycleQ2GeometricHodgeThreefold (threefold vertexCoefficient toBase coordinateOpen)
open CycleQ2GeometricHodgeThreefoldIncidence
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2IncidenceSeedFiberCover (seedBasePoint)
open CycleQ2SeedSectionAffineInjective (ChartRegular)
open CycleQ2LiteralCubicCanonicalRestriction (surfaceGysin)
open CycleQ2MarkedCoefficient (markedBoundary markedCoefficient markedCoefficient_ne_zero)
open CycleQ2HodgeNormalFirstChart (polynomial monicUnit)
open CycleQ2HodgeEulerContractionCharts (gradientEntry)
open CycleQ2HodgeTwistTopDerived
open CycleQ2HodgeTwistTorusChart (nativeLaurentSections twistTopSectionTrace_frame)
open CycleQ2HodgeThreefoldTwist (twist chartFrame)
open CycleQ2HodgeTwistAnchor (torus_le)
open CycleQ2SharedNativeTraceLinear
open CycleQ2HodgeCubicIntrinsicForms (face_affine)
open CycleQ2MarkedTopClass (top_le_ordered)

open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricModuleLocalIso (addSheaf)
open CycleQ2GeometricHodgeThreefold (coordinateOpens_cover)
open CycleQ2HodgeTwistTopCohomology (twist_face_acyclic)

local instance (X : TopCat.{0}) : HasExt.{1} (CycleQ2InjectiveCech.AbSheaf X) := HasExt.standard _

attribute [local instance] CycleQ2SharedNativeTraceLinear.separated

section Coefficients
variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)
  (hg : ∀ i : Fin 4, Ideal.span (Set.range (gradientEntry (polynomial φ i))) = ⊤)
  (hm : φ vertexCoefficient = 1)
  [SmoothOfRelativeDimension 3 (toBase φ)]

local notation "π" => toBase φ
local notation "W" => Torus φ
local notation "U" => V φ hm
local notation "α" => I φ hm
local notation "F" => addSheaf (twist φ 0)
local notation "hφ" => monicUnit φ hm

/-- Express a shared torus three-form in the degree-zero twist of the cubic sequence. -/
def twistCoefficient :
    deRhamSec π W 3 →+ Γ(twist φ 0, W) :=
  (chartFrame φ 0 0 W (torus_le φ 0)).symm.toAddEquiv.toAddMonoidHom.comp
    (affineCoefficient φ hg 0 W (torus_le φ 0)
      (face_affine φ 0 Finset.univ (Finset.mem_univ 0))).toAddMonoidHom

/-- Three Mayer–Vietoris boundaries on the four weight-one charts. -/
def connectingClass : deRhamSec π W 3 →+ (F).H' 3 ⊤ :=
  (nativeTopConnecting (F) (coordinateOpen φ) (coordinateOpens_cover φ (hφ))).comp
    (twistCoefficient φ hg)

/-- The native Laurent trace on the twist appearing in the cubic sequence. -/
def connectingTrace : (F).H' 3 ⊤ ≃+ K :=
  derivedTopTraceEquiv (F) (coordinateOpen φ) (nativeLaurentSections φ (hφ) 0)
    (coordinateOpens_cover φ (hφ)) (twist_face_acyclic φ 0)

theorem trace_connectingClass (ω : deRhamSec π W 3) :
    connectingTrace φ hm (connectingClass φ hg hm ω) = torusTrace φ hg hm ω := by
  refine (derivedTopTrace_connecting (F) (coordinateOpen φ) (nativeLaurentSections φ (hφ) 0)
    (coordinateOpens_cover φ (hφ)) (twist_face_acyclic φ 0) (twistCoefficient φ hg ω)).trans ?_
  refine (twistTopSectionTrace_frame φ (hφ) (twistCoefficient φ hg ω)).trans ?_
  exact congrArg (CycleQ2HodgeTwistTorusChart.structureTopSectionTrace φ (hφ))
    ((chartFrame φ 0 0 W (torus_le φ 0)).apply_symm_apply
      (affineCoefficient φ hg 0 W (torus_le φ 0)
        (face_affine φ 0 Finset.univ (Finset.mem_univ 0)) ω))

/-- Top component of a total representative, read on the ordered quadruple. -/
def torusComponent (z : (C φ hm).obj 6) : deRhamSec π W 3 :=
  deRhamSecRes π (top_le_ordered (U).open_ (α)) 3 (z 3 3 ⟨rfl⟩ (α))

theorem trace_representative (cov : Nonempty (FinAffineCover (threefold φ)))
    (z : (C φ hm).obj 6) (hz : (C φ hm).d 6 z = 0) :
    deRhamTrace φ hg hm cov
      (H_dR_equiv π cov (U) 6 ((C φ hm).mkH 6 z hz)) =
    connectingTrace φ hm (connectingClass φ hg hm (torusComponent φ hm z)) := by
  rw [trace_connectingClass, deRhamTrace_represented]
  exact (orderedSectionTrace_native φ hg hm _).symm

theorem connectingClass_surjective : Function.Surjective (connectingClass φ hg hm) := by
  apply Function.Surjective.comp (nativeTopConnecting_surjective (F) (coordinateOpen φ)
    (coordinateOpens_cover φ (hφ)) (twist_face_acyclic φ 0))
  exact (chartFrame φ 0 0 W (torus_le φ 0)).symm.surjective.comp
    ((CycleQ2HodgeCanonicalChartVolumes.affineFrame φ hg 0 W (torus_le φ 0)
      (face_affine φ 0 Finset.univ (Finset.mem_univ 0))).symm.surjective.comp
        (CycleQ2NativeCarrierTransport.sectionMap_bijective π 3 3
          (face_affine φ 0 Finset.univ (Finset.mem_univ 0))).surjective)

theorem exists_representative (x : (F).H' 3 ⊤) :
    ∃ z : ClosedCech π (U) 3 3,
      connectingClass φ hg hm (torusComponent φ hm z.toTotal) = x := by
  obtain ⟨ω, rfl⟩ := connectingClass_surjective φ hg hm x
  have h : (U).inter (α) ≤ W := Finset.le_inf fun i _ => opensInter_le (U).open_ (α) i
  obtain ⟨w, hc, hw⟩ := exists_last_cocycle (U) (q := 3) (α) Function.bijective_id
    (deRhamSecRes π h 3 ω)
  have hd : cechDeRhamDH π (U) 3 3 w = 0 :=
    (CycleQ2FilteredCup.cech_forms_vanish π (U) (n := 3) (p := 4) (by decide) 3).elim _ _
  refine ⟨⟨w, hc, hd⟩, congrArg (connectingClass φ hg hm) ?_⟩
  change deRhamSecRes π (top_le_ordered (U).open_ (α)) 3 (w (α)) = ω
  rw [hw, deRhamSecRes_comp_apply]
  change deRhamSecRes π (show W ≤ W from le_rfl) 3 ω = ω
  rw [deRhamSecRes_id, LinearMap.id_apply]

/-- A top cocycle realizes the prescribed cubic boundary and its trace on every cover. -/
def HasRepresentative (x : (F).H' 3 ⊤) (a : K) : Prop :=
  ∃ z : ClosedCech π (U) 3 3,
    connectingClass φ hg hm (torusComponent φ hm z.toTotal) = x ∧
    ∀ cov : Nonempty (FinAffineCover (threefold φ)),
      let b := deRhamTrace φ hg hm cov (H_dR_equiv π cov (U) 6 z.toTotalClass)
      b = a ∧ b ≠ 0

theorem hasRepresentative_of_trace (x : (F).H' 3 ⊤) (h : connectingTrace φ hm x ≠ 0) :
    HasRepresentative φ hg hm x (connectingTrace φ hm x) := by
  obtain ⟨z,hz⟩ := exists_representative φ hg hm x
  refine ⟨z, hz, fun cov => ?_⟩
  have he := (trace_representative φ hg hm cov z.toTotal z.toTotal_closed).trans
    (congrArg (connectingTrace φ hm) hz)
  exact ⟨he, fun hb => h (he.symm.trans hb)⟩

end Coefficients

theorem monic : literalEval vertexCoefficient = 1 := by
  change MvPolynomial.aeval (CycleQ2IncidenceGenericPointSemantics.pointSextic
    CycleQ2LiteralAmbientCylinder.point)
      (MvPolynomial.X CycleQ2IncidenceNormalForm.fullSexticLeadingIndex) = 1
  rw [MvPolynomial.aeval_X]
  change CycleQ2IncidenceEquations.seedSexticCoefficients (57 : ℂ) Complex.I
    CycleQ2IncidenceNormalForm.fullSexticLeadingIndex = 1
  rw [CycleQ2IncidenceEquations.seedSexticCoefficients,
    CycleQ2IncidenceNormalForm.fullSexticLeadingIndex_exponent,
    CycleQ2IncidenceEquations.smoothF_leading_coefficient]

theorem gradient (i : Fin 4) :
    Ideal.span (Set.range (gradientEntry (polynomial literalEval i))) = ⊤ :=
  CycleQ2HodgeNormalFirstChart.gradient_span literalEval i (literal_chartGradient_span i)

local instance : SmoothOfRelativeDimension 3 (toBase literalEval) := literal_smoothDimension

/-- The signed graph residue on the marked surface has a closed representative
on the actual projective threefold. Its trace on every shared cover is the
marked Laurent coefficient, and is nonzero. -/
theorem exists_marked_representative (t : Fin 3 → ℂ) (ht : AlgebraicIndependent ℚ t)
    (B : parameterScheme.Opens) (hB : seedBasePoint ∈ B) (reg : ∀ i, ChartRegular t i) :
    HasRepresentative literalEval gradient monic (surfaceGysin (markedBoundary t ht B hB reg))
      (markedCoefficient t ht B hB reg) :=
  hasRepresentative_of_trace literalEval gradient monic (surfaceGysin (markedBoundary t ht B hB reg))
    (markedCoefficient_ne_zero t ht B hB reg)

end CycleQ2MarkedTransgression

#print axioms CycleQ2MarkedTransgression.exists_marked_representative

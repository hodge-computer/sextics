import HodgeComputer.Constructions.CechDeRham.TraceSection
import Proposal.IncidenceTraceRow
import Proposal.FilteredCupTrace

/-!
# A normalized top row on the complete product

The canonical torus generator lifts to ordinary forms and then to a spatial
cocycle. Its external product with a regular time form has exactly the given
time form as trace on every chart.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2MonicTraceSection

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase coordinateOpen vertexCoefficient)
open CycleQ2HodgeNormalFirstChart (polynomial)
open CycleQ2HodgeEulerContractionCharts (gradientEntry)
open CycleQ2HodgeCubicIntrinsicForms (face_affine)
open CycleQ2NativeCarrierTransport (sectionMap_bijective)
open CycleQ2SharedNativeTraceLinear (V I orderedSectionTrace torusTrace torusTrace_native)
open CycleQ2HodgeMonicFaceTrace (normalizedSection sectionTrace_normalizedSection)
open CycleQ2MonicGenericAmbientChart (K genericCoeff_vertex)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2GenericHodgeCanonicalTrace (normalGradient_span)
open CycleQ2IncidenceTraceRow (coordinates coefficientTrace)

attribute [local instance] CycleQ2SharedNativeTraceLinear.separated

section Spatial

variable {k : Type} [Field k] [CharZero k] (φ : CoeffRing →+* k)
  (hm : φ vertexCoefficient = 1)
  (hg : ∀ i : Fin 4, Ideal.span (Set.range (gradientEntry (polynomial φ i))) = ⊤)
  [SmoothOfRelativeDimension 3 (toBase φ)]

theorem exists_ordered_section :
    ∃ ν : deRhamSec (toBase φ) ((V φ hm).inter (I φ hm)) 3,
      orderedSectionTrace φ hg hm ν = 1 := by
  obtain ⟨u, hu⟩ := (sectionMap_bijective (toBase φ) 3 3
    (face_affine φ 0 Finset.univ (Finset.mem_univ 0))).surjective (normalizedSection φ hm (hg 0) 1)
  have h : (V φ hm).inter (I φ hm) ≤ Finset.univ.inf (coordinateOpen φ) :=
    Finset.le_inf fun j _ => opensInter_le (V φ hm).open_ (I φ hm) j
  refine ⟨deRhamSecRes (toBase φ) h 3 u, ?_⟩
  have h' : Finset.univ.inf (coordinateOpen φ) ≤ (V φ hm).inter (I φ hm) :=
    CycleQ2MarkedTopClass.top_le_ordered (V φ hm).open_ (I φ hm)
  change torusTrace φ hg hm (deRhamSecRes (toBase φ) h' 3 (deRhamSecRes (toBase φ) h 3 u)) = 1
  rw [deRhamSecRes_comp_apply, deRhamSecRes_id]
  change torusTrace φ hg hm u = 1
  rw [torusTrace_native, hu, CycleQ2HodgeMonicCanonicalTrace.sectionTrace_eq]
  exact sectionTrace_normalizedSection φ hm (hg 0) 1

theorem exists_spatial_cocycle :
    ∃ t : cechObj (toBase φ) (V φ hm).open_ 3 3,
      cechDiff (toBase φ) (V φ hm).open_ 3 3 t = 0 ∧
      orderedSectionTrace φ hg hm (t (I φ hm)) = 1 := by
  obtain ⟨ν, hν⟩ := exists_ordered_section φ hm hg
  obtain ⟨t, ht, he⟩ := exists_last_cocycle (V φ hm) (I φ hm) Function.bijective_id ν
  exact ⟨t, ht, he.symm ▸ hν⟩

end Spatial

local instance : SmoothOfRelativeDimension 3 (toBase coeff) :=
  CycleQ2MonicGenericSmooth.explicit_projective_smooth

/-- A spatial cocycle normalized for the specified corner functional. -/
def HasGenerator {k : Type} [Field k] {Y : Scheme.{0}}
    {sY : Y ⟶ Spec (CommRingCat.of k)} {W : FinAffineCover Y}
    (τ : CornerFunctional sY W 2 2 k) : Prop :=
  ∃ t : cechObj sY W.open_ 3 3,
    cechDiff sY W.open_ 3 3 t = 0 ∧ τ.toLinearMap (t τ.index) = 1

theorem exists_generator : HasGenerator coefficientTrace :=
  exists_spatial_cocycle coeff genericCoeff_vertex normalGradient_span

end CycleQ2MonicTraceSection

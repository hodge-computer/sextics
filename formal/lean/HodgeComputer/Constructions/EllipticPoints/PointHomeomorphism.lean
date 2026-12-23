import HodgeComputer.Constructions.EllipticPoints.PointCenter

/-!
# The complex points of Proj with their classical topology

The functor-of-points realization is homeomorphic to the closed
subset of ordinary complex projective five-space. The homeomorphism
identifies the points of any open immersion with the corresponding
subset, including the complement of a Cartier divisor.
-/

noncomputable section
namespace EllipticPoints.Projective
open AlgebraicGeometry CategoryTheory Topology Analytic

theorem exists_realization (z : Points) : ∃ x : Pt base, x.center = pointOf z := by
  obtain ⟨i,hi⟩ := exists_coordinate (pointOf z)
  let y : ComplexPatch i := ⟨z,hi⟩
  exact ⟨affineChart i (evalChart i y), (line_center _ _).symm.trans
    (congrArg pointOf (lineChart_evalChart i y))⟩

def realize (z : Points) : Pt base := (exists_realization z).choose

theorem realize_center (z : Points) : (realize z).center = pointOf z :=
  (exists_realization z).choose_spec

theorem realize_line (i : Index) (a : PatchPt i) :
    realize (lineChart i a) = affineChart i a :=
  center_injective ((realize_center _).trans (line_center i a))

theorem realize_eval (i : Index) (z : ComplexPatch i) :
    realize z.val = affineChart i (evalChart i z) :=
  (congrArg realize (lineChart_evalChart i z).symm).trans (realize_line i _)

theorem realize_bijective : Function.Bijective realize := by
  constructor
  · intro z w h
    exact pointOf_injective ((realize_center _).symm.trans
      ((congrArg Pt.center h).trans (realize_center _)))
  · intro x
    obtain ⟨i,hi⟩ := exists_coordinate x.center
    obtain ⟨a,rfl⟩ := (affineChart_range i x).mpr hi
    exact ⟨_,realize_line i a⟩

theorem realize_restricted (i : Index) :
    Continuous (realize ∘ (Subtype.val : ComplexPatch i → Points)) := by
  rw [show realize ∘ (Subtype.val : ComplexPatch i → Points) =
    affineChart i ∘ evalChart i from funext (realize_eval i)]
  exact (affineChart_open i).continuous.comp (continuous_evalChart i)

theorem continuous_local {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    (f : S → T) (U : Set S) (hU : IsOpen U) (x : S) (hx : x ∈ U)
    (h : Continuous (f ∘ (Subtype.val : U → S))) : ContinuousAt f x :=
  hU.isOpenEmbedding_subtypeVal.continuousAt_iff.mp (h.continuousAt (x := ⟨x,hx⟩))

theorem realize_continuous : Continuous realize := by
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨i,hi⟩ := exists_coordinate (pointOf z)
  exact continuous_local realize (ComplexPatch i) (complexOpen_isOpen _) z hi
    (realize_restricted i)

theorem realize_open : IsOpenMap realize := by
  intro S hS
  apply isOpen_iff_forall_mem_open.mpr
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨i,hi⟩ := exists_coordinate (pointOf z)
  let y : ComplexPatch i := ⟨z,hi⟩
  refine ⟨affineChart i '' (lineChart i ⁻¹' S),?_,
    (affineChart_open i).isOpenMap _ (hS.preimage (continuous_lineChart i)),?_⟩
  · rintro _ ⟨a,ha,rfl⟩
    exact ⟨_,ha,realize_line i a⟩
  · refine ⟨evalChart i y,?_,(realize_eval i y).symm⟩
    change lineChart i (evalChart i y) ∈ S
    rw [lineChart_evalChart]
    exact hz

def pointsHomeo : Points ≃ₜ Pt base :=
  (Equiv.ofBijective _ realize_bijective).toHomeomorphOfContinuousOpen
    realize_continuous realize_open

def realization : C(Points,Pt base) := ⟨realize,realize_continuous⟩
def lines : C(Pt base,Points) := ⟨pointsHomeo.symm,pointsHomeo.symm.continuous⟩

variable {Y : Scheme} {t : Y ⟶ Scalar} {i : Y ⟶ X} [IsOpenImmersion i]
    (hi : i ≫ base = t)

def openPoints : C(Pt t,Points) := lines.comp (Analytic.map hi)

theorem openPoints_embedding : IsOpenEmbedding (openPoints hi) :=
  pointsHomeo.symm.isOpenEmbedding.comp (Analytic.openEmbedding hi)

theorem openPoints_range : Set.range (openPoints hi) = complexOpen i.opensRange := by
  ext z
  change (∃ y, pointsHomeo.symm (Pt.push hi y) = z) ↔ pointOf z ∈ i.opensRange
  rw [← realize_center, ← Pt.mem_range hi]
  exact exists_congr fun y => pointsHomeo.symm_apply_eq

end EllipticPoints.Projective

import Proposal.GeometricRelativeCurveSeedFiberCover
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Proposal.GeometricFirstOrderCurve

/-!
# The seed curve as the closed fiber of the first-order family

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## The existing specialized curve is the actual global seed fiber

The canonical global graded specialization was already defined over the
original seed parameter map. On each of the four actual target fiber
opens, its restriction is now proved equal to the composite of the
existing specialized-curve chart equivalence, the explicit chart fiber
equivalence, and the actual target-open pullback equivalence. These
opens cover the whole actual fiber. Target-locality of isomorphisms
therefore proves that this one canonical global morphism is an
isomorphism. The resulting isomorphism retains both original pullback
projections.

No assumption about regularity, flatness, or nonemptiness is needed for
this fiber identification. Those are separate geometric obligations.
-/

noncomputable section

namespace CycleQ2RelativeCurveSeedFiberIso

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CycleQ2IncidenceNormalForm CycleQ2IncidenceImageLine CycleQ2IncidenceEtaleParameter
  CycleQ2IncidencePolynomialJacobianBinding CycleQ2GeometricIncidenceProj
  CycleQ2IncidenceChartFiberScheme CycleQ2RelativeConstantCurve
  CycleQ2RelativeCurveChart CycleQ2RelativeCurveChartScheme
  CycleQ2RelativeCurveChartFiberScheme CycleQ2RelativeCurveSeedProj
  CycleQ2SpecializedProjectiveCurve CycleQ2SpecializedCurveCoordinateChart
  CycleQ2RelativeCurveSeedChart CycleQ2RelativeCurveSeedFiberCover

variable (t : Fin 3 → ℂ) (i : Fin 4)

def seedCoordinateFiberIso :
    (specializedCoordinatePatch (seedPoint (57 : ℂ) Complex.I) t i).toScheme ≅
      (fiberCoordinatePatch t i).toScheme :=
  specializedCoordinateAffineChart (seedPoint (57 : ℂ) Complex.I) t i ≪≫
    (projectiveCurveChartSeedFiberIso t i).symm ≪≫ (fiberCoordinatePatchIso t i).symm

/-- Compatibility with the same canonical global map is proved by
both projections of the actual scheme-theoretic fiber. -/
@[reassoc] theorem seedCoordinateFiberIso_hom_ι :
    (seedCoordinateFiberIso t i).hom ≫ (fiberCoordinatePatch t i).ι =
      (specializedCoordinatePatch (seedPoint (57 : ℂ) Complex.I) t i).ι ≫
        seedCurveToFiber t := by
  apply pullback.hom_ext
  · simp only [seedCoordinateFiberIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      fiberCoordinatePatchIso_inv_fst, projectiveCurveChartSeedFiberIso_inv_fst,
      seedCurveToFiber_fst]
    rw [seedAffineCurveChartToComplex,
      ← specializedCoordinateAffineChart_overBase (seedPoint (57 : ℂ) Complex.I) t i]
    simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  · simp only [seedCoordinateFiberIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      fiberCoordinatePatchIso_inv_snd, projectiveCurveChartSeedFiberIso_inv_snd_assoc,
      seedCurveToFiber_snd]
    rw [← seedCurveToRelative_on_coordinateChart t i]
    simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]

def seedCurveFiberRestrictionIso :
    (seedCurveToFiber t ⁻¹ᵁ fiberCoordinatePatch t i).toScheme ≅
      (fiberCoordinatePatch t i).toScheme :=
  (specializedCurve (seedPoint (57 : ℂ) Complex.I) t).isoOfEq
      (seedCurveToFiber_preimage_coordinatePatch t i) ≪≫
    seedCoordinateFiberIso t i

theorem seedCurveToFiber_restrict :
    (seedCurveToFiber t ∣_ fiberCoordinatePatch t i) =
      (seedCurveFiberRestrictionIso t i).hom := by
  apply (cancel_mono (fiberCoordinatePatch t i).ι).mp
  rw [morphismRestrict_ι]
  simp only [seedCurveFiberRestrictionIso, Iso.trans_hom, Category.assoc]
  rw [seedCoordinateFiberIso_hom_ι, Scheme.isoOfEq_hom_ι_assoc]

/-- The actual canonical map is an isomorphism, by its proved
restrictions on a proved covering of its actual target. -/
instance seedCurveToFiber_isIso : IsIso (seedCurveToFiber t) := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top
    (P := MorphismProperty.isomorphisms Scheme) (f := seedCurveToFiber t)
    (fun i : Fin 4 => fiberCoordinatePatch t i) (iSup_fiberCoordinatePatch t) ?_
  intro i
  change IsIso (seedCurveToFiber t ∣_ fiberCoordinatePatch t i)
  rw [seedCurveToFiber_restrict]
  infer_instance

/-- The original existing literal seed curve is the scheme-theoretic
fiber of the original fixed-vector relative curve at the retained seed. -/
def seedCurveFiberIso :
    specializedCurve (seedPoint (57 : ℂ) Complex.I) t ≅ RelativeCurveSchemeSeedFiber t :=
  asIso (seedCurveToFiber t)

@[reassoc, simp] theorem seedCurveFiberIso_hom_fst :
    (seedCurveFiberIso t).hom ≫
        pullback.fst seedParameterMorphism (relativeCurveToBase incidencePoint t) =
      specializedCurveToBase (seedPoint (57 : ℂ) Complex.I) t :=
  seedCurveToFiber_fst t

@[reassoc, simp] theorem seedCurveFiberIso_hom_snd :
    (seedCurveFiberIso t).hom ≫
        pullback.snd seedParameterMorphism (relativeCurveToBase incidencePoint t) =
      seedCurveToRelative t :=
  seedCurveToFiber_snd t

end CycleQ2RelativeCurveSeedFiberIso
end

/-!
## The unchanged seed curve is the closed fiber of the first-order curve

The actual first-order curve is reduced along the original closed point
of the dual-number spectrum. Pasting its genuine pullback square with
the original parameter square identifies this reduction with the seed
fiber of the original relative curve. The existing global seed-fiber
isomorphism then identifies it with the existing specialized projective
curve, retaining the same complex section vector and literal seed.

Both fiber projections are explicit. The map into the first-order curve
is independently constructed from its actual pullback property, with
the original seed-curve map as projection to the original relative curve.
No flatness, regularity, or nonemptiness hypothesis is used.

Prepared for fqlx with OpenAI ChatGPT assistance, following Ben Diamond
and the geometric strategy credited in solution.md.
-/

noncomputable section

namespace CycleQ2FirstOrderCurveSeedFiber

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CycleQ2IncidenceEtaleParameter CycleQ2IncidencePolynomialJacobianBinding
  CycleQ2IncidenceFirstOrder CycleQ2IncidenceChartFiberScheme
  CycleQ2RelativeConstantCurve CycleQ2RelativeCurveSeedProj
  CycleQ2RelativeCurveSeedFiberIso CycleQ2SpecializedProjectiveCurve
  CycleQ2FirstOrderCurve

variable (t : Fin 3 → ℂ)

/-- The actual scheme-theoretic closed fiber, in closed-point-first order. -/
abbrev FirstOrderCurveSeedFiber :=
  pullback firstOrderClosedPoint (firstOrderCurveToBase t)

/-- Pasting the two actual base changes gives the original seed fiber. -/
theorem firstOrderCurveSeedFiber_isPullback :
    IsPullback
      (pullback.fst firstOrderClosedPoint (firstOrderCurveToBase t))
      (pullback.snd firstOrderClosedPoint (firstOrderCurveToBase t) ≫
        firstOrderCurveToOriginalCurve t)
      seedParameterMorphism (relativeCurveToBase incidencePoint t) := by
  have h := (IsPullback.of_hasPullback firstOrderClosedPoint
      (firstOrderCurveToBase t)).paste_vert (firstOrderCurve_isPullback t).flip
  rw [firstOrderParameterPoint_at_seed] at h
  exact h

/-- The existing specialized curve is the reduction of the same first-order curve. -/
def firstOrderCurveSeedFiberIso :
    specializedCurve (seedPoint (57 : ℂ) Complex.I) t ≅ FirstOrderCurveSeedFiber t :=
  seedCurveFiberIso t ≪≫ (firstOrderCurveSeedFiber_isPullback t).isoPullback.symm

@[reassoc, simp] theorem firstOrderCurveSeedFiberIso_hom_fst :
    (firstOrderCurveSeedFiberIso t).hom ≫
        pullback.fst firstOrderClosedPoint (firstOrderCurveToBase t) =
      specializedCurveToBase (seedPoint (57 : ℂ) Complex.I) t := by
  rw [firstOrderCurveSeedFiberIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, IsPullback.isoPullback_inv_fst, seedCurveFiberIso_hom_fst]

@[reassoc, simp] theorem firstOrderCurveSeedFiberIso_hom_original :
    (firstOrderCurveSeedFiberIso t).hom ≫
        (pullback.snd firstOrderClosedPoint (firstOrderCurveToBase t) ≫
          firstOrderCurveToOriginalCurve t) = seedCurveToRelative t := by
  rw [firstOrderCurveSeedFiberIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, IsPullback.isoPullback_inv_snd, seedCurveFiberIso_hom_snd]

/-- The original seed map lifts into the actual first-order curve. -/
def seedCurveToFirstOrderCurve :
    specializedCurve (seedPoint (57 : ℂ) Complex.I) t ⟶ firstOrderCurve t :=
  (firstOrderCurve_isPullback t).lift (seedCurveToRelative t)
    (specializedCurveToBase (seedPoint (57 : ℂ) Complex.I) t ≫ firstOrderClosedPoint) (by
      rw [Category.assoc, firstOrderParameterPoint_at_seed]
      exact seedCurveToRelative_overBase t)

@[reassoc, simp] theorem seedCurveToFirstOrderCurve_original :
    seedCurveToFirstOrderCurve t ≫ firstOrderCurveToOriginalCurve t =
      seedCurveToRelative t := by
  simp only [seedCurveToFirstOrderCurve, IsPullback.lift_fst]

@[reassoc, simp] theorem seedCurveToFirstOrderCurve_overBase :
    seedCurveToFirstOrderCurve t ≫ firstOrderCurveToBase t =
      specializedCurveToBase (seedPoint (57 : ℂ) Complex.I) t ≫ firstOrderClosedPoint := by
  simp only [seedCurveToFirstOrderCurve, IsPullback.lift_snd]

/-- The second fiber projection is the independently constructed original-seed lift. -/
@[reassoc, simp] theorem firstOrderCurveSeedFiberIso_hom_snd :
    (firstOrderCurveSeedFiberIso t).hom ≫
        pullback.snd firstOrderClosedPoint (firstOrderCurveToBase t) =
      seedCurveToFirstOrderCurve t := by
  apply (firstOrderCurve_isPullback t).hom_ext
  · rw [Category.assoc, seedCurveToFirstOrderCurve_original]
    exact firstOrderCurveSeedFiberIso_hom_original t
  · rw [Category.assoc, ← pullback.condition, ← Category.assoc,
      firstOrderCurveSeedFiberIso_hom_fst, seedCurveToFirstOrderCurve_overBase]

@[reassoc] theorem firstOrderCurveSeedFiberIso_inv_fst :
    (firstOrderCurveSeedFiberIso t).inv ≫
        specializedCurveToBase (seedPoint (57 : ℂ) Complex.I) t =
      pullback.fst firstOrderClosedPoint (firstOrderCurveToBase t) := by
  rw [← firstOrderCurveSeedFiberIso_hom_fst, Iso.inv_hom_id_assoc]

@[reassoc] theorem firstOrderCurveSeedFiberIso_inv_snd :
    (firstOrderCurveSeedFiberIso t).inv ≫ seedCurveToFirstOrderCurve t =
      pullback.snd firstOrderClosedPoint (firstOrderCurveToBase t) := by
  rw [← firstOrderCurveSeedFiberIso_hom_snd, Iso.inv_hom_id_assoc]

end CycleQ2FirstOrderCurveSeedFiber
end

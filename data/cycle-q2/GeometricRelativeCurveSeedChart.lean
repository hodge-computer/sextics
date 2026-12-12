import Proposal.GeometricRelativeCurveSeedMap
import Proposal.GeometricIncidenceChartFiberScheme
import Proposal.GeometricRelativeCurveChartFiber
import Proposal.GeometricRelativeCurveChartScheme
import Proposal.GeometricGradedAwaySpecialization
import Proposal.GeometricSpecializedCurveCoordinateChart

/-!
# The seed fiber of the relative curve in projective coordinates

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## The canonical map from the existing seed curve to the actual scheme fiber

The canonical graded coefficient specialization gives a single global
Proj morphism from the existing literal specialized curve to the relative
curve. Its surface square and original coefficient-base square commute.
It therefore factors canonically through the actual scheme pullback at
the retained seed parameter.

This constructs and binds the global morphism. Its being an isomorphism
requires the subsequent comparison on a covering by actual coordinate
opens; it is not inferred from the separate chart isomorphisms here.
-/

noncomputable section

namespace CycleQ2RelativeCurveSeedProj

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousLocalization
open CycleQ2IncidenceNormalForm CycleQ2IncidenceImageLine CycleQ2GeometricIncidenceProj
  CycleQ2IncidenceEtaleParameter CycleQ2IncidencePolynomialJacobianBinding
  CycleQ2IncidenceChartFiberScheme CycleQ2RelativeConstantCurve
  CycleQ2RelativeConstantCurveFiber CycleQ2RelativeCurveSeedMap
  CycleQ2SpecializedProjectiveCurve

local instance incidenceSurfaceCommRing : CommRing (PointSurface incidencePoint) := inferInstance
local instance seedSurfaceCommRing : CommRing (PointSurface (seedPoint (57 : ℂ) Complex.I)) :=
  inferInstance

def seedSurfaceToIncidence :
    surface (seedPoint (57 : ℂ) Complex.I) ⟶ surface incidencePoint :=
  Proj.map seedSurfaceGradedMap irrelevant_le_map_seedSurfaceGradedMap

private theorem seedSurfaceAway_coefficient (s : PointSurface incidencePoint)
    (a : ParameterAlgebra) :
    Away.map seedSurfaceGradedMap s
        (fromZeroRingHom (surfaceGrade incidencePoint) (Submonoid.powers s)
          (surfaceCoefficient incidencePoint a)) =
      fromZeroRingHom (surfaceGrade (seedPoint (57 : ℂ) Complex.I))
        (Submonoid.powers (seedSurfaceGradedMap s))
        (surfaceCoefficient (seedPoint (57 : ℂ) Complex.I) (seedMap a)) := by
  apply HomogeneousLocalization.val_injective
  change (HomogeneousLocalization.map seedSurfaceGradedMap _
    (HomogeneousLocalization.mk ⟨0, surfaceCoefficient incidencePoint a, 1, one_mem _⟩)).val =
      (HomogeneousLocalization.mk ⟨0,
        surfaceCoefficient (seedPoint (57 : ℂ) Complex.I) (seedMap a), 1, one_mem _⟩).val
  rw [HomogeneousLocalization.map_mk]
  have hcoeff : seedSurfaceGradedMap
      (algebraMap ParameterAlgebra (PointSurface incidencePoint) a) =
        algebraMap ℂ (PointSurface (seedPoint (57 : ℂ) Complex.I)) (seedMap a) :=
    seedSurfaceSpecialization_coefficient a
  have hone : seedSurfaceGradedMap
      ((1 : surfaceGrade incidencePoint 0) : PointSurface incidencePoint) =
        ((1 : surfaceGrade (seedPoint (57 : ℂ) Complex.I) 0) :
          PointSurface (seedPoint (57 : ℂ) Complex.I)) := by
    change seedSurfaceGradedMap (1 : PointSurface incidencePoint) = 1
    exact map_one seedSurfaceGradedMap
  simp only [HomogeneousLocalization.val_mk, surfaceCoefficient_val,
    hcoeff, hone]

/-- The Proj specialization is over the original retained seed map. -/
theorem seedSurfaceToIncidence_overBase :
    seedSurfaceToIncidence ≫ surfaceToBase incidencePoint =
      surfaceToBase (seedPoint (57 : ℂ) Complex.I) ≫ seedParameterMorphism := by
  refine (Proj.mapAffineOpenCover seedSurfaceGradedMap
    irrelevant_le_map_seedSurfaceGradedMap).openCover.hom_ext _ _ fun s => ?_
  simp only [Scheme.AffineOpenCover.openCover_f, Proj.mapAffineOpenCover_f,
    seedSurfaceToIncidence, surfaceToBase, Category.assoc, seedParameterMorphism]
  erw [Proj.awayι_comp_map_assoc seedSurfaceGradedMap
    irrelevant_le_map_seedSurfaceGradedMap s.1.2
      (s.2 : PointSurface incidencePoint) s.2.2]
  simp only [Category.assoc, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact seedSurfaceAway_coefficient (s.2 : PointSurface incidencePoint) a

def seedCurveToRelative (t : Fin 3 → ℂ) :
    specializedCurve (seedPoint (57 : ℂ) Complex.I) t ⟶ relativeCurve incidencePoint t :=
  Proj.map (seedCurveGradedMap t) (irrelevant_le_map_seedCurveGradedMap t)

theorem seedCurveToRelative_surface_square (t : Fin 3 → ℂ) :
    seedCurveToRelative t ≫ relativeCurveToSurface incidencePoint t =
      specializedCurveToSurface (seedPoint (57 : ℂ) Complex.I) t ≫ seedSurfaceToIncidence := by
  rw [seedCurveToRelative, relativeCurveToSurface, specializedCurveToSurface,
    seedSurfaceToIncidence, ← Proj.map_comp, ← Proj.map_comp]
  simp only [seedCurveGradedMap_surface_square]

theorem seedCurveToRelative_overBase (t : Fin 3 → ℂ) :
    seedCurveToRelative t ≫ relativeCurveToBase incidencePoint t =
      specializedCurveToBase (seedPoint (57 : ℂ) Complex.I) t ≫ seedParameterMorphism := by
  rw [relativeCurveToBase, ← Category.assoc, seedCurveToRelative_surface_square,
    Category.assoc, seedSurfaceToIncidence_overBase]
  simp only [specializedCurveToBase, Category.assoc]

abbrev RelativeCurveSchemeSeedFiber (t : Fin 3 → ℂ) :=
  pullback seedParameterMorphism (relativeCurveToBase incidencePoint t)

/-- One canonical morphism from the existing specialized seed curve to
the actual scheme-theoretic fiber of the original relative curve. -/
def seedCurveToFiber (t : Fin 3 → ℂ) :
    specializedCurve (seedPoint (57 : ℂ) Complex.I) t ⟶ RelativeCurveSchemeSeedFiber t :=
  pullback.lift (specializedCurveToBase (seedPoint (57 : ℂ) Complex.I) t)
    (seedCurveToRelative t) (seedCurveToRelative_overBase t).symm

@[reassoc, simp] theorem seedCurveToFiber_fst (t : Fin 3 → ℂ) :
    seedCurveToFiber t ≫ pullback.fst seedParameterMorphism (relativeCurveToBase incidencePoint t) =
      specializedCurveToBase (seedPoint (57 : ℂ) Complex.I) t := by
  simp [seedCurveToFiber]

@[reassoc, simp] theorem seedCurveToFiber_snd (t : Fin 3 → ℂ) :
    seedCurveToFiber t ≫ pullback.snd seedParameterMorphism (relativeCurveToBase incidencePoint t) =
      seedCurveToRelative t := by
  simp [seedCurveToFiber]

end CycleQ2RelativeCurveSeedProj
end

/-!
## Scheme-theoretic seed fibers of the actual projective curve charts

The canonical tensor chart fiber is the scheme pullback along the
original seedMap. The already constructed affine chart isomorphism over
the original incidence base transports that pullback to the actual
coordinate open of the relative projective curve. Both projections are
computed, retaining the exact fixed vector and the original coefficient
specialization.

This is a local scheme fiber comparison on actual projective opens.
Global gluing, flatness of the curve family, and nonemptiness are not
asserted here.
-/

noncomputable section

namespace CycleQ2RelativeCurveChartFiberScheme

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CycleQ2IncidencePolynomialJacobianBinding CycleQ2IncidenceEtaleParameter
  CycleQ2IncidenceChartFiberScheme CycleQ2RelativeConstantCurve
  CycleQ2RelativeCurveChart CycleQ2RelativeCurveChartFiber CycleQ2RelativeCurveChartScheme

attribute [local instance] CycleQ2IncidenceSeedFiber.seedAlgebra

variable (t : Fin 3 → ℂ) (i : Fin 4)

local instance incidenceCurveChartCommRing :
    CommRing (AffineCurveChart incidencePoint t i) := inferInstance
local instance seedCurveChartCommRing :
    CommRing (AffineCurveChart (seedPoint (57 : ℂ) Complex.I) t i) := inferInstance
local instance curveChartSeedFiberCommRing : CommRing (CurveChartSeedFiber t i) := inferInstance

def affineCurveChartToParameters :
    Spec (CommRingCat.of (AffineCurveChart incidencePoint t i)) ⟶
      Spec (CommRingCat.of ParameterAlgebra) :=
  Spec.map (CommRingCat.ofHom (R := ParameterAlgebra) (S := AffineCurveChart incidencePoint t i)
    (algebraMap ParameterAlgebra (AffineCurveChart incidencePoint t i)))

def seedAffineCurveChartToComplex :
    Spec (CommRingCat.of (AffineCurveChart (seedPoint (57 : ℂ) Complex.I) t i)) ⟶
      Spec (CommRingCat.of ℂ) :=
  Spec.map (CommRingCat.ofHom (R := ℂ)
    (S := AffineCurveChart (seedPoint (57 : ℂ) Complex.I) t i)
    (algebraMap ℂ (AffineCurveChart (seedPoint (57 : ℂ) Complex.I) t i)))

abbrev AffineCurveChartSeedFiberScheme :=
  pullback seedParameterMorphism (affineCurveChartToParameters t i)

def affineCurveChartSeedFiberIso :
    AffineCurveChartSeedFiberScheme t i ≅
      Spec (CommRingCat.of (AffineCurveChart (seedPoint (57 : ℂ) Complex.I) t i)) :=
  pullbackSpecIso ParameterAlgebra ℂ (AffineCurveChart incidencePoint t i) ≪≫
    Scheme.Spec.mapIso (curveChartSeedFiberEquiv t i).toRingEquiv.toCommRingCatIso.symm.op

@[reassoc] theorem affineCurveChartSeedFiberIso_inv_snd :
    (affineCurveChartSeedFiberIso t i).inv ≫
      pullback.snd seedParameterMorphism (affineCurveChartToParameters t i) =
        Spec.map (CommRingCat.ofHom (curveChartSpecialization t i)) := by
  change (Spec.map (CommRingCat.ofHom (curveChartSeedFiberEquiv t i).toRingHom) ≫
      (pullbackSpecIso ParameterAlgebra ℂ (AffineCurveChart incidencePoint t i)).inv) ≫
        pullback.snd _ _ = _
  rw [Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp]
  rfl

@[reassoc] theorem affineCurveChartSeedFiberIso_inv_fst :
    (affineCurveChartSeedFiberIso t i).inv ≫
      pullback.fst seedParameterMorphism (affineCurveChartToParameters t i) =
        seedAffineCurveChartToComplex t i := by
  change (Spec.map (CommRingCat.ofHom (curveChartSeedFiberEquiv t i).toRingHom) ≫
      (pullbackSpecIso ParameterAlgebra ℂ (AffineCurveChart incidencePoint t i)).inv) ≫
        pullback.fst _ _ = _
  rw [Category.assoc, pullbackSpecIso_inv_fst', ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  exact (curveChartSeedFiberEquiv t i).commutes c

def projectiveCurveChartToParameters :
    (curveCoordinatePatch incidencePoint t i).toScheme ⟶
      Spec (CommRingCat.of ParameterAlgebra) :=
  (curveCoordinatePatch incidencePoint t i).ι ≫ relativeCurveToBase incidencePoint t

theorem curveCoordinateAffineChart_hom_overParameters :
    (curveCoordinateAffineChart incidencePoint t i).hom ≫ affineCurveChartToParameters t i =
      projectiveCurveChartToParameters t i := by
  change (curveCoordinateAffineChart incidencePoint t i).hom ≫
      Spec.map (CommRingCat.ofHom
        (algebraMap ParameterAlgebra (AffineCurveChart incidencePoint t i))) =
    (curveCoordinatePatch incidencePoint t i).ι ≫ relativeCurveToBase incidencePoint t
  rw [← curveCoordinateAffineChart_overBase incidencePoint t i]
  simp only [Iso.hom_inv_id_assoc]

abbrev ProjectiveCurveChartSeedFiber :=
  pullback seedParameterMorphism (projectiveCurveChartToParameters t i)

def projectiveCurveChartFiberToAffineFiber :
    ProjectiveCurveChartSeedFiber t i ≅ AffineCurveChartSeedFiberScheme t i :=
  asIso (pullback.map seedParameterMorphism (projectiveCurveChartToParameters t i)
    seedParameterMorphism (affineCurveChartToParameters t i)
    (𝟙 _) (curveCoordinateAffineChart incidencePoint t i).hom (𝟙 _)
    (by simp) (by simpa using (curveCoordinateAffineChart_hom_overParameters t i).symm))

@[reassoc] theorem projectiveCurveChartFiberToAffineFiber_hom_snd :
    (projectiveCurveChartFiberToAffineFiber t i).hom ≫
      pullback.snd seedParameterMorphism (affineCurveChartToParameters t i) =
        pullback.snd seedParameterMorphism (projectiveCurveChartToParameters t i) ≫
          (curveCoordinateAffineChart incidencePoint t i).hom := by
  simp [projectiveCurveChartFiberToAffineFiber]

@[reassoc] theorem projectiveCurveChartFiberToAffineFiber_hom_fst :
    (projectiveCurveChartFiberToAffineFiber t i).hom ≫
      pullback.fst seedParameterMorphism (affineCurveChartToParameters t i) =
        pullback.fst seedParameterMorphism (projectiveCurveChartToParameters t i) := by
  simp [projectiveCurveChartFiberToAffineFiber]

@[reassoc] theorem projectiveCurveChartFiberToAffineFiber_inv_snd :
    (projectiveCurveChartFiberToAffineFiber t i).inv ≫
      pullback.snd seedParameterMorphism (projectiveCurveChartToParameters t i) =
        pullback.snd seedParameterMorphism (affineCurveChartToParameters t i) ≫
          (curveCoordinateAffineChart incidencePoint t i).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, projectiveCurveChartFiberToAffineFiber_hom_snd]
  simp

@[reassoc] theorem projectiveCurveChartFiberToAffineFiber_inv_fst :
    (projectiveCurveChartFiberToAffineFiber t i).inv ≫
      pullback.fst seedParameterMorphism (projectiveCurveChartToParameters t i) =
        pullback.fst seedParameterMorphism (affineCurveChartToParameters t i) := by
  rw [Iso.inv_comp_eq]
  exact (projectiveCurveChartFiberToAffineFiber_hom_fst t i).symm

/-- The exact seed pullback of the actual original projective curve
coordinate open, with its literal fixed-vector affine seed equations. -/
def projectiveCurveChartSeedFiberIso :
    ProjectiveCurveChartSeedFiber t i ≅
      Spec (CommRingCat.of (AffineCurveChart (seedPoint (57 : ℂ) Complex.I) t i)) :=
  projectiveCurveChartFiberToAffineFiber t i ≪≫ affineCurveChartSeedFiberIso t i

@[reassoc] theorem projectiveCurveChartSeedFiberIso_inv_snd :
    (projectiveCurveChartSeedFiberIso t i).inv ≫
      pullback.snd seedParameterMorphism (projectiveCurveChartToParameters t i) =
        Spec.map (CommRingCat.ofHom (curveChartSpecialization t i)) ≫
          (curveCoordinateAffineChart incidencePoint t i).inv := by
  change ((affineCurveChartSeedFiberIso t i).inv ≫
      (projectiveCurveChartFiberToAffineFiber t i).inv) ≫
        pullback.snd seedParameterMorphism (projectiveCurveChartToParameters t i) = _
  rw [Category.assoc, projectiveCurveChartFiberToAffineFiber_inv_snd,
    ← Category.assoc, affineCurveChartSeedFiberIso_inv_snd]

@[reassoc] theorem projectiveCurveChartSeedFiberIso_inv_fst :
    (projectiveCurveChartSeedFiberIso t i).inv ≫
      pullback.fst seedParameterMorphism (projectiveCurveChartToParameters t i) =
        seedAffineCurveChartToComplex t i := by
  change ((affineCurveChartSeedFiberIso t i).inv ≫
      (projectiveCurveChartFiberToAffineFiber t i).inv) ≫
        pullback.fst seedParameterMorphism (projectiveCurveChartToParameters t i) = _
  rw [Category.assoc, projectiveCurveChartFiberToAffineFiber_inv_fst,
    affineCurveChartSeedFiberIso_inv_fst]

end CycleQ2RelativeCurveChartFiberScheme
end

/-!
## Restricting the canonical global seed curve map to its actual charts

The canonical graded seed specialization induces a map between the
actual degree-zero coordinate rings. After the established chart
equivalences, this is exactly the same affine quotient specialization
used to compute the scheme-theoretic chart fiber. Consequently the
single global Proj map has the required naturality square on each
weight-one coordinate open. This supplies compatibility of the local
fiber comparisons with the global map, rather than inferring gluing
from independent local isomorphisms.
-/

noncomputable section

namespace CycleQ2RelativeCurveSeedChart

open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization
open CycleQ2IncidenceNormalForm CycleQ2IncidenceUniversalChart CycleQ2IncidenceImageLine
  CycleQ2IncidenceEtaleParameter CycleQ2IncidencePolynomialJacobianBinding
  CycleQ2GeometricIncidenceProj CycleQ2IncidenceDehomogenizedChart
  CycleQ2IncidenceChartFiberScheme CycleQ2RelativeConstantSection
  CycleQ2RelativeConstantCurve CycleQ2RelativeConstantCurveFiber
  CycleQ2RelativeCurveChart CycleQ2RelativeCurveChartScheme
  CycleQ2RelativeCurveChartFiber CycleQ2RelativeCurveSeedMap
  CycleQ2RelativeCurveSeedProj CycleQ2SpecializedProjectiveCurve
  CycleQ2SpecializedCurveCoordinateChart CycleQ2GradedAwaySpecialization

attribute [local instance] CycleQ2RelativeCurveSeedMap.incidenceSurfaceCommRing
  CycleQ2RelativeCurveSeedMap.seedSurfaceCommRing
  CycleQ2RelativeCurveSeedMap.relativeCurveCommRing
  CycleQ2RelativeCurveSeedMap.specializedCurveCommRing
  CycleQ2RelativeCurveChartScheme.curveCoordinateCommRing
  CycleQ2RelativeCurveChart.coordinateRingCommRing
  CycleQ2RelativeCurveChart.coordinateLocalizationCommRing
  CycleQ2RelativeCurveChart.dehomogenizedCommRing
  CycleQ2SpecializedCurveCoordinateChart.specializedCoordinateCommRing
  CycleQ2RelativeCurveChartFiber.incidenceCurveChartCommRing
  CycleQ2RelativeCurveChartFiber.seedCurveChartCommRing

private theorem seedPolynomial_homogeneous {p : MvPolynomial (Fin 5) ParameterAlgebra}
    {n : ℕ} (hp : p.IsWeightedHomogeneous geometricWeight n) :
    (MvPolynomial.map seedMap p).IsWeightedHomogeneous geometricWeight n := by
  intro d hd
  apply hp
  intro hz
  apply hd
  rw [MvPolynomial.coeff_map, hz, map_zero]

def seedCurveCoordinateSpecialization (t : Fin 3 → ℂ) (i : Fin 4) :
    CurveCoordinateRing incidencePoint t i →+*
      SpecializedCoordinateRing (seedPoint (57 : ℂ) Complex.I) t i :=
  awayMapOfEq (seedCurveGradedMap t)
    (relativeCurveRingMap incidencePoint t (surfaceQuotient incidencePoint (X i.castSucc)))
    (specializedCurveRingMap (seedPoint (57 : ℂ) Complex.I) t
      (surfaceQuotient (seedPoint (57 : ℂ) Complex.I) (X i.castSucc)))
    (seedCurveGradedMap_coordinate t i.castSucc)

theorem seedCurveCoordinateSpecialization_fraction (t : Fin 3 → ℂ) (i : Fin 4)
    (n : ℕ) (p : MvPolynomial (Fin 5) ParameterAlgebra)
    (hp : p.IsWeightedHomogeneous geometricWeight n) :
    seedCurveCoordinateSpecialization t i
        (coordinateCurveMap incidencePoint t i (homogeneousFraction incidencePoint i n p hp)) =
      specializedCoordinateMap (seedPoint (57 : ℂ) Complex.I) t i
        (homogeneousFraction (seedPoint (57 : ℂ) Complex.I) i n
          (MvPolynomial.map seedMap p) (seedPolynomial_homogeneous hp)) := by
  have hpSource : surfaceQuotient incidencePoint p ∈ surfaceGrade incidencePoint (n • (1 : ℕ)) := by
    simpa only [smul_eq_mul, mul_one] using
      (show surfaceQuotient incidencePoint p ∈ surfaceGrade incidencePoint n from ⟨p, hp, rfl⟩)
  have hpTarget : surfaceQuotient (seedPoint (57 : ℂ) Complex.I) (MvPolynomial.map seedMap p) ∈
      surfaceGrade (seedPoint (57 : ℂ) Complex.I) (n • (1 : ℕ)) := by
    simpa only [smul_eq_mul, mul_one] using
      (show surfaceQuotient (seedPoint (57 : ℂ) Complex.I) (MvPolynomial.map seedMap p) ∈
        surfaceGrade (seedPoint (57 : ℂ) Complex.I) n from
          ⟨MvPolynomial.map seedMap p, seedPolynomial_homogeneous hp, rfl⟩)
  change awayMapOfEq (seedCurveGradedMap t) _ _ _
    (Away.map (relativeCurveRingMap incidencePoint t) _
      (Away.mk (surfaceGrade incidencePoint) (coordinate_mem_grade incidencePoint i)
        n (surfaceQuotient incidencePoint p) _)) =
    Away.map (specializedCurveRingMap (seedPoint (57 : ℂ) Complex.I) t) _
      (Away.mk (surfaceGrade (seedPoint (57 : ℂ) Complex.I))
        (coordinate_mem_grade (seedPoint (57 : ℂ) Complex.I) i)
        n (surfaceQuotient (seedPoint (57 : ℂ) Complex.I) (MvPolynomial.map seedMap p)) _)
  have hsource := Away.map_mk (relativeCurveRingMap incidencePoint t)
    (surfaceQuotient incidencePoint (X i.castSucc)) (coordinate_mem_grade incidencePoint i)
      n (surfaceQuotient incidencePoint p) hpSource
  refine (congrArg (awayMapOfEq (seedCurveGradedMap t)
    (relativeCurveRingMap incidencePoint t (surfaceQuotient incidencePoint (X i.castSucc)))
    (specializedCurveRingMap (seedPoint (57 : ℂ) Complex.I) t
      (surfaceQuotient (seedPoint (57 : ℂ) Complex.I) (X i.castSucc)))
    (seedCurveGradedMap_coordinate t i.castSucc)) hsource).trans ?_
  refine (awayMapOfEq_mk (seedCurveGradedMap t)
    (relativeCurveRingMap incidencePoint t (surfaceQuotient incidencePoint (X i.castSucc)))
    (specializedCurveRingMap (seedPoint (57 : ℂ) Complex.I) t
      (surfaceQuotient (seedPoint (57 : ℂ) Complex.I) (X i.castSucc)))
    (seedCurveGradedMap_coordinate t i.castSucc)
    ((relativeCurveRingMap incidencePoint t).2 (coordinate_mem_grade incidencePoint i))
    ((specializedCurveRingMap (seedPoint (57 : ℂ) Complex.I) t).2
      (coordinate_mem_grade (seedPoint (57 : ℂ) Complex.I) i))
    n (relativeCurveRingMap incidencePoint t (surfaceQuotient incidencePoint p))
      ((relativeCurveRingMap incidencePoint t).2 hpSource)).trans ?_
  refine Eq.trans ?_ (Away.map_mk (specializedCurveRingMap (seedPoint (57 : ℂ) Complex.I) t)
    (surfaceQuotient (seedPoint (57 : ℂ) Complex.I) (X i.castSucc))
    (coordinate_mem_grade (seedPoint (57 : ℂ) Complex.I) i)
      n (surfaceQuotient (seedPoint (57 : ℂ) Complex.I) (MvPolynomial.map seedMap p)) hpTarget).symm
  have hnum : seedCurveGradedMap t (relativeCurveRingMap incidencePoint t
        (surfaceQuotient incidencePoint p)) =
      specializedCurveRingMap (seedPoint (57 : ℂ) Complex.I) t
        (surfaceQuotient (seedPoint (57 : ℂ) Complex.I) (MvPolynomial.map seedMap p)) := by
    change seedCurveRingSpecialization t
      (Ideal.Quotient.mk (relativeSectionIdeal incidencePoint t)
        (Ideal.Quotient.mk (pointEquations incidencePoint) p)) = _
    rw [seedCurveRingSpecialization_mk, seedSurfaceSpecialization_mk]
    rfl
  apply HomogeneousLocalization.val_injective
  simp only [Away.val_mk, hnum]

/-- The canonical global graded specialization is the already computed
affine quotient specialization in the exact original chart coordinates. -/
theorem seedCurveCoordinateSpecialization_chart (t : Fin 3 → ℂ) (i : Fin 4)
    (a : CurveCoordinateRing incidencePoint t i) :
    specializedCoordinateChartEquiv (seedPoint (57 : ℂ) Complex.I) t i
        (seedCurveCoordinateSpecialization t i a) =
      curveChartSpecialization t i (curveCoordinateChartEquiv incidencePoint t i a) := by
  obtain ⟨b, rfl⟩ := coordinateCurveMap_surjective incidencePoint t i a
  obtain ⟨n, c, hc, rfl⟩ := Away.mk_surjective (surfaceGrade incidencePoint)
    (coordinate_mem_grade incidencePoint i) b
  obtain ⟨p, hp, rfl⟩ := hc
  have hp' : p.IsWeightedHomogeneous geometricWeight n := by simpa using hp
  change specializedCoordinateChartEquiv (seedPoint (57 : ℂ) Complex.I) t i
      (seedCurveCoordinateSpecialization t i
        (coordinateCurveMap incidencePoint t i
          (homogeneousFraction incidencePoint i n p hp'))) =
    curveChartSpecialization t i (curveCoordinateChartEquiv incidencePoint t i
      (coordinateCurveMap incidencePoint t i (homogeneousFraction incidencePoint i n p hp')))
  simp only [seedCurveCoordinateSpecialization_fraction, specializedCoordinateChartEquiv_map,
    curveCoordinateChartEquiv_map, familyCoordinateChartEquiv_homogeneousFraction,
    curveChartSpecialization_mk, seedChartSpecialization_dehomogenizedPolynomial]

theorem seedCurveToRelative_preimage_coordinatePatch (t : Fin 3 → ℂ) (i : Fin 4) :
    seedCurveToRelative t ⁻¹ᵁ curveCoordinatePatch incidencePoint t i =
      specializedCoordinatePatch (seedPoint (57 : ℂ) Complex.I) t i := by
  rw [curveCoordinatePatch, seedCurveToRelative, Proj.map_preimage_basicOpen]
  erw [seedCurveGradedMap_coordinate]
  rfl

@[reassoc] theorem seedCurveCoordinateSpecialization_awayι (t : Fin 3 → ℂ) (i : Fin 4) :
    Proj.awayι (specializedCurveGrade (seedPoint (57 : ℂ) Complex.I) t)
        (specializedCurveRingMap (seedPoint (57 : ℂ) Complex.I) t
          (surfaceQuotient (seedPoint (57 : ℂ) Complex.I) (X i.castSucc)))
        ((specializedCurveRingMap (seedPoint (57 : ℂ) Complex.I) t).2
          (coordinate_mem_grade (seedPoint (57 : ℂ) Complex.I) i)) (by decide) ≫
      seedCurveToRelative t =
        Spec.map (CommRingCat.ofHom (seedCurveCoordinateSpecialization t i)) ≫
          Proj.awayι (relativeCurveGrade incidencePoint t)
            (relativeCurveRingMap incidencePoint t (surfaceQuotient incidencePoint (X i.castSucc)))
            ((relativeCurveRingMap incidencePoint t).2 (coordinate_mem_grade incidencePoint i))
            (by decide) :=
  awayι_comp_map_of_eq (seedCurveGradedMap t) (irrelevant_le_map_seedCurveGradedMap t)
    _ _ (seedCurveGradedMap_coordinate t i.castSucc) (by decide : 0 < (1 : ℕ))
    ((relativeCurveRingMap incidencePoint t).2 (coordinate_mem_grade incidencePoint i))
    ((specializedCurveRingMap (seedPoint (57 : ℂ) Complex.I) t).2
      (coordinate_mem_grade (seedPoint (57 : ℂ) Complex.I) i))

/-- The one global Proj map restricts to the exact chart specialization
used in projectiveCurveChartSeedFiberIso. -/
@[reassoc] theorem seedCurveToRelative_on_coordinateChart (t : Fin 3 → ℂ) (i : Fin 4) :
    (specializedCoordinateAffineChart (seedPoint (57 : ℂ) Complex.I) t i).inv ≫
        (specializedCoordinatePatch (seedPoint (57 : ℂ) Complex.I) t i).ι ≫
          seedCurveToRelative t =
      Spec.map (CommRingCat.ofHom (curveChartSpecialization t i)) ≫
        (curveCoordinateAffineChart incidencePoint t i).inv ≫
          (curveCoordinatePatch incidencePoint t i).ι := by
  have hspec :
      Spec.map (CommRingCat.ofHom
          (specializedCoordinateChartEquiv (seedPoint (57 : ℂ) Complex.I) t i).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (seedCurveCoordinateSpecialization t i)) =
      Spec.map (CommRingCat.ofHom (curveChartSpecialization t i)) ≫
        Spec.map (CommRingCat.ofHom (curveCoordinateChartEquiv incidencePoint t i).toRingHom) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact seedCurveCoordinateSpecialization_chart t i a
  change (Spec.map (CommRingCat.ofHom
        (specializedCoordinateChartEquiv (seedPoint (57 : ℂ) Complex.I) t i).toRingHom) ≫
      (Proj.basicOpenIsoSpec (specializedCurveGrade (seedPoint (57 : ℂ) Complex.I) t)
        (specializedCurveRingMap (seedPoint (57 : ℂ) Complex.I) t
          (surfaceQuotient (seedPoint (57 : ℂ) Complex.I) (X i.castSucc)))
        ((specializedCurveRingMap (seedPoint (57 : ℂ) Complex.I) t).2
          (coordinate_mem_grade (seedPoint (57 : ℂ) Complex.I) i)) (by decide)).inv) ≫
      (specializedCoordinatePatch (seedPoint (57 : ℂ) Complex.I) t i).ι ≫
        seedCurveToRelative t =
    Spec.map (CommRingCat.ofHom (curveChartSpecialization t i)) ≫
      (Spec.map (CommRingCat.ofHom (curveCoordinateChartEquiv incidencePoint t i).toRingHom) ≫
        (Proj.basicOpenIsoSpec (relativeCurveGrade incidencePoint t)
          (relativeCurveRingMap incidencePoint t (surfaceQuotient incidencePoint (X i.castSucc)))
          ((relativeCurveRingMap incidencePoint t).2 (coordinate_mem_grade incidencePoint i))
          (by decide)).inv) ≫ (curveCoordinatePatch incidencePoint t i).ι
  dsimp only [specializedCoordinatePatch, curveCoordinatePatch]
  simp only [Category.assoc, Proj.basicOpenIsoSpec_inv_ι_assoc,
    Proj.basicOpenIsoSpec_inv_ι]
  rw [seedCurveCoordinateSpecialization_awayι t i]
  have h := congrArg
    (fun f : Spec (CommRingCat.of (AffineCurveChart (seedPoint (57 : ℂ) Complex.I) t i)) ⟶
      Spec (CommRingCat.of (CurveCoordinateRing incidencePoint t i)) =>
        f ≫ Proj.awayι (relativeCurveGrade incidencePoint t)
          (relativeCurveRingMap incidencePoint t (surfaceQuotient incidencePoint (X i.castSucc)))
          ((relativeCurveRingMap incidencePoint t).2 (coordinate_mem_grade incidencePoint i))
          (by decide)) hspec
  simpa only [Category.assoc] using h

end CycleQ2RelativeCurveSeedChart
end

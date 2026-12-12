import Proposal.GeometricCoordinateCechTrace
import Proposal.GeometricCanonicalResidueNonzero
import Proposal.GeometricCanonicalResidueScalar
import Proposal.GeometricLiteralCanonicalProjectionFrame

/-!
# A normalized generator for the canonical residue

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-!
## The standard canonical residue monomial

On the triple intersection the numerator x₀²w² is the (2,2) basis vector.
Dividing by x₁x₂x₃ shifts its Laurent exponent to (-1,-1,-1).
-/

noncomputable section

namespace CycleQ2LiteralResidueMonomial

open MvPolynomial CycleQ2IncidenceNormalForm CycleQ2IncidenceEquations
  CycleQ2SegreTangentLocal CycleQ2SeedQuotientFiniteFree CycleQ2SeedCechThreeOpen
  CycleQ2SeedCechLocalization CycleQ2SeedCechLocalizedBasis
  CycleQ2GeometricSurfaceCoordinates CycleQ2GeometricSeedNormalIdeals
  CycleQ2GeometricCoordinateCharacter CycleQ2GeometricLaurentTop CycleQ2CoordinateCechTrace

/-- The literal fraction in the original Laurent basis over the base coordinates. -/
theorem residueFraction_coordinates (r : ℂ) (ab : ShiftIndex) :
    coordinateLaurent r Finset.univ (polynomialFraction r 1 ((X 0)^2 * (X 4)^2)) ab =
      if ab = (2,2) then T ℂ (fun _ => -1) else 0 := by
  classical
  let p : Poly ℂ := (X 0)^2 * (X 4)^2
  let f := polynomialFraction r 1 p
  have h := congrArg (seedCoordinateEquiv r Finset.univ)
    (polynomialFraction_spec r 1 p)
  simp only [pow_one, map_mul, seedCoordinateEquiv_base, seedRingEquiv_coordinateProduct,
    seedRingEquiv_quotient] at h
  have hcoord := congrArg (fun z => localizedCoordinates ℂ r Complex.I Finset.univ z ab) h
  rw [seed_coordinates_mul_base, localizedCoordinates_algebraMap, baseToLaurent_baseProduct] at hcoord
  have hb := seedBasis_apply ℂ r Complex.I ((2,2) : ShiftIndex)
  change seedBasis ℂ r Complex.I (2,2) =
    Ideal.Quotient.mk _ ((X 0)^2 * (X 4)^2) at hb
  rw [← hb, Module.Basis.repr_self] at hcoord
  change T ℂ (openExponent Finset.univ) * coordinateLaurent r Finset.univ f ab = _ at hcoord
  change coordinateLaurent r Finset.univ f ab = _
  have hexp : openExponent Finset.univ + (fun _ => -1) = 0 := by
    ext i
    simp [openExponent]
  apply (T_isUnit ℂ (openExponent Finset.univ)).mul_right_injective
  dsimp only
  rw [hcoord]
  by_cases hab : ab = (2,2)
  · subst ab
    simp [T_mul, hexp]
  · simp [hab]

theorem residueFraction_trace :
    localCoefficient 57 Finset.univ (2,2) (fun _ => -1)
      (polynomialFraction 57 1 ((X 0)^2 * (X 4)^2)) = 1 := by
  change (coordinateLaurent 57 Finset.univ _ (2,2)).coeff (fun _ => -1) = 1
  rw [residueFraction_coordinates]
  simp [T, AddMonoidAlgebra.coeff_single]

end CycleQ2LiteralResidueMonomial
end

/-!
## Scalar compatibility of the literal canonical residue coefficient

The fixed coordinate Laurent coefficient and both Mayer--Vietoris
boundaries use the same complex structure on the actual projective
surface. On canonical sections this action is multiplication by the
restricted global complex coefficient.
-/

section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace CycleQ2LiteralCanonicalTraceLinearity

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
  CycleQ2GeometricDifferentialSheaf CycleQ2GeometricSheafCohomologyScalar
  CycleQ2CartierSurfaceGrading CycleQ2GeometricSeedNormalIdeals
  CycleQ2GeometricCartierNormalLift CycleQ2GeometricSurfaceCoordinates
  CycleQ2GeometricSurfaceCoefficients CycleQ2ProjectiveCoordinateCohomology
  CycleQ2ProjectiveCoordinateH2 CycleQ2SurfaceSectionCoefficients
  CycleQ2SurfaceCechTwoScalar CycleQ2CanonicalResidueNonzero
  CycleQ2CanonicalCoordinateH2 CycleQ2CoordinateCechTrace

private abbrev Forms := CycleQ2CanonicalResidueSheaf.CanonicalForms

local instance : HasExt.{1} (Sheaf (Opens.grothendieckTopology Surface) AddCommGrpCat.{0}) :=
  HasExt.standard _

/-- The induced endomorphism of the actual canonical sections over the triple open. -/
def sectionScalar (c : ℂ) : CanonicalSheaf.obj.obj (op TripleOpen) →+
    CanonicalSheaf.obj.obj (op TripleOpen) :=
  ((scalarEnd Surface.sheaf (surfaceGlobalCoefficient 57 1) Forms c).hom.app (op TripleOpen)).hom

theorem canonicalConnecting_smul (c : ℂ) (s : CanonicalSheaf.obj.obj (op TripleOpen)) :
    canonicalConnecting (sectionScalar c s) = c • canonicalConnecting s :=
  (CycleQ2ThreeOpenH2Naturality.connectingAtTop_naturality
    (scalarEnd Surface.sheaf (surfaceGlobalCoefficient 57 1) Forms c)
    (CoordinateOpen 0) (CoordinateOpen 1) (CoordinateOpen 2) coordinateCover s).symm

private theorem sectionCoefficient_scalar (I : Finset (Fin 3)) (hI : I.Nonempty) (c : ℂ) :
    sectionCoefficient 57 1 I hI
        (coefficientOn Surface.sheaf (surfaceGlobalCoefficient 57 1)
          (coordinateIntersection 57 1 I) c) = algebraMap ℂ (CoordinateLocal 57 1 I) c := by
  have h := coefficientOn_basicOpen 57 1 (coordinateProduct 57 1 I)
    (coordinateProduct_mem_grade 57 1 I) (Finset.card_pos.mpr hI) c
  have hh := congrArg (fun z : HomogeneousCoordinateLocal 57 1 I => z.val) h
  refine hh.trans ?_
  change Localization.mk (algebraMap ℂ (SurfaceRing 57 1) c) 1 = _
  rw [Localization.mk_one_eq_algebraMap, ← IsScalarTower.algebraMap_apply]

private theorem coefficientAt_scalar (I : Finset (Fin 3)) (hI : I.Nonempty)
    (O : Surface.Opens) (hO : O = coordinateIntersection 57 1 I)
    (c : ℂ) (s : Forms.val.obj (op O)) :
    CycleQ2CanonicalCoordinateCoefficients.canonicalCoefficientAt I hI O hO
      ((scalarEnd Surface.sheaf (surfaceGlobalCoefficient 57 1) Forms c).hom.app (op O) s) =
    c • CycleQ2CanonicalCoordinateCoefficients.canonicalCoefficientAt I hI O hO s := by
  subst O
  let i := hI.choose
  let hi : i ∈ I := hI.choose_spec
  let U := coordinateIntersection 57 1 I
  let a := coefficientOn Surface.sheaf (surfaceGlobalCoefficient 57 1) U c
  let f := (CycleQ2SurfaceCoordinateFrames.coordinateExteriorFrame i).app U
    (intersection_le_chart 57 1 i hi)
  let k := (CycleQ2SurfaceCoordinateCubicFrames.orientation i : CoordinateLocal 57 1 I) *
    algebraMap (SurfaceRing 57 1) (CoordinateLocal 57 1 I) ((coordinateElement 57 1 i)^3)
  change k * (sectionCoefficient 57 1 I hI) (f (a • s)) =
    c • (k * (sectionCoefficient 57 1 I hI) (f s))
  rw [map_smul, smul_eq_mul, map_mul, sectionCoefficient_scalar, Algebra.smul_def]
  ring

theorem canonicalSectionTrace_smul (c : ℂ) (s : CanonicalSheaf.obj.obj (op TripleOpen)) :
    canonicalSectionTrace (sectionScalar c s) = c • canonicalSectionTrace s := by
  have h := coefficientAt_scalar Finset.univ (by simp) TripleOpen
    (coordinateIntersection_univ 57 1).symm c s
  change CycleQ2CanonicalCoordinateCoefficients.canonicalCoefficient (sectionScalar c s) =
    c • CycleQ2CanonicalCoordinateCoefficients.canonicalCoefficient s at h
  exact (congrArg (localCoefficient 57 Finset.univ (2,2) (fun _ => -1)) h).trans
    ((localCoefficient 57 Finset.univ (2,2) (fun _ => -1)).map_smul c _)

end CycleQ2LiteralCanonicalTraceLinearity

end

end

/-!
## The normalized canonical residue generator

The fraction `x₀² w² / (x₁ x₂ x₃)` has degree three on the triple
intersection. Its actual canonical section has Laurent residue one.
-/

section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace CycleQ2LiteralCanonicalResidueGenerator

open CategoryTheory Opposite MvPolynomial AlgebraicGeometry
  CycleQ2GeometricSeedNormalIdeals CycleQ2GeometricSurfaceCoordinates
  CycleQ2GeometricCoordinateCharacter CycleQ2CartierSurfaceGrading
  CycleQ2GradedLocalizationProjection CycleQ2LiteralCanonicalDegreeProjection
  CycleQ2ProjectiveCoordinateCohomology CycleQ2ProjectiveCoordinateH2
  CycleQ2CanonicalCoordinateCoefficients CycleQ2CanonicalResidueNonzero

/-- The standard Laurent monomial on the literal surface. -/
def residueFraction : CoordinateLocal 57 1 Finset.univ :=
  polynomialFraction 57 1 ((X 0)^2 * (X 4)^2)

private theorem residueFraction_degreeThree :
    degreeThree Finset.univ (by simp) residueFraction = residueFraction := by
  let p : MvPolynomial (Fin 5) ℂ := (X 0)^2 * (X 4)^2
  have h0 : (X (0 : Fin 5) : MvPolynomial (Fin 5) ℂ).IsWeightedHomogeneous
      CycleQ2CartierSurfaceGrading.weight 1 :=
    isWeightedHomogeneous_X ℂ CycleQ2CartierSurfaceGrading.weight 0
  have h4 : (X (4 : Fin 5) : MvPolynomial (Fin 5) ℂ).IsWeightedHomogeneous
      CycleQ2CartierSurfaceGrading.weight 2 :=
    isWeightedHomogeneous_X ℂ CycleQ2CartierSurfaceGrading.weight 4
  have hp : p.IsWeightedHomogeneous CycleQ2CartierSurfaceGrading.weight 6 :=
    (h0.pow 2).mul (h4.pow 2)
  let f := coordinateProduct 57 1 Finset.univ
  change degreePlus _ _ _ (fraction f 1 (quotientMap 57 1 p)) = _
  rw [degreePlus_fraction]
  change fraction f 1 (GradedRing.proj (surfaceGrade 57 1) 6 (quotientMap 57 1 p)) =
    fraction f 1 (quotientMap 57 1 p)
  congr 1
  exact DirectSum.decompose_of_mem_same _ (surfaceQuotient_mem_grade 57 1 hp)

theorem residueFraction_mem_range : residueFraction ∈ canonicalCoefficient.range := by
  have hr := degreeThree_mem_range Finset.univ (by simp) residueFraction
  rw [residueFraction_degreeThree] at hr
  suffices ∀ (O : Surface.Opens) (hO : O = coordinateIntersection 57 1 Finset.univ),
    residueFraction ∈ (canonicalCoefficientAt Finset.univ (by simp) O hO).range from
    this TripleOpen (coordinateIntersection_univ 57 1).symm
  rintro O rfl
  exact hr

/-- A canonical section with the prescribed explicit Laurent coefficient. -/
def canonicalResidueGenerator : CanonicalSheaf.obj.obj (op TripleOpen) :=
  Classical.choose residueFraction_mem_range

theorem canonicalCoefficient_residueGenerator :
    canonicalCoefficient canonicalResidueGenerator = residueFraction :=
  Classical.choose_spec residueFraction_mem_range

theorem eq_residueGenerator_of_coefficient (s : CanonicalSheaf.obj.obj (op TripleOpen))
    (hs : canonicalCoefficient s = residueFraction) : s = canonicalResidueGenerator :=
  CycleQ2LiteralCanonicalCoefficientRange.canonicalCoefficientAt_injective Finset.univ (by simp)
    TripleOpen (coordinateIntersection_univ 57 1).symm
    (hs.trans canonicalCoefficient_residueGenerator.symm)

/-- The distinguished Laurent residue of the canonical generator is exactly one. -/
theorem canonicalSectionTrace_residueGenerator :
    canonicalSectionTrace canonicalResidueGenerator = 1 := by
  change CycleQ2CoordinateCechTrace.localCoefficient 57 Finset.univ (2,2) (fun _ => -1)
    (canonicalCoefficient canonicalResidueGenerator) = 1
  rw [canonicalCoefficient_residueGenerator]
  exact CycleQ2LiteralResidueMonomial.residueFraction_trace

theorem canonicalConnecting_residueGenerator_ne_zero :
    CycleQ2CanonicalCoordinateH2.canonicalConnecting canonicalResidueGenerator ≠ 0 := by
  intro hz
  have h := canonicalSectionTrace_zero_of_connecting_zero canonicalResidueGenerator hz
  rw [canonicalSectionTrace_residueGenerator] at h
  exact one_ne_zero h

/-- Multiples of the normalized generator realize every complex residue. -/
theorem canonicalCechTrace_surjective : Function.Surjective canonicalCechTrace := by
  intro c
  let s := CycleQ2LiteralCanonicalTraceLinearity.sectionScalar c canonicalResidueGenerator
  refine ⟨QuotientAddGroup.mk s, ?_⟩
  change canonicalSectionTrace
    (CycleQ2LiteralCanonicalTraceLinearity.sectionScalar c canonicalResidueGenerator) = c
  rw [CycleQ2LiteralCanonicalTraceLinearity.canonicalSectionTrace_smul,
    canonicalSectionTrace_residueGenerator, smul_eq_mul, mul_one]

end CycleQ2LiteralCanonicalResidueGenerator

end

end

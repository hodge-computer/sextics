import Proposal.GeometricCanonicalResidueNonzero
import Proposal.GeometricLiteralCanonicalProjectionFrame
import Proposal.GeometricLiteralCotangentConnecting
import Proposal.GeometricLiteralCanonicalH2Surjective
import Proposal.GeometricLiteralCanonicalResidueGenerator

/-!
# The Laurent residue trace on canonical surface cohomology

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## Homogeneous weight of actual canonical sections

In the first chart frame a canonical section on the triple intersection
has coefficient `X₁³` times a degree-zero homogeneous fraction. Clearing
its denominator fixes the Laurent weight at three. Restriction to the
triple intersection preserves the Laurent coordinates for every subcover.
-/

noncomputable section

namespace CycleQ2LiteralCanonicalCoefficientWeight

open CategoryTheory Opposite AlgebraicGeometry MvPolynomial
  CycleQ2GeometricSeedNormalIdeals CycleQ2GeometricSurfaceCoordinates
  CycleQ2GeometricCartierNormalLift CycleQ2GeometricLaurentTop
  CycleQ2GeometricHomogeneousWeight CycleQ2CartierSurfaceGrading
  CycleQ2ProjectiveCoordinateCohomology CycleQ2ProjectiveCoordinateH2
  CycleQ2SurfaceSectionCoefficients CycleQ2CoordinateCechTrace
  CycleQ2CanonicalCoordinateCoefficients

private theorem coordinateCube_weight (q : HomogeneousCoordinateTop 57) :
    algebraMap (SurfaceRing 57 1) (CoordinateLocal 57 1 Finset.univ)
      ((coordinateElement 57 1 0)^3) * q.val ∈ coordinateLocalWeight 57 3 Finset.univ := by
  obtain ⟨n,p,hp,hfrac⟩ := homogeneous_coordinate_fraction 57 q
  let g := CycleQ2SurfaceCoordinateCubicFrames.coordinateCube 0
  have hg : g.val.IsWeightedHomogeneous CycleQ2GeometricCoordinateWeight.weight 3 :=
    g.property
  have hcube : (coordinateElement 57 1 0)^3 = quotientMap 57 1 g.val := by
    rw [coordinateElement_eq]
    change (quotientMap 57 1 (X 1))^3 = quotientMap 57 1 ((X 1)^3)
    rw [map_pow]
  apply (mem_coordinateLocalWeight_iff 57 3 Finset.univ _).mpr
  intro ab e he
  apply coordinate_fraction_weight 57 _ (g.val * p) n 3
    (by simpa only [Nat.add_comm] using hg.mul hp) ?_ ab e he
  rw [hcube, mul_assoc, hfrac]
  simp only [map_mul]

private theorem canonicalCoefficientOn_univ_weight
    (ω : CanonicalForms.val.obj (op (coordinateIntersection 57 1 Finset.univ))) :
    canonicalCoefficientOn Finset.univ (by simp) ω ∈
      coordinateLocalWeight 57 3 Finset.univ := by
  let u := coordinateIntersection 57 1 Finset.univ
  let h := intersection_le_chart 57 1 0 (Finset.mem_univ _)
  let a := (CycleQ2SurfaceCoordinateFrames.coordinateExteriorFrame 0).app u h ω
  let q := (coordinateSections 57 1 Finset.univ (by simp)).symm a
  rw [canonicalCoefficientOn_eq Finset.univ (by simp) 0 (Finset.mem_univ _)]
  change ((1 : ℤ) : CoordinateLocal 57 1 Finset.univ) * _ * q.val ∈ _
  simpa only [Int.cast_one,one_mul] using coordinateCube_weight q

/-- Every actual section of the canonical sheaf has Laurent weight three. -/
theorem canonicalCoefficientOn_weight (I : Finset (Fin 3)) (hI : I.Nonempty)
    (ω : CanonicalForms.val.obj (op (coordinateIntersection 57 1 I))) :
    canonicalCoefficientOn I hI ω ∈ coordinateLocalWeight 57 3 I := by
  let h := Finset.subset_univ I
  have hu := canonicalCoefficientOn_univ_weight
    (CanonicalForms.val.map (homOfLE (coordinateIntersection_mono 57 1 h)).op ω)
  rw [canonicalCoefficientOn_restrict hI (by simp) h] at hu
  intro ab e he
  have hz := hu ab e he
  rw [coordinateLaurent_restriction] at hz
  exact hz

theorem canonicalCoefficient_weight (s : CanonicalSheaf.obj.obj (op TripleOpen)) :
    canonicalCoefficient s ∈ coordinateLocalWeight 57 3 Finset.univ := by
  suffices ∀ (O : Surface.Opens) (ho : O = coordinateIntersection 57 1 Finset.univ)
    (ω : CanonicalForms.val.obj (op O)),
    canonicalCoefficientAt Finset.univ (by simp) O ho ω ∈
      coordinateLocalWeight 57 3 Finset.univ from
    this TripleOpen (coordinateIntersection_univ 57 1).symm s
  rintro O rfl ω
  exact canonicalCoefficientOn_univ_weight ω

end CycleQ2LiteralCanonicalCoefficientWeight

end

/-!
## The Laurent residue detects canonical Čech classes

The Laurent description of weight three has one strictly negative monomial.
When its coefficient vanishes, the ordinary localization boundary has pair
primitives. Projecting those primitives to degree three realizes each of them
by a canonical section on its pair open.
-/

noncomputable section

namespace CycleQ2LiteralCanonicalTraceInjective

open CategoryTheory Opposite AlgebraicGeometry
  CycleQ2GeometricSurfaceCoordinates CycleQ2GeometricLaurentTop
  CycleQ2ProjectiveCoordinateCohomology CycleQ2ProjectiveCoordinateH2
  CycleQ2CanonicalCoordinateCoefficients
  CycleQ2CanonicalResidueNonzero CycleQ2SeedCechThreeOpen CycleQ2CoordinateCechTrace
  CycleQ2LiteralCanonicalDegreeProjection CycleQ2LiteralCanonicalCoefficientWeight
  CycleQ2LiteralCanonicalCoefficientRange

private theorem degreeThree_mem_range_at (I : Finset (Fin 3)) (hI : I.Nonempty)
    (O : Surface.Opens) (hO : O = coordinateIntersection 57 1 I)
    (p : CoordinateLocal 57 1 I) :
    degreeThree I hI p ∈ (canonicalCoefficientAt I hI O hO).range := by
  subst O
  exact degreeThree_mem_range I hI p

private theorem degreeThree_fixed_at (I : Finset (Fin 3)) (hI : I.Nonempty)
    (O : Surface.Opens) (hO : O = coordinateIntersection 57 1 I)
    (s : CanonicalForms.val.obj (op O)) :
    degreeThree I hI (canonicalCoefficientAt I hI O hO s) =
      canonicalCoefficientAt I hI O hO s := by
  subst O
  exact degreeThree_canonicalCoefficientOn I hI s

private theorem pair_primitive (i j : Fin 3) (p : CoordinateLocal 57 1 {i,j}) :
    ∃ s, canonicalPairCoefficient i j s = degreeThree {i,j} (by simp) p :=
  degreeThree_mem_range_at {i,j} (by simp) _ (coordinateIntersection_pair 57 1 i j).symm p

/-- Vanishing of the distinguished coefficient yields genuine canonical
pair sections with the prescribed triple boundary. -/
theorem canonicalSection_mem_boundary_of_trace_zero
    (s : CanonicalSheaf.obj.obj (op TripleOpen)) (hs : canonicalSectionTrace s = 0) :
    s ∈ (CycleQ2ThreeOpenSectionH2.boundary CanonicalSheaf
      (CoordinateOpen 0) (CoordinateOpen 1) (CoordinateOpen 2)).range := by
  have hw := canonicalCoefficient_weight s
  obtain ⟨p01,p02,p12,hp⟩ := (coordinate_all_negative_zero_iff 57 (canonicalCoefficient s)).mp
    (by
      intro ab e he
      by_contra hne
      have hdeg := (mem_coordinateLocalWeight_iff 57 3 Finset.univ _).mp hw ab e hne
      obtain ⟨rfl, rfl⟩ := strictlyNegative_weight_three_unique ab e he hdeg
      exact hne hs)
  obtain ⟨s01,h01⟩ := pair_primitive 0 1 p01
  obtain ⟨s02,h02⟩ := pair_primitive 0 2 p02
  obtain ⟨s12,h12⟩ := pair_primitive 1 2 p12
  refine ⟨(s01,s02,s12), ?_⟩
  apply canonicalCoefficientAt_injective Finset.univ (by simp) TripleOpen
    (coordinateIntersection_univ 57 1).symm
  change canonicalCoefficient _ = canonicalCoefficient s
  rw [canonicalCoefficient_boundary, h01, h02, h12]
  have h := congrArg (degreeThree Finset.univ (by simp)) hp
  rw [map_add, map_sub, degreeThree_restrict, degreeThree_restrict, degreeThree_restrict] at h
  exact h.trans (degreeThree_fixed_at Finset.univ (by simp) TripleOpen
    (coordinateIntersection_univ 57 1).symm s)

theorem canonicalConnecting_zero_of_sectionTrace_zero
    (s : CanonicalSheaf.obj.obj (op TripleOpen)) (hs : canonicalSectionTrace s = 0) :
    CycleQ2CanonicalCoordinateH2.canonicalConnecting s = 0 := by
  obtain ⟨⟨a,b,c⟩,h⟩ := canonicalSection_mem_boundary_of_trace_zero s hs
  exact (CycleQ2CanonicalCoordinateH2.canonicalConnecting_eq_zero_iff s).mpr ⟨a,b,c,h⟩

theorem canonicalSectionTrace_eq_zero_iff (s : CanonicalSheaf.obj.obj (op TripleOpen)) :
    canonicalSectionTrace s = 0 ↔ CycleQ2CanonicalCoordinateH2.canonicalConnecting s = 0 :=
  ⟨canonicalConnecting_zero_of_sectionTrace_zero s, canonicalSectionTrace_zero_of_connecting_zero s⟩

/-- The fixed residue embeds the canonical three-open Čech quotient in ℂ. -/
theorem canonicalCechTrace_injective : Function.Injective canonicalCechTrace :=
  (QuotientAddGroup.injective_lift_iff _ _ _).2
    (le_antisymm canonicalBoundary_le_trace_kernel
      (fun s hs => canonicalSection_mem_boundary_of_trace_zero s hs))

end CycleQ2LiteralCanonicalTraceInjective

end

/-!
## The algebraic residue trace on the canonical cohomology of the original surface

Every class in H²(K_D) is represented on the triple coordinate intersection.
Its residue is the Laurent coefficient with basis index (2,2) and exponent
(-1,-1,-1). Its kernel on sections consists exactly of the Čech boundaries.
The class with coefficient x₀²w²/(x₁x₂x₃) has residue one. These facts determine
a complex-linear trace isomorphism and give a nonzero value on the retained
cubic times the Chern connecting class.
-/

noncomputable section

namespace CycleQ2LiteralCotangentTrace

open CategoryTheory CategoryTheory.Abelian Opposite TopologicalSpace AlgebraicGeometry
  CycleQ2CanonicalCoordinateH2 CycleQ2CanonicalResidueNonzero CycleQ2CanonicalCubicDiagram
  CycleQ2IncidenceFirstOrderCanonicalH2 CycleQ2LiteralSheafOneClasses
  CycleQ2LiteralCotangentShortExact CycleQ2LiteralCotangentConnecting
  CycleQ2LiteralCanonicalTraceLinearity CycleQ2LiteralCanonicalTraceInjective
  CycleQ2LiteralCanonicalResidueGenerator CycleQ2LiteralCanonicalH2Surjective

local instance additiveHasExt : HasExt.{1} (TopCat.Sheaf AddCommGrpCat.{0}
    (CycleQ2LiteralProjectiveCotangent.ClosedSurface : TopCat)) := HasExt.standard _

local instance schemeSheavesHasExt (X : Scheme.{0}) :
    HasExt.{1} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) := HasExt.standard _

abbrev TripleSections := CanonicalSheaf.obj.obj (op TripleOpen)
abbrev CanonicalH2 := CanonicalSheaf.H' 2 ⊤

private def residue (x : CanonicalH2) : ℂ :=
  canonicalSectionTrace (Classical.choose (canonicalConnecting_surjective x))

private theorem residue_eq (x : CanonicalH2) (s : TripleSections)
    (h : canonicalConnecting s = x) : residue x = canonicalSectionTrace s := by
  let t := Classical.choose (canonicalConnecting_surjective x)
  have ht : canonicalConnecting t = x := Classical.choose_spec (canonicalConnecting_surjective x)
  have hk : canonicalConnecting (t - s) = 0 := by rw [map_sub, ht, h, sub_self]
  have he := canonicalSectionTrace_zero_of_connecting_zero (t - s) hk
  rwa [map_sub, sub_eq_zero] at he

/-- The normalized Laurent residue on every derived degree-two canonical class. -/
def algebraicTrace : CanonicalH2 →ₗ[ℂ] ℂ where
  toFun := residue
  map_add' x y := by
    obtain ⟨a,ha⟩ := canonicalConnecting_surjective x
    obtain ⟨b,hb⟩ := canonicalConnecting_surjective y
    rw [residue_eq (x+y) (a+b) ((map_add canonicalConnecting a b).trans (congrArg₂ (·+·) ha hb)),
      residue_eq x a ha, residue_eq y b hb, map_add]
  map_smul' c x := by
    obtain ⟨a,ha⟩ := canonicalConnecting_surjective x
    rw [residue_eq (c • x) (sectionScalar c a) ((canonicalConnecting_smul c a).trans (congrArg (c • ·) ha)),
      canonicalSectionTrace_smul, residue_eq x a ha]
    rfl

/-- Evaluation on every coordinate representative is the fixed Laurent coefficient. -/
theorem algebraicTrace_eq (s : TripleSections) :
    algebraicTrace (canonicalConnecting s) = canonicalSectionTrace s := residue_eq _ s rfl

theorem algebraicTrace_eq_zero_iff (x : CanonicalH2) : algebraicTrace x = 0 ↔ x = 0 := by
  obtain ⟨s,rfl⟩ := canonicalConnecting_surjective x
  rw [algebraicTrace_eq, canonicalSectionTrace_eq_zero_iff]

theorem algebraicTrace_injective : Function.Injective algebraicTrace := by
  intro x y h
  apply sub_eq_zero.mp
  exact (algebraicTrace_eq_zero_iff _).mp (by rw [map_sub, h, sub_self])

theorem algebraicTrace_generator :
    algebraicTrace (canonicalConnecting canonicalResidueGenerator) = 1 :=
  (algebraicTrace_eq _).trans canonicalSectionTrace_residueGenerator

/-- The residue with value one on the explicit monomial class identifies H²(K_D) with ℂ. -/
def algebraicTraceEquiv : CanonicalH2 ≃ₗ[ℂ] ℂ :=
  LinearEquiv.ofBijective algebraicTrace ⟨algebraicTrace_injective, by
    intro c
    exact ⟨c • canonicalConnecting canonicalResidueGenerator, by
      rw [map_smul, algebraicTrace_generator, smul_eq_mul, mul_one]⟩⟩

theorem eq_trace_smul_generator (x : CanonicalH2) :
    x = algebraicTrace x • canonicalConnecting canonicalResidueGenerator := by
  apply algebraicTrace_injective
  rw [map_smul, algebraicTrace_generator, smul_eq_mul, mul_one]

/-- A linear functional agrees with the residue when it has the same normalization. -/
theorem eq_algebraicTrace_of_generator (f : CanonicalH2 →ₗ[ℂ] ℂ)
    (hf : f (canonicalConnecting canonicalResidueGenerator) = 1) : f = algebraicTrace := by
  apply LinearMap.ext
  intro x
  calc f x = f (algebraicTrace x • canonicalConnecting canonicalResidueGenerator) :=
          congrArg f (eq_trace_smul_generator x)
       _ = algebraicTrace x := by rw [map_smul, hf, smul_eq_mul, mul_one]

/-- The original Chern boundary paired with the retained cubic has nonzero algebraic residue. -/
theorem chernCubic_trace_ne_zero :
    algebraicTrace (cubicH2 firstOrderWeightedCubic
      (chernDerivedClass.comp cotangentAdditiveShortExact.extClass rfl)) ≠ 0 :=
  fun h => firstOrderCubic_connecting_ne_zero ((algebraicTrace_eq_zero_iff _).mp h)

end CycleQ2LiteralCotangentTrace

end

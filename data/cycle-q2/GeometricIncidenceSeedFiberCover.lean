import Proposal.GeometricIncidenceSeedFiber
import Proposal.GeometricSeedSurfaceGradient
import Proposal.GeometricIncidenceChartSeedFiber
import Proposal.GeometricIncidenceChartMinor
import Proposal.GeometricSeedCoordinateCover
import Mathlib.RingTheory.MvPolynomial.Ideal
import Proposal.GeometricIncidenceChartFiberScheme
import Proposal.GeometricIncidenceSeedChartMinorCover
import Proposal.GeometricIncidenceSmoothSchemeOpens
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# The relative smooth locus contains the seed fiber

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## Transport of a polynomial prime over the original seed

A prime containing the source equations and the seed coefficient kernel
induces a complex polynomial prime by contraction along the canonical
complex coefficient inclusion. Modulo the original prime, specializing
coefficients and then including them again is the identity. This follows
from polynomial ring-homomorphism extensionality, without a polynomial
kernel calculation or a new geometric assumption.

The original seed coordinate cover therefore supplies a weight-one
coordinate outside every relevant source prime over the seed. The
coefficient-kernel condition still has to be obtained from the actual
surface structure morphism when this lemma is used on scheme points.

The geometric strategy is due to Ben Diamond and the collaborators cited
in solution.md. Prepared for fqlx with OpenAI ChatGPT assistance.
-/

noncomputable section

namespace CycleQ2IncidenceSeedPrimeTransport

open MvPolynomial
open CycleQ2IncidenceNormalForm CycleQ2IncidenceEquations
  CycleQ2IncidenceEtaleParameter CycleQ2GeometricIncidenceProj
  CycleQ2IncidenceSeedFiber

/-- The original complex coefficient inclusion, fixing all geometric variables. -/
def coefficientLift : Poly ℂ →+* Poly ParameterAlgebra :=
  MvPolynomial.map (algebraMap ℂ ParameterAlgebra)

def specializedPrime (P : Ideal (Poly ParameterAlgebra)) : Ideal (Poly ℂ) :=
  P.comap coefficientLift

instance specializedPrime_isPrime (P : Ideal (Poly ParameterAlgebra)) [P.IsPrime] :
    (specializedPrime P).IsPrime :=
  Ideal.IsPrime.comap coefficientLift

@[simp] theorem coordinate_mem_specializedPrime_iff
    (P : Ideal (Poly ParameterAlgebra)) (j : Fin 5) :
    (X j : Poly ℂ) ∈ specializedPrime P ↔ (X j : Poly ParameterAlgebra) ∈ P := by
  change MvPolynomial.map (algebraMap ℂ ParameterAlgebra) (X j) ∈ P ↔ _
  rw [MvPolynomial.map_X]

/-- Specialization followed by coefficient inclusion is the identity
after quotienting by any ideal containing the actual seed coefficient kernel. -/
theorem quotient_specialization (P : Ideal (Poly ParameterAlgebra))
    (hcoeff : ∀ a : ParameterAlgebra, seedMap a = 0 → C a ∈ P)
    (p : Poly ParameterAlgebra) :
    Ideal.Quotient.mk P (coefficientLift (MvPolynomial.map seedMap p)) =
      Ideal.Quotient.mk P p := by
  have h : (Ideal.Quotient.mk P).comp
      (coefficientLift.comp (MvPolynomial.map seedMap)) = Ideal.Quotient.mk P := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, coefficientLift, MvPolynomial.map_C]
      apply Ideal.Quotient.eq.mpr
      have hz : seedMap (algebraMap ℂ ParameterAlgebra (seedMap a) - a) = 0 := by
        rw [map_sub, seedMap_complex, sub_self]
      simpa only [map_sub] using
        hcoeff (algebraMap ℂ ParameterAlgebra (seedMap a) - a) hz
    · intro j
      simp only [RingHom.comp_apply, coefficientLift, MvPolynomial.map_X]
  exact RingHom.congr_fun h p

theorem specialization_mem (P : Ideal (Poly ParameterAlgebra))
    (hcoeff : ∀ a : ParameterAlgebra, seedMap a = 0 → C a ∈ P)
    (p : Poly ParameterAlgebra) (hp : p ∈ P) :
    MvPolynomial.map seedMap p ∈ specializedPrime P := by
  change coefficientLift (MvPolynomial.map seedMap p) ∈ P
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [quotient_specialization P hcoeff]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hp

/-- Every relevant prime over the original coefficient seed misses a
weight-one coordinate. The hypotheses are the exact source equations,
coefficient-fiber condition, and relevance condition. -/
theorem seed_fiber_prime_coordinate_cover
    (P : Ideal (Poly ParameterAlgebra)) [P.IsPrime]
    (hcoeff : ∀ a : ParameterAlgebra, seedMap a = 0 → C a ∈ P)
    (hH : pointEquationH incidencePoint ∈ P)
    (hF : pointEquationF incidencePoint ∈ P)
    (hx : ∃ j : Fin 5, (X j : Poly ParameterAlgebra) ∉ P) :
    ∃ i : Fin 4, (X i.castSucc : Poly ParameterAlgebra) ∉ P := by
  have hHseed : smoothH Complex.I ∈ specializedPrime P := by
    simpa only [CycleQ2EtaleIncidenceCurve.seed_cubic] using
      specialization_mem P hcoeff (pointEquationH incidencePoint) hH
  have hFseed : smoothF (57 : ℂ) Complex.I ∈ specializedPrime P := by
    simpa only [CycleQ2EtaleIncidenceCurve.seed_sextic] using
      specialization_mem P hcoeff (pointEquationF incidencePoint) hF
  have hxseed : ∃ j : Fin 5, (X j : Poly ℂ) ∉ specializedPrime P := by
    obtain ⟨j, hj⟩ := hx
    exact ⟨j, by simpa only [coordinate_mem_specializedPrime_iff] using hj⟩
  rcases CycleQ2SeedCoordinateCover.seedPrime_coordinate_cover
      (57 : ℂ) Complex.I (specializedPrime P) hHseed hFseed hxseed with h₁ | h₂ | h₃
  · refine ⟨1, ?_⟩
    change (X (1 : Fin 5) : Poly ParameterAlgebra) ∉ P
    exact (not_congr (coordinate_mem_specializedPrime_iff P 1)).mp h₁
  · refine ⟨2, ?_⟩
    change (X (2 : Fin 5) : Poly ParameterAlgebra) ∉ P
    exact (not_congr (coordinate_mem_specializedPrime_iff P 2)).mp h₂
  · refine ⟨3, ?_⟩
    change (X (3 : Fin 5) : Poly ParameterAlgebra) ∉ P
    exact (not_congr (coordinate_mem_specializedPrime_iff P 3)).mp h₃

end CycleQ2IncidenceSeedPrimeTransport

end

/-!
## Exact seed specialization of the normalized relative Jacobian minors

Coefficient specialization sends the original ordered F,h equations to
the same equations at the literal seed. It therefore preserves their
geometric Jacobian minors. The exact tensor-product comparison of the
actual affine charts sends each normalized relative minor to the
corresponding normalized seed minor.

This is the compatibility needed to transfer the established seed minor
cover through the canonical affine fiber comparison. It introduces no
smoothness or flatness hypothesis and does not assert the whole-fiber
cover or a smooth base neighborhood.

The geometric strategy is due to Ben Diamond and the collaborators cited
in solution.md. Prepared for fqlx with OpenAI ChatGPT assistance.
-/

noncomputable section

namespace CycleQ2IncidenceSeedMinorSpecialization

open MvPolynomial
open scoped TensorProduct
open CycleQ2IncidenceUniversalChart CycleQ2IncidencePolynomialJacobianBinding
  CycleQ2GeometricIncidenceProj CycleQ2IncidenceEtaleParameter
  CycleQ2IncidenceDehomogenizedChart CycleQ2IncidenceChartMinor
  CycleQ2IncidenceChartSeedFiber

attribute [local instance] CycleQ2IncidenceSeedFiber.seedAlgebra

/-- The same ordered pair F,h is retained under the actual seed map. -/
theorem equations_seed :
    (fun a => MvPolynomial.map seedMap
      (CycleQ2IncidenceDehomogenizedChart.equations incidencePoint a)) =
        CycleQ2IncidenceDehomogenizedChart.equations
          (seedPoint (57 : ℂ) Complex.I) := by
  funext a
  fin_cases a
  · exact CycleQ2EtaleIncidenceCurve.seed_sextic.trans literal_pointEquationF.symm
  · exact CycleQ2EtaleIncidenceCurve.seed_cubic.trans literal_pointEquationH.symm

/-- Specialization preserves the geometric derivatives in the minor. -/
theorem surfaceMinor_seed (j k : Fin 5) :
    MvPolynomial.map seedMap (surfaceMinor incidencePoint j k) =
      surfaceMinor (seedPoint (57 : ℂ) Complex.I) j k := by
  change MvPolynomial.map seedMap
      (CycleQ2RelativeJacobianPatch.equationMinor
        (CycleQ2IncidenceDehomogenizedChart.equations incidencePoint) ![j, k]) =
    CycleQ2RelativeJacobianPatch.equationMinor
      (CycleQ2IncidenceDehomogenizedChart.equations
        (seedPoint (57 : ℂ) Complex.I)) ![j, k]
  rw [CycleQ2RelativeJacobianPatch.equationMinor_map, equations_seed]

/-- The exact affine fiber comparison preserves each actual normalized
Jacobian minor, including the original shifted normal coordinate. -/
theorem seedChartFiberEquiv_normalizedMinor (i : Fin 4) (j k : Fin 5) :
    seedChartFiberEquiv i
      (1 ⊗ₜ[ParameterAlgebra] normalizedMinor incidencePoint i j k) =
        normalizedMinor (seedPoint (57 : ℂ) Complex.I) i j k := by
  simpa only [normalizedMinor, surfaceMinor_seed] using
    (seedChartFiberEquiv_dehomogenizedPolynomial i (surfaceMinor incidencePoint j k))

end CycleQ2IncidenceSeedMinorSpecialization

end

/-!
## Coordinate covers of the actual incidence surface and its literal seed

The five original geometric coordinates cover the actual projective
incidence surface for every coefficient algebra and every parameter y.
At the original literal seed, the existing seed equations show that the
three coordinates X1, X2, X3 already meet every relevant prime. Therefore
the four weight-one coordinate opens cover that actual seed surface.

The general five-coordinate argument adapts the existing Cartier cover
proof to the unchanged incidence quotient grading. This module does not
assert that the weight-one opens cover the full relative incidence
surface, or identify the literal seed with its scheme-theoretic fiber.

The geometric strategy is due to Ben Diamond and the collaborators cited
in solution.md. Prepared for fqlx with OpenAI ChatGPT assistance.
-/

noncomputable section

namespace CycleQ2IncidenceWeightOneCover

open MvPolynomial TopologicalSpace AlgebraicGeometry
open CycleQ2IncidenceNormalForm CycleQ2IncidenceEquations
  CycleQ2IncidenceUniversalChart CycleQ2IncidencePolynomialJacobianBinding
  CycleQ2IncidenceImageLine CycleQ2GeometricIncidenceProj
  CycleQ2IncidenceDehomogenizedChart CycleQ2IncidenceChartSeedFiber

variable {S : Type} [CommRing S] [Algebra ℂ S]

def allCoordinatePatch (y : ParameterIndex → S) (j : Fin 5) : (surface y).Opens :=
  Proj.basicOpen (surfaceGrade y) (surfaceQuotient y (X j))

/-- Every positive-degree homogeneous class is in the ideal generated
by the images of the five original geometric coordinates. -/
theorem irrelevant_le_coordinateIdeal (y : ParameterIndex → S) :
    (HomogeneousIdeal.irrelevant (surfaceGrade y)).toIdeal ≤
      Ideal.span (Set.range (fun j : Fin 5 => surfaceQuotient y (X j))) := by
  apply (HomogeneousIdeal.toIdeal_irrelevant_le _).mpr
  intro n hn q hq
  obtain ⟨p, hp, rfl⟩ := hq
  have hpI : p ∈ MvPolynomial.idealOfVars (Fin 5) S := by
    have hpow : p ∈ MvPolynomial.idealOfVars (Fin 5) S ^ 1 := by
      apply (MvPolynomial.mem_pow_idealOfVars_iff' 1 p).mpr
      intro e he
      have he0 : e = 0 := (Finsupp.degree_eq_zero_iff e).mp (by omega)
      subst e
      by_contra hc
      have hz : 0 = n := by simpa only [map_zero] using hp hc
      omega
    simpa only [pow_one] using hpow
  have hmap : MvPolynomial.idealOfVars (Fin 5) S ≤
      (Ideal.span (Set.range (fun j : Fin 5 => surfaceQuotient y (X j)))).comap
        (surfaceQuotient y) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact Ideal.subset_span ⟨j, rfl⟩
  exact hmap hpI

theorem allCoordinatePatches_cover (y : ParameterIndex → S) :
    (⨆ j : Fin 5, allCoordinatePatch y j) = ⊤ :=
  Proj.iSup_basicOpen_eq_top (surfaceGrade y) _ (irrelevant_le_coordinateIdeal y)

theorem exists_coordinate_not_mem (y : ParameterIndex → S) (q : surface y) :
    ∃ j : Fin 5, surfaceQuotient y (X j) ∉ q.asHomogeneousIdeal.toIdeal := by
  have hq : q ∈ ⨆ j : Fin 5, allCoordinatePatch y j := by
    rw [allCoordinatePatches_cover]
    trivial
  exact Opens.mem_iSup.mp hq

/-- The actual weight-one coordinate opens cover the original literal
seed surface. No comparison with an abstract replacement surface is used. -/
theorem seed_weightOne_cover :
    (⨆ i : Fin 4, familyCoordinatePatch (seedPoint (57 : ℂ) Complex.I) i) = ⊤ := by
  apply top_le_iff.mp
  intro q _
  obtain ⟨j, hj⟩ := exists_coordinate_not_mem (seedPoint (57 : ℂ) Complex.I) q
  letI : q.asHomogeneousIdeal.toIdeal.IsPrime := q.isPrime
  let P : Ideal (Poly ℂ) :=
    Ideal.comap (surfaceQuotient (seedPoint (57 : ℂ) Complex.I)) q.asHomogeneousIdeal.toIdeal
  letI : P.IsPrime := inferInstance
  have hF : smoothF (57 : ℂ) Complex.I ∈ P := by
    change surfaceQuotient (seedPoint (57 : ℂ) Complex.I)
      (smoothF (57 : ℂ) Complex.I) ∈ q.asHomogeneousIdeal.toIdeal
    rw [← literal_pointEquationF]
    have hz : surfaceQuotient (seedPoint (57 : ℂ) Complex.I)
        (pointEquationF (seedPoint (57 : ℂ) Complex.I)) = 0 :=
      surfaceQuotient_equation (seedPoint (57 : ℂ) Complex.I) 0
    rw [hz]
    exact q.asHomogeneousIdeal.toIdeal.zero_mem
  have hH : smoothH Complex.I ∈ P := by
    change surfaceQuotient (seedPoint (57 : ℂ) Complex.I)
      (smoothH Complex.I) ∈ q.asHomogeneousIdeal.toIdeal
    rw [← literal_pointEquationH]
    have hz : surfaceQuotient (seedPoint (57 : ℂ) Complex.I)
        (pointEquationH (seedPoint (57 : ℂ) Complex.I)) = 0 :=
      surfaceQuotient_equation (seedPoint (57 : ℂ) Complex.I) 1
    rw [hz]
    exact q.asHomogeneousIdeal.toIdeal.zero_mem
  have hx : ∃ a : Fin 5, X a ∉ P := ⟨j, hj⟩
  rcases CycleQ2SeedCoordinateCover.seedPrime_coordinate_cover (57 : ℂ) Complex.I
      P hH hF hx with h1 | h2 | h3
  · exact Opens.mem_iSup.mpr ⟨1, h1⟩
  · exact Opens.mem_iSup.mpr ⟨2, h2⟩
  · exact Opens.mem_iSup.mpr ⟨3, h3⟩

end CycleQ2IncidenceWeightOneCover

end

/-!
## Coefficient primes of the actual incidence surface

The original surfaceToBase is defined through Proj.toSpecZero and the
canonical coefficient map into degree zero. This component computes its
map on points: a coefficient belongs to the base prime exactly when its
image in the original PointSurface belongs to the homogeneous prime.

The proof uses the canonical D₊(1) map. It needs no coordinate cover and
no identification of the global projective seed fiber. Consequently, a
point lying over the actual seedMap image contains every coefficient
annihilated by seedMap. This is the precise coefficient condition used
for transporting its polynomial prime to the literal seed.

The geometric strategy is due to Ben Diamond and the collaborators cited
in solution.md. Prepared for fqlx with OpenAI ChatGPT assistance.
-/

noncomputable section

namespace CycleQ2IncidenceFiberCoefficients

open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open CycleQ2IncidenceUniversalChart CycleQ2IncidenceImageLine
  CycleQ2GeometricIncidenceProj CycleQ2IncidenceEtaleParameter
  CycleQ2IncidenceChartFiberScheme

variable {S : Type} [CommRing S] [Algebra ℂ S]

/-- The newer scheme-level basic-open map is the original locally ringed
space map whose prime is calculated in ProjectiveSpectrum.Scheme. The
proof is the same canonical-adjunction comparison used by Mathlib's
Proj.basicOpenIsoSpec; it does not require positive degree. -/
private theorem basicOpenToSpec_toLRSHom (y : ParameterIndex → S)
    (f : PointSurface y) :
    (Proj.basicOpenToSpec (surfaceGrade y) f).toLRSHom =
      ProjectiveSpectrum.Proj.toSpec (surfaceGrade y) f := by
  refine Eq.trans ?_
    (ΓSpec.locallyRingedSpaceAdjunction.homEquiv_apply _ _ _).symm
  dsimp [Proj.basicOpenToSpec, Scheme.Opens.toSpecΓ]
  simp only [Category.assoc, ← Spec.map_comp]
  rfl

/-- Exact coefficient membership for the original relative surface
structure morphism. The coefficient image is the original algebraMap. -/
theorem coefficient_mem_iff (y : ParameterIndex → S) (x : surface y) (a : S) :
    a ∈ (surfaceToBase y x).asIdeal ↔
      algebraMap S (PointSurface y) a ∈ x.asHomogeneousIdeal.toIdeal := by
  let x₁ : (Proj.basicOpen (surfaceGrade y) (1 : PointSurface y)).toScheme :=
    ((Scheme.topIso (surface y)).inv ≫
      (Scheme.isoOfEq (surface y) (Proj.basicOpen_one (surfaceGrade y))).inv) x
  have hx₁ : x₁.1 = x := by
    change ((Scheme.topIso (surface y)).inv ≫
      (Scheme.isoOfEq (surface y) (Proj.basicOpen_one (surfaceGrade y))).inv ≫
        (Proj.basicOpen (surfaceGrade y) (1 : PointSurface y)).ι) x = x
    erw [Scheme.isoOfEq_inv_ι, Scheme.toIso_inv_ι]
    rfl
  change fromZeroRingHom (surfaceGrade y) (Submonoid.powers (1 : PointSurface y))
      (surfaceCoefficient y a) ∈
        ((Proj.basicOpenToSpec (surfaceGrade y) (1 : PointSurface y)).toLRSHom.base
          x₁).asIdeal ↔ _
  rw [basicOpenToSpec_toLRSHom]
  change HomogeneousLocalization.mk
      (⟨0, surfaceCoefficient y a, 1, one_mem _⟩ :
        NumDenSameDeg (surfaceGrade y) (Submonoid.powers (1 : PointSurface y))) ∈
        ((ProjectiveSpectrum.Proj.toSpec (surfaceGrade y) (1 : PointSurface y)).base
          x₁).asIdeal ↔ _
  rw [ProjectiveSpectrum.Proj.mk_mem_toSpec_base_apply]
  simp only [surfaceCoefficient_val]
  change algebraMap S (PointSurface y) a ∈ x₁.1.asHomogeneousIdeal.toIdeal ↔
    algebraMap S (PointSurface y) a ∈ x.asHomogeneousIdeal.toIdeal
  rw [hx₁]

/-- Every coefficient killed by the original seed map belongs to the
homogeneous prime of every actual surface point over that seed point.
The complex point is explicit, so this does not depend on a choice of
the unique point of Spec ℂ or on a global fiber isomorphism. -/
theorem seed_kernel_mem_of_over_seed
    (x : surface incidencePoint) (s : Spec (CommRingCat.of ℂ))
    (hx : surfaceToBase incidencePoint x = seedParameterMorphism s)
    (a : ParameterAlgebra) (ha : seedMap a = 0) :
    algebraMap ParameterAlgebra (PointSurface incidencePoint) a ∈
      x.asHomogeneousIdeal.toIdeal := by
  apply (coefficient_mem_iff incidencePoint x a).mp
  rw [hx]
  change seedMap a ∈ s.asIdeal
  rw [ha]
  exact Ideal.zero_mem _

/-- The same coefficient condition as an inclusion of ideals, with the
canonical original coefficient map on the surface ring. -/
theorem seed_kernel_le_of_over_seed
    (x : surface incidencePoint) (s : Spec (CommRingCat.of ℂ))
    (hx : surfaceToBase incidencePoint x = seedParameterMorphism s) :
    RingHom.ker seedMap ≤
      x.asHomogeneousIdeal.toIdeal.comap
        (algebraMap ParameterAlgebra (PointSurface incidencePoint)) := by
  intro a ha
  exact seed_kernel_mem_of_over_seed x s hx a ha

end CycleQ2IncidenceFiberCoefficients

end

/-!
## Points of the actual seed fiber in a coordinate chart lie in the good open

A point of an actual incidence chart lying over the original seed lifts
to its scheme pullback with Spec complex. The exact affine fiber
isomorphism turns the lift into a prime of the original seed chart.
The seed minor cover and exact minor specialization then put the
original point in one of the actual relative smooth minor opens.

The final theorem assumes membership in a weight-one coordinate open.
Covering the whole scheme-theoretic fiber by those coordinate opens is
a separate component; no smoothness premise is supplied here.

The geometric strategy is due to Ben Diamond and the collaborators cited
in solution.md. Prepared for fqlx with OpenAI ChatGPT assistance.
-/

noncomputable section

namespace CycleQ2IncidenceSeedFiberGoodOpen

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open scoped TensorProduct
open CycleQ2IncidencePolynomialJacobianBinding CycleQ2IncidenceEtaleParameter
  CycleQ2GeometricIncidenceProj CycleQ2IncidenceDehomogenizedChart
  CycleQ2IncidenceChartMinor CycleQ2IncidenceChartSeedFiber
  CycleQ2IncidenceChartFiberScheme CycleQ2IncidenceSeedMinorSpecialization
  CycleQ2IncidenceSeedChartMinorCover CycleQ2IncidenceSmoothSchemeOpens

attribute [local instance] CycleQ2IncidenceSeedFiber.seedAlgebra

local instance incidenceChartCommRing (i : Fin 4) :
    CommRing (DehomogenizedRing incidencePoint i) := inferInstance
local instance seedChartCommRing (i : Fin 4) :
    CommRing (DehomogenizedRing (seedPoint (57 : ℂ) Complex.I) i) := inferInstance

/-- The exact specialization appearing in the scheme projection
preserves each original normalized minor. -/
theorem seedChartSpecialization_normalizedMinor (i : Fin 4) (j k : Fin 5) :
    seedChartSpecialization i (normalizedMinor incidencePoint i j k) =
      normalizedMinor (seedPoint (57 : ℂ) Complex.I) i j k := by
  change seedChartFiberEquiv i
    (1 ⊗ₜ[ParameterAlgebra] normalizedMinor incidencePoint i j k) = _
  exact seedChartFiberEquiv_normalizedMinor i j k

/-- A point in the actual affine chart over the original seed lies in
the explicit union of relative smooth principal opens. -/
theorem affine_mem_goodOpen_of_seed (i : Fin 4)
    (a : Spec (CommRingCat.of (DehomogenizedRing incidencePoint i)))
    (ha : relativeChartToParameters i a = seedParameterMorphism default) :
    affineChartToSurface incidencePoint i a ∈ goodOpen incidencePoint := by
  obtain ⟨z, _, hza⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := seedParameterMorphism) (g := relativeChartToParameters i)
    default a ha.symm
  let p : Spec (CommRingCat.of
      (DehomogenizedRing (seedPoint (57 : ℂ) Complex.I) i)) :=
    (affineChartSeedFiberIso i).hom z
  have hpmap : Spec.map (CommRingCat.ofHom (R := DehomogenizedRing incidencePoint i)
      (S := DehomogenizedRing (seedPoint (57 : ℂ) Complex.I) i) (seedChartSpecialization i)) p = a := by
    have h := congrArg
      (fun f : AffineChartSeedFiber i ⟶
        Spec (CommRingCat.of (DehomogenizedRing incidencePoint i)) => f z)
      (affineChartSeedFiberIso_hom_snd i)
    change Spec.map (CommRingCat.ofHom (R := DehomogenizedRing incidencePoint i)
      (S := DehomogenizedRing (seedPoint (57 : ℂ) Complex.I) i) (seedChartSpecialization i)) p =
      pullback.snd seedParameterMorphism (relativeChartToParameters i) z at h
    exact h.trans hza
  letI : p.asIdeal.IsPrime := p.isPrime
  obtain ⟨j, k, hjk, hp⟩ := seed_prime_normalizedMinor_cover i p.asIdeal
  have haMinor : normalizedMinor incidencePoint i j k ∉ a.asIdeal := by
    have h : normalizedMinor incidencePoint i j k ∉
        (Spec.map (CommRingCat.ofHom (R := DehomogenizedRing incidencePoint i)
      (S := DehomogenizedRing (seedPoint (57 : ℂ) Complex.I) i) (seedChartSpecialization i)) p).asIdeal := by
      rw [Spec.map_apply, PrimeSpectrum.comap_asIdeal]
      simp only [CommRingCat.hom_ofHom, Ideal.mem_comap]
      intro hm
      exact hp ((seedChartSpecialization_normalizedMinor i j k) ▸ hm)
    exact hpmap ▸ h
  have hminor : affineChartToSurface incidencePoint i a ∈
      minorOpen incidencePoint i j k := by
    change a ∈ affineChartToSurface incidencePoint i ⁻¹ᵁ
      minorOpen incidencePoint i j k
    rw [affineChartToSurface_preimage_minorOpen]
    exact haMinor
  have hpair : Function.Injective (![j, k] : Fin 2 → Fin 5) := by
    intro u v huv
    fin_cases u <;> fin_cases v
    · rfl
    · exact (hjk (by simpa using huv)).elim
    · exact (hjk (by simpa using huv.symm)).elim
    · rfl
  exact minorOpen_le_goodOpen incidencePoint i ⟨![j, k], hpair⟩ hminor

/-- Local whole-fiber membership on an actual projective coordinate
open. The separate coordinate-cover argument discharges hx globally. -/
theorem mem_goodOpen_of_seed_of_mem_coordinatePatch
    (x : surface incidencePoint) (i : Fin 4)
    (hs : surfaceToBase incidencePoint x = seedParameterMorphism default)
    (hx : x ∈ familyCoordinatePatch incidencePoint i) :
    x ∈ goodOpen incidencePoint := by
  let u : (familyCoordinatePatch incidencePoint i).toScheme := ⟨x, hx⟩
  let a : Spec (CommRingCat.of (DehomogenizedRing incidencePoint i)) :=
    (familyCoordinateAffineChart incidencePoint i).hom u
  have ha : affineChartToSurface incidencePoint i a = x := by
    have h : (familyCoordinateAffineChart incidencePoint i).inv
        ((familyCoordinateAffineChart incidencePoint i).hom u) = u := by
      change ((familyCoordinateAffineChart incidencePoint i).hom ≫
        (familyCoordinateAffineChart incidencePoint i).inv) u = u
      rw [Iso.hom_inv_id]
      rfl
    change (familyCoordinatePatch incidencePoint i).ι
      ((familyCoordinateAffineChart incidencePoint i).inv
        ((familyCoordinateAffineChart incidencePoint i).hom u)) = x
    rw [h]
    rfl
  have hbase : relativeChartToParameters i a = seedParameterMorphism default := by
    have h := congrArg
      (fun f : Spec (CommRingCat.of (DehomogenizedRing incidencePoint i)) ⟶
        Spec (CommRingCat.of ParameterAlgebra) => f a)
      (affineChartToSurface_overBase incidencePoint i)
    change surfaceToBase incidencePoint (affineChartToSurface incidencePoint i a) =
      relativeChartToParameters i a at h
    rw [ha, hs] at h
    exact h.symm
  have hgood := affine_mem_goodOpen_of_seed i a hbase
  rwa [ha] at hgood

end CycleQ2IncidenceSeedFiberGoodOpen

end

/-!
## The whole actual seed fiber lies in the relative smooth good open

For a point of the original projective incidence surface over the actual
seed base point, its homogeneous prime contains the seed coefficient
kernel. Contraction to the original polynomial ring preserves primality,
contains both original equations, and remains relevant by the five
coordinate cover. The proved prime-specialization argument therefore
places the point in a weight-one coordinate open.

The exact affine seed-fiber comparison and normalized-minor cover then
place every such point in the existing goodOpen. All morphisms, rings,
coordinates, and equations are the original constructions. No geometric
assumption or global projective base-change isomorphism is introduced.

The geometric strategy is due to Ben Diamond and the collaborators cited
in solution.md. Prepared for fqlx with OpenAI ChatGPT assistance.
-/

noncomputable section

namespace CycleQ2IncidenceSeedFiberCover

open AlgebraicGeometry MvPolynomial
open CycleQ2IncidenceNormalForm CycleQ2IncidenceImageLine
  CycleQ2IncidenceEtaleParameter CycleQ2GeometricIncidenceProj
  CycleQ2IncidenceDehomogenizedChart CycleQ2IncidenceChartFiberScheme
  CycleQ2IncidenceFiberCoefficients CycleQ2IncidenceSeedPrimeTransport
  CycleQ2IncidenceWeightOneCover CycleQ2IncidenceSmoothSchemeOpens
  CycleQ2IncidenceSeedFiberGoodOpen

/-- The base point defined by the original seedMap. -/
def seedBasePoint : Spec (CommRingCat.of ParameterAlgebra) :=
  seedParameterMorphism (default : Spec (CommRingCat.of ℂ))

/-- Every point of the actual projective seed fiber belongs to an
original weight-one coordinate open. -/
theorem exists_weightOne_of_over_seed (x : surface incidencePoint)
    (hx : surfaceToBase incidencePoint x = seedBasePoint) :
    ∃ i : Fin 4, x ∈ familyCoordinatePatch incidencePoint i := by
  letI : x.asHomogeneousIdeal.toIdeal.IsPrime := x.isPrime
  let P : Ideal (MvPolynomial (Fin 5) ParameterAlgebra) :=
    Ideal.comap (surfaceQuotient incidencePoint) x.asHomogeneousIdeal.toIdeal
  letI : P.IsPrime := inferInstance
  have hcoeff : ∀ a : ParameterAlgebra, seedMap a = 0 → C a ∈ P := by
    intro a ha
    change algebraMap ParameterAlgebra (PointSurface incidencePoint) a ∈
      x.asHomogeneousIdeal.toIdeal
    exact seed_kernel_mem_of_over_seed x default hx a ha
  have hH : pointEquationH incidencePoint ∈ P := by
    change surfaceQuotient incidencePoint (pointEquationH incidencePoint) ∈
      x.asHomogeneousIdeal.toIdeal
    have hz : surfaceQuotient incidencePoint (pointEquationH incidencePoint) = 0 :=
      surfaceQuotient_equation incidencePoint 1
    rw [hz]
    exact x.asHomogeneousIdeal.toIdeal.zero_mem
  have hF : pointEquationF incidencePoint ∈ P := by
    change surfaceQuotient incidencePoint (pointEquationF incidencePoint) ∈
      x.asHomogeneousIdeal.toIdeal
    have hz : surfaceQuotient incidencePoint (pointEquationF incidencePoint) = 0 :=
      surfaceQuotient_equation incidencePoint 0
    rw [hz]
    exact x.asHomogeneousIdeal.toIdeal.zero_mem
  have hrelevant : ∃ j : Fin 5, (X j : MvPolynomial (Fin 5) ParameterAlgebra) ∉ P := by
    obtain ⟨j, hj⟩ := exists_coordinate_not_mem incidencePoint x
    exact ⟨j, hj⟩
  obtain ⟨i, hi⟩ := seed_fiber_prime_coordinate_cover P hcoeff hH hF hrelevant
  refine ⟨i, ?_⟩
  change surfaceQuotient incidencePoint (X i.castSucc) ∉
    x.asHomogeneousIdeal.toIdeal
  exact hi

/-- The whole actual fiber over seedBasePoint is contained in the union
of the explicit relative smooth minor opens. -/
theorem seedFiber_mem_goodOpen (x : surface incidencePoint)
    (hx : surfaceToBase incidencePoint x = seedBasePoint) :
    x ∈ goodOpen incidencePoint := by
  obtain ⟨i, hi⟩ := exists_weightOne_of_over_seed x hx
  exact mem_goodOpen_of_seed_of_mem_coordinatePatch x i hx hi

end CycleQ2IncidenceSeedFiberCover

end

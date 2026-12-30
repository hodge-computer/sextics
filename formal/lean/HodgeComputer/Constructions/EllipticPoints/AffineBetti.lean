import HodgeComputer.Constructions.EllipticPoints.BettiSupport
import HodgeComputer.Constructions.EllipticPoints.PointHomeomorphism

/-!
# Testing Betti support on a single affine chart

The test only uses singular classes on complex points of principal
localizations. It does not require any comparison assumption.
-/

noncomputable section
namespace EllipticPoints.Projective
open AlgebraicGeometry CategoryTheory Analytic Forms Singular
open EllipticPoints.Affine

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  {e : space A ⟶ X} [IsOpenImmersion e] (he : e ≫ base = specBase ℂ A)

def affinePoints : C(AffPt A,Points) :=
  ⟨lines ∘ Analytic.chart he,lines.continuous.comp (continuous_chart he)⟩

theorem affinePoints_embedding : Topology.IsOpenEmbedding (affinePoints he) :=
  pointsHomeo.symm.isOpenEmbedding.comp (openEmbedding_chart he)

theorem affinePoints_range : Set.range (affinePoints he) = complexOpen e.opensRange := by
  change Set.range (openPoints he ∘ AffPt.point) = _
  rw [Set.range_comp,Set.range_eq_univ.mpr AffPt.point_surjective,Set.image_univ,
    openPoints_range]

theorem affinePoints_comp (φ : A →ₐ[ℂ] B) [IsOpenImmersion (specMap φ)]
    (h : (specMap φ ≫ e) ≫ base = specBase ℂ B) :
    (affinePoints he).comp (AffPt.pre φ) = affinePoints h := by
  apply ContinuousMap.ext
  intro y
  apply congrArg lines
  change Pt.push he (AffPt.pre φ y).point = Pt.push h y.point
  rw [AffPt.point_pre, Pt.push_comp (specOver φ) he h]

theorem affinePoints_zero_iff (r : Betti) :
    pull (affinePoints he) 4 r = 0 ↔ bettiRes e.opensRange r = 0 :=
  zero_iff_on_image _ (affinePoints_embedding he).isEmbedding (affinePoints_range he) 4 r

theorem on_principal (r : Betti) (a : A) :
    pull (AffPt.pre (away ℂ a)) 4 (pull (affinePoints he) 4 r) = 0 ↔
      bettiRes (specMap (away ℂ a) ≫ e).opensRange r = 0 := by
  have h : (specMap (away ℂ a) ≫ e) ≫ base = specBase ℂ (Localization.Away a) := by
    rw [Category.assoc,he,specOver]
  rw [← pull_comp,affinePoints_comp he _ h]
  exact affinePoints_zero_iff h r

/-- An arbitrary class of the topological fourfold vanishes off a divisor
if and only if its restriction dies on a nonempty principal subopen
of the given integral affine chart. -/
theorem betti_principal [IsDomain A] (r : Betti) :
    BettiSupport r ↔ ∃ a : A, a ≠ 0 ∧
      pull (AffPt.pre (away ℂ a)) 4 (pull (affinePoints he) 4 r) = 0 := by
  constructor
  · rintro ⟨D,hD⟩
    obtain ⟨a,ha,hle⟩ := shrink e D.complement D.nonempty
    exact ⟨a,ha,(on_principal he r a).mpr (betti_shrink hle hD)⟩
  · rintro ⟨a,ha,h⟩
    exact betti_of_open (chart_range e ha) ((on_principal he r a).mp h)

end EllipticPoints.Projective

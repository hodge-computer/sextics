import Proposal.PencilMarkedCurveDivisorForms

/-! The actual residue charts cover the projective moving curve, and their
closed embeddings into the surface charts agree with its projective morphism. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
noncomputable section
namespace CycleQ2PencilMarkedCurveResidueCover
open CategoryTheory AlgebraicGeometry MvPolynomial
  CycleQ2IncidencePolynomialJacobianBinding CycleQ2IncidenceDehomogenizedChart
  CycleQ2GeometricIncidenceProj CycleQ2RelativeCurveChart CycleQ2SpecializedProjectiveCurve
  CycleQ2SpecializedCurveCoordinateChart CycleQ2LiteralAbelJacobiSeedLiftPoints
  CycleQ2PencilMarkedCurveDivisorChart CycleQ2PencilMarkedCurveDivisorForms
  CycleQ2PencilMarkedCurveMinorOpens
attribute [local instance] CycleQ2RelativeCurveChartFiber.seedCurveChartCommRing
private abbrev seed := seedPoint (57 : ℂ) Complex.I

private def away {R : Type} [CommRing R] (s : R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away s)))
private instance {R : Type} [CommRing R] (s : R) : IsOpenImmersion (away s) :=
  IsOpenImmersion.of_isLocalization s

variable (t : Fin 3 → ℂ) (i : Fin 4) (p : CycleQ2SegreCech.Chart) (q : Fin 3 ↪ Option (Fin 3))
def surfaceChart := (familyCoordinateAffineChart seed i).inv ≫ (familyCoordinatePatch seed i).ι

private abbrev u := surfaceQuotient seed (X i.castSucc)
private abbrev h := coordinate_mem_grade seed i
private abbrev f := specializedCurveRingMap seed t

private theorem curve_chart : seedChartToCurve t i =
    Spec.map (CommRingCat.ofHom (specializedCoordinateChartEquiv seed t i).toRingHom) ≫
      Proj.awayι (specializedCurveGrade seed t) (f t (u i)) ((f t).2 (h i)) (by decide) := by
  unfold seedChartToCurve specializedCoordinateAffineChart
  rw [Iso.trans_inv,Category.assoc]
  exact congrArg (_ ≫ ·) (Proj.basicOpenIsoSpec_inv_ι _ _ _ _)

private theorem surface_chart : surfaceChart i =
    Spec.map (CommRingCat.ofHom (familyCoordinateChartEquiv seed i).toRingHom) ≫
      Proj.awayι (surfaceGrade seed) (u i) (h i) (by decide) := by
  unfold surfaceChart familyCoordinateAffineChart
  rw [Iso.trans_inv,Category.assoc]
  exact congrArg (_ ≫ ·) (Proj.basicOpenIsoSpec_inv_ι _ _ _ _)

theorem coordinate_square : seedChartToCurve t i ≫ specializedCurveToSurface seed t =
    Spec.map (CommRingCat.ofHom (curveProjection t i)) ≫ surfaceChart i := by
  rw [curve_chart,surface_chart,Category.assoc,specializedCurveToSurface,Proj.awayι_comp_map]
  case hs => exact h i
  rw [←Category.assoc,←Category.assoc,←Spec.map_comp,←Spec.map_comp]
  apply congrArg (· ≫ Proj.awayι (surfaceGrade seed) (u i) (h i) (by decide))
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext (specializedCoordinateChartEquiv_map seed t i)

def curveOpen := away (denominator t i p q) ≫ seedChartToCurve t i
def surfaceOpen := away (den t i p q) ≫ surfaceChart i
instance : IsOpenImmersion (curveOpen t i p q) := by dsimp only [curveOpen,seedChartToCurve]; infer_instance
instance : IsOpenImmersion (surfaceOpen t i p q) := by dsimp only [surfaceOpen,surfaceChart]; infer_instance

theorem chart_square : curveOpen t i p q ≫ specializedCurveToSurface seed t =
    Spec.map (CommRingCat.ofHom (projection t i p q)) ≫ surfaceOpen t i p q := by
  rw [curveOpen, surfaceOpen,Category.assoc,coordinate_square,←Category.assoc,←Category.assoc]
  simp only [away,←Spec.map_comp]
  apply congrArg (· ≫ surfaceChart i)
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext fun r => (curveIso_base t i p q r).symm

private instance : IsOpenImmersion (surfaceChart i) := by dsimp only [surfaceChart]; infer_instance
private instance : IsOpenImmersion (seedChartToCurve t i) := by dsimp only [seedChartToCurve]; infer_instance

private theorem chart_cartesian : IsPullback (Spec.map (CommRingCat.ofHom (curveProjection t i)))
    (seedChartToCurve t i) (surfaceChart i) (specializedCurveToSurface seed t) := by
  apply IsOpenImmersion.isPullback _ _ _ _ (coordinate_square t i)
  change _ ⁻¹ᵁ ((familyCoordinateAffineChart seed i).inv ≫ _).opensRange =
    ((specializedCoordinateAffineChart seed t i).inv ≫ _).opensRange
  rw [Scheme.Hom.opensRange_comp_of_isIso,Scheme.Hom.opensRange_comp_of_isIso,
    Scheme.Opens.opensRange_ι,Scheme.Opens.opensRange_ι]
  exact (specializedCoordinatePatch_eq_preimage seed t i).symm

private theorem localized_cartesian : IsPullback (Spec.map (CommRingCat.ofHom (projection t i p q)))
    (away (denominator t i p q)) (away (den t i p q)) (Spec.map (CommRingCat.ofHom (curveProjection t i))) := by
  apply IsOpenImmersion.isPullback
  · simp only [away,←Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact RingHom.ext fun r => (curveIso_base t i p q r).symm
  · apply TopologicalSpace.Opens.ext
    change (PrimeSpectrum.comap (curveProjection t i)) ⁻¹' Set.range (PrimeSpectrum.comap (algebraMap _ (P t i p q))) =
      Set.range (PrimeSpectrum.comap (algebraMap _ (Ring t i p q)))
    rw [PrimeSpectrum.localization_away_comap_range _ (den t i p q),
      PrimeSpectrum.localization_away_comap_range _ (denominator t i p q)]
    ext z
    change curveProjection t i (den t i p q) ∉ z.asIdeal ↔ denominator t i p q ∉ z.asIdeal
    rw [den_image]

theorem cartesian : IsPullback (Spec.map (CommRingCat.ofHom (projection t i p q)))
    (curveOpen t i p q) (surfaceOpen t i p q) (specializedCurveToSurface seed t) :=
  (localized_cartesian t i p q).paste_vert (chart_cartesian t i)

theorem covers (ht : AlgebraicIndependent ℚ t) (x : specializedCurve seed t) :
    ∃ i p q, x ∈ (curveOpen t i p q).opensRange := by
  obtain ⟨i,z,hx,_⟩ := exists_seedChart_prime t x
  obtain ⟨p,q,h⟩ := cover t i ht z
  have hz : z ∈ Set.range (PrimeSpectrum.comap (algebraMap _ (Ring t i p q))) := by
    rw [PrimeSpectrum.localization_away_comap_range (Ring t i p q) (denominator t i p q)]
    exact h
  obtain ⟨y,hy⟩ := hz
  exact ⟨i,p,q,y,(congrArg (seedChartToCurve t i) hy).trans hx⟩

end CycleQ2PencilMarkedCurveResidueCover
#print axioms CycleQ2PencilMarkedCurveResidueCover.chart_square
#print axioms CycleQ2PencilMarkedCurveResidueCover.covers

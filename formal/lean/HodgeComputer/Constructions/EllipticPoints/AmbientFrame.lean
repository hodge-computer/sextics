import HodgeComputer.Constructions.EllipticPoints.AmbientAffineSpace
import HodgeComputer.Constructions.EllipticPoints.ProjectivePair

/-!
# The ambient open before taking residues

Both sides of the pair are obtained in this same chart by cutting by J
or inverting J. The affine ambient chart itself maps to D₊(a) ∩ D₊(v).
-/

noncomputable section
namespace EllipticPoints.Projective.AmbientSpace.Frame
open AlgebraicGeometry CategoryTheory Forms MvPolynomial HomogeneousLocalization
open Chart.Ambient (Q Z Y A w ρ B wb xb)
attribute [local instance] MvPolynomial.gradedAlgebra

variable (χ : ℂ)

def frame (χ : ℂ) : space Q ⟶ space₅ :=
  point (atOne χ Y Z) ha (by decide) (unit χ Y Z)

theorem frame_eq : frame χ =
    Spec.map (CommRingCat.ofHom (eval χ)) ≫ Proj.awayι polyGrade a ha (by decide) := rfl

def chart (χ : ℂ) : space A ⟶ space₅ :=
  point (atOne χ Chart.Ambient.x w) ha (by decide) (unit χ Chart.Ambient.x w)

theorem atOne_map {T T' : Type} [CommRing T] [CommRing T'] [Algebra ℂ T] [Algebra ℂ T']
    (φ : T →ₐ[ℂ] T') (b : Fin 4 → T) (t : T) :
    φ ∘ atOne χ b t = atOne χ (φ ∘ b) (φ t) := by
  funext i
  fin_cases i <;> simp [atOne]

theorem point_atOne {T T' : Type} [CommRing T] [CommRing T'] [Algebra ℂ T] [Algebra ℂ T']
    (φ : T →ₐ[ℂ] T') (b : Fin 4 → T) (t : T) :
    specMap φ ≫ point (atOne χ b t) ha (by decide) (unit χ b t) =
      point (atOne χ (φ ∘ b) (φ t)) ha (by decide) (unit χ _ _) := by
  have h : IsUnit (aeval (φ ∘ atOne χ b t) a) := by
    rw [atOne_map]
    exact unit _ _ _
  rw [point_map _ _ _ _ _ h]
  congr 1
  exact atOne_map _ _ _ _

theorem chart_eq : chart χ = specMap ρ ≫ frame χ := (point_atOne χ ρ Y Z).symm

variable (hχ : χ^6 = -1)

include hχ in
theorem iso_frame : IsIso (Spec.map (CommRingCat.ofHom (eval χ))) :=
  inferInstanceAs (IsIso (Spec.map (e χ hχ).toCommRingCatIso.hom))

include hχ in
theorem frame_open : IsOpenImmersion (frame χ) := by
  have := iso_frame χ hχ
  rw [frame_eq]
  infer_instance

include hχ in
theorem chart_open : IsOpenImmersion (chart χ) := by
  have := frame_open χ hχ
  rw [chart_eq]
  unfold Chart.Ambient.ρ
  infer_instance

theorem range_eq {Y Z : Scheme} {f g : Y ⟶ Z} [IsOpenImmersion f] [IsOpenImmersion g]
    (h : f = g) : f.opensRange = g.opensRange := by subst g; rfl

theorem frame_range : @Scheme.Hom.opensRange _ _ (frame χ) (frame_open χ hχ) = basic 0 := by
  have := iso_frame χ hχ
  exact (Scheme.Hom.opensRange_comp_of_isIso (Spec.map (CommRingCat.ofHom (eval χ)))
    (Proj.awayι polyGrade a ha (by decide))).trans
    (Proj.opensRange_awayι _ _ _ _)

include hχ in
theorem frame_preimage : frame χ ⁻¹ᵁ basic 5 = PrimeSpectrum.basicOpen Z := by
  let b : P := MvPolynomial.X 5
  have hb : b ∈ polyGrade 1 := isHomogeneous_X _ _
  have he : eval χ (Away.isLocalizationElem ha hb) = algebraMap ℂ Q χ * Z := by
    rw [Away.isLocalizationElem,eval_fraction,pow_one,aeval_X]
    rfl
  change frame χ ⁻¹ᵁ Proj.basicOpen polyGrade b = _
  rw [frame_eq,Scheme.Hom.comp_preimage,
    Proj.awayι_preimage_basicOpen polyGrade ha (by decide) hb (by decide),
    SpecMap_preimage_basicOpen]
  change PrimeSpectrum.basicOpen (eval χ (Away.isLocalizationElem ha hb)) = _
  rw [he]
  exact Explicit.unit_factor ((root_ne hχ).isUnit.map (algebraMap ℂ Q)) _

theorem chart_range : @Scheme.Hom.opensRange _ _ (chart χ) (chart_open χ hχ) =
    basic 0 ⊓ basic 5 := by
  have := frame_open χ hχ
  have h₁ : IsOpenImmersion (specMap ρ) := principal_immersion ℂ _
  have h₂ := chart_open χ hχ
  exact (range_eq (chart_eq χ)).trans ((Explicit.range_cut (frame χ) _
    ((principal_range ℂ Z).trans (frame_preimage χ hχ).symm)).trans
      (congrArg (· ⊓ basic 5) (frame_range χ hχ)))

theorem complement_square :
    specMap Chart.Ambient.restrict ≫ chart χ = specMap (toOpen χ hχ) ≫ inclusion := by
  have hu : IsUnit (aeval (atOne χ xb wb) F) :=
    isUnit_of_mul_isUnit_left ((Chart.invF_eq χ hχ xb Chart.Ambient.fs).symm ▸ isUnit_one)
  rw [chart,point_atOne]
  exact point_eq _ ha (by decide) hF (by decide) (unit χ xb wb) hu

end EllipticPoints.Projective.AmbientSpace.Frame

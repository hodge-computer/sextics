import HodgeComputer.Constructions.EllipticPoints.AmbientRestriction
import HodgeComputer.Constructions.EllipticPoints.DenominatorOpen

/-!
# The chart B is the literal open D₊(F) ∩ D₊(a) ∩ D₊(v)

B ≅ O[1/t] by the universal property. The cohomological restriction
of the global five-form on D₊(F) agrees with the original five-form
on the ring B of the ambient Poincaré residue computation.
-/

noncomputable section
namespace EllipticPoints.Projective.AmbientSpace
open AlgebraicGeometry CategoryTheory Forms MvPolynomial Chart Chart.Ambient HodgeComputer.CechDeRham
attribute [local instance] MvPolynomial.gradedAlgebra

variable (χ : ℂ) (hχ : χ^6 = -1)

def extend : Localization.Away t →ₐ[ℂ] B := awayLift (toOpen χ hχ) t (toOpen_t χ hχ)

theorem extend_comp : (extend χ hχ).comp (away ℂ t) = toOpen χ hχ :=
  awayLift_comp _ _ (toOpen_t χ hχ)

theorem bijective : Function.Bijective (extend χ hχ) := by
  obtain ⟨ψ,hψ⟩ := toOpen_factor χ hχ (away ℂ t) (IsLocalization.Away.algebraMap_isUnit _)
  have le : ψ.comp (extend χ hχ) = AlgHom.id ℂ _ := by
    apply away_ext t
    rw [AlgHom.comp_assoc,extend_comp,hψ,AlgHom.id_comp]
  have re : (extend χ hχ).comp ψ = AlgHom.id ℂ _ := by
    apply toOpen_ext χ hχ
    rw [AlgHom.comp_assoc,hψ,extend_comp,AlgHom.id_comp]
  exact ⟨Function.LeftInverse.injective (g := ψ) (fun x => AlgHom.congr_fun le x),
    Function.RightInverse.surjective (g := ψ) (fun x => AlgHom.congr_fun re x)⟩

def chartIso : Localization.Away t ≃ₐ[ℂ] B :=
  AlgEquiv.ofBijective (extend χ hχ) (bijective χ hχ)

instance : IsIso (specMap (extend χ hχ)) :=
  inferInstanceAs (IsIso (Spec.map (chartIso χ hχ).toRingEquiv.toCommRingCatIso.hom))

theorem factorization :
    specMap (toOpen χ hχ) = specMap (extend χ hχ) ≫ specMap (away ℂ t) := by
  rw [← extend_comp χ hχ,specMap,specMap,specMap,← Spec.map_comp]
  rfl

instance open_map : IsOpenImmersion (specMap (toOpen χ hχ)) := by
  rw [factorization]
  infer_instance

theorem open_range : (specMap (toOpen χ hχ)).opensRange = PrimeSpectrum.basicOpen t := by
  have eq {f g : space B ⟶ space O} [IsOpenImmersion f] [IsOpenImmersion g] (h : f = g) :
      f.opensRange = g.opensRange := by cases h; rfl
  exact (eq (factorization χ hχ)).trans ((Scheme.Hom.opensRange_comp_of_isIso
    (specMap (extend χ hχ)) (specMap (away ℂ t))).trans (principal_range ℂ t))

abbrev basic (i : Index) := Proj.basicOpen polyGrade (MvPolynomial.X i)

theorem preimage (i : Index) :
    inclusion ⁻¹ᵁ basic i = PrimeSpectrum.basicOpen (S i) := by
  rw [inclusion,basic,Proj.awayι_preimage_basicOpen polyGrade hF (by decide)
    (show MvPolynomial.X i ∈ polyGrade 1 from isHomogeneous_X _ _) (by decide)]
  rfl

theorem chart_image :
    (specMap (toOpen χ hχ) ≫ inclusion).opensRange =
      Proj.basicOpen polyGrade F ⊓ (basic 0 ⊓ basic 5) := by
  rw [← image]
  apply Explicit.range_cut
  rw [open_range,t,PrimeSpectrum.basicOpen_mul,Scheme.Hom.preimage_inf,preimage,preimage]
  rfl

theorem toOpen_class :
    (deRhamComplexMap (toOpen χ hχ)).mapH 5 globalClass = ambientClass χ hχ :=
  class_pull _ _ (invF_eq χ hχ xb fs)

def complementClass : H_dR (specBase ℂ O) (cover O) 5 := affineClass ℂ O 5 globalClass

theorem restrict_complement :
    H_dR_pullback (specOver (toOpen χ hχ)) (cover B) (cover O) 5 complementClass =
      affineClass ℂ B 5 (ambientClass χ hχ) := by
  rw [complementClass,affine_natural,toOpen_class]

end EllipticPoints.Projective.AmbientSpace

import HodgeComputer.Constructions.EllipticPoints.BettiCriterion
import HodgeComputer.Constructions.EllipticPoints.AffineTransfer
import HodgeComputer.Constructions.EllipticPoints.ChartCalculation

/-!
# Compatibility of the two routes through comparison

A single natural comparison in degree four yields the affine maps and
the chart restriction used in the local proof. Thus no second comparison
or extra statement about a specific residue has to be supplied.
-/

noncomputable section
namespace EllipticPoints
open HodgeComputer.CechDeRham Singular Forms

namespace Analytic
open AlgebraicGeometry CategoryTheory

def affineToScheme (A : Type) [CommRing A] [Algebra ℂ A] : C(AffPt A,Pt (specBase ℂ A)) :=
  ⟨AffPt.point,continuous_point⟩

theorem pull_affine_injective (A : Type) [CommRing A] [Algebra ℂ A] :
    Function.Injective (pull (affineToScheme A) 4) := by
  let f : C(Pt (specBase ℂ A),AffPt A) := ⟨(specHomeo A).symm,(specHomeo A).symm.continuous⟩
  have he : (affineToScheme A).comp f = ContinuousMap.id _ :=
    ContinuousMap.ext fun x => (specHomeo A).apply_symm_apply x
  intro a b hab
  have hh := congrArg (pull f 4) hab
  rwa [← pull_comp,← pull_comp,he,pull_id,pull_id] at hh

namespace DeRhamComparison

variable (C : DeRhamComparison)

def affineMap (A : Type) [CommRing A] [Algebra ℂ A] (h : Algebra.Smooth ℂ A) :
    (deRhamComplex ℂ A).H 4 →ₗ[ℂ] Singular.H (AffPt A) 4 :=
  (pull (affineToScheme A) 4).comp
    ((affineClass ℂ A 4).trans (C.iso _ (cover A) ((Projective.smooth_spec_iff A).mpr h))).toLinearMap

theorem affineMap_injective (A : Type) [CommRing A] [Algebra ℂ A] (h : Algebra.Smooth ℂ A) :
    Function.Injective (C.affineMap A h) :=
  (pull_affine_injective A).comp ((C.iso _ (cover A) ((Projective.smooth_spec_iff A).mpr h)).injective.comp
    (affineClass ℂ A 4).injective)

theorem affineMap_natural {A B : Type} [CommRing A] [Algebra ℂ A]
    [CommRing B] [Algebra ℂ B] (φ : A →ₐ[ℂ] B) [IsOpenImmersion (specMap φ)]
    (h : Algebra.Smooth ℂ A) (k : Algebra.Smooth ℂ B) (z : (deRhamComplex ℂ A).H 4) :
    pull (AffPt.pre φ) 4 (C.affineMap A h z) =
      C.affineMap B k ((deRhamComplexMap φ).mapH 4 z) := by
  have he : (affineToScheme A).comp (AffPt.pre φ) =
      (Analytic.map (specOver φ)).comp (affineToScheme B) :=
    ContinuousMap.ext (AffPt.point_pre φ)
  let hA := (Projective.smooth_spec_iff A).mpr h
  let hB := (Projective.smooth_spec_iff B).mpr k
  change pull (AffPt.pre φ) 4
    (pull (affineToScheme A) 4 (C.iso _ _ hA (affineClass ℂ A 4 z))) =
    pull (affineToScheme B) 4 (C.iso _ _ hB (affineClass ℂ B 4 _))
  rw [← pull_comp,he,pull_comp,C.natural (specOver φ) _ _ hB hA,affine_natural]

def affine : AffineComparison where
  compare := C.affineMap
  injective := C.affineMap_injective
  natural h a h' z := C.affineMap_natural (away ℂ a) h h' z

end DeRhamComparison
end Analytic

namespace Projective
open Analytic EllipticPoints.Affine

variable (C : DeRhamComparison) (χ : ℂ) (hχ : χ^6 = -1)

theorem betti_chart :
    pull (affinePoints (embedding_over χ hχ)) 4 (bettiResidue C) =
      C.affine.compare U chart_smooth (regularClass χ) := by
  let hu := (smooth_spec_iff U).mpr chart_smooth
  change pull ((openPoints (embedding_over χ hχ)).comp (affineToScheme U)) 4 (toBetti C residue) =
    pull (affineToScheme U) 4 (C.iso _ _ hu (affineClass ℂ U 4 (regularClass χ)))
  rw [pull_comp,pull_betti,C.natural (embedding_over χ hχ) _ _ hu smooth_X,pull_residue]

/-- The printed argument using one smooth affine open and its principal opens. -/
theorem betti_via_chart :
    Solvable ↔ BettiSupport (bettiResidue C) := by
  obtain ⟨ζ,hζ⟩ := root_exists
  exact affine_betti_criterion C.affine ζ hζ _ (betti_chart C ζ hζ)

include hχ in
theorem betti_gives_primitive (hs : BettiSupport (bettiResidue C)) :
    ∃ a : U, a ≠ 0 ∧ ∃ η : deRhamModule ℂ (Localization.Away a) 3,
      deRhamDiff ℂ _ 3 η = deRhamMap (away ℂ a) 4 (form χ) :=
  primitive_of_betti_support C.affine χ hχ _ (betti_chart C χ hχ) hs

end Projective
end EllipticPoints

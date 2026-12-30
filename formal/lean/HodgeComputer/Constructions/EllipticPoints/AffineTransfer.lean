import HodgeComputer.Constructions.EllipticPoints.AffineBetti
import HodgeComputer.Constructions.EllipticPoints.SmoothChart

/-!
# The affine comparison input suffices for the vanishing test

This is the direction of the proof on page 2 that uses the comparison
theorem. Once the restriction of a singular class to the cyclic chart
is specified, only the affine comparison on smooth complex algebras
is needed. Neither surjectivity nor a global comparison is used.
-/

noncomputable section
namespace EllipticPoints
open HodgeComputer.CechDeRham Forms

namespace Analytic

structure AffineComparison where
  compare (A : Type) [CommRing A] [Algebra ℂ A] (h : Algebra.Smooth ℂ A) :
    (deRhamComplex ℂ A).H 4 →ₗ[ℂ] Singular.H (AffPt A) 4
  injective (A : Type) [CommRing A] [Algebra ℂ A] (h : Algebra.Smooth ℂ A) :
    Function.Injective (compare A h)
  natural {A : Type} [CommRing A] [Algebra ℂ A] (h : Algebra.Smooth ℂ A) (a : A)
      (h' : Algebra.Smooth ℂ (Localization.Away a)) (z : (deRhamComplex ℂ A).H 4) :
    Singular.pull (AffPt.pre (away ℂ a)) 4 (compare A h z) =
      compare _ h' ((deRhamComplexMap (away ℂ a)).mapH 4 z)

theorem AffineComparison.vanishes (C : AffineComparison)
    {A : Type} [CommRing A] [Algebra ℂ A] (h : Algebra.Smooth ℂ A) (a : A)
    (h' : Algebra.Smooth ℂ (Localization.Away a)) (z : (deRhamComplex ℂ A).H 4) :
    Singular.pull (AffPt.pre (away ℂ a)) 4 (C.compare A h z) = 0 ↔
    (deRhamComplexMap (away ℂ a)).mapH 4 z = 0 := by
  rw [C.natural h a h',map_eq_zero_iff _ (C.injective _ h')]

end Analytic

namespace Projective
open Analytic Singular EllipticPoints.Affine

variable (C : AffineComparison) (χ : ℂ) (hχ : χ^6 = -1)

/-- The criterion on the chart works for *any* singular class with
the computed restriction. The comparison input is purely affine. -/
theorem affine_betti_criterion (R : Betti)
    (hR : pull (affinePoints (embedding_over χ hχ)) 4 R =
      C.compare U chart_smooth (regularClass χ)) :
    Solvable ↔ BettiSupport R := by
  rw [betti_principal (embedding_over χ hχ),hR,principal_support χ hχ]
  exact exists_congr fun a => and_congr_right fun _ =>
    (C.vanishes chart_smooth a (away_smooth a) _).symm

/-- The reverse implication actually produces a regular primitive
on a nonempty principal affine open. -/
theorem primitive_of_betti_support (R : Betti)
    (hR : pull (affinePoints (embedding_over χ hχ)) 4 R =
      C.compare U chart_smooth (regularClass χ)) (hs : BettiSupport R) :
    ∃ a : U, a ≠ 0 ∧ ∃ η : deRhamModule ℂ (Localization.Away a) 3,
      deRhamDiff ℂ _ 3 η = deRhamMap (away ℂ a) 4 (form χ) := by
  obtain ⟨a,ha,h⟩ := (betti_principal (embedding_over χ hχ) R).mp hs
  rw [hR] at h
  refine ⟨a,ha,?_⟩
  exact (Forms.map_zero_iff (p := 3) (away ℂ a) (form χ) (closed_form χ)).mp
    ((C.vanishes chart_smooth a (away_smooth a) (regularClass χ)).mp h)

end Projective
end EllipticPoints

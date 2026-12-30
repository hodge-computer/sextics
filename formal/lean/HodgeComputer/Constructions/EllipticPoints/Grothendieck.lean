import HodgeComputer.Constructions.EllipticPoints.AnalyticImmersion
import HodgeComputer.Constructions.EllipticPoints.Singular
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# External theorem boundary for comparison in degree four

This is the degree-four, open-immersion fragment of natural algebraic
de Rham comparison. The entire statement is a type of data and proofs.
This development does not declare or assume a global inhabitant.

The reference is A. Grothendieck, On the de Rham cohomology of algebraic
varieties, Theorem 1′. The source uses the Čech model on separated smooth
schemes with finite affine covers. The target uses continuous singular
simplices on complex points in the ordinary topology.
-/

noncomputable section
namespace EllipticPoints.Analytic
open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham

/-- A natural comparison on smooth separated complex schemes with a
finite cover by affine opens. Only restriction to open immersions is used. -/
structure DeRhamComparison where
  iso {X : Scheme} [X.IsSeparated] (s : X ⟶ Scalar)
    (hX : Nonempty (FinAffineCover X)) (hs : AlgebraicGeometry.Smooth s) :
    H_dR s hX 4 ≃ₗ[ℂ] Singular.H (Pt s) 4
  natural {X Y : Scheme} [X.IsSeparated] [Y.IsSeparated]
    {s : X ⟶ Scalar} {t : Y ⟶ Scalar} {i : X ⟶ Y} [IsOpenImmersion i]
    (hi : i ≫ t = s) (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hs : AlgebraicGeometry.Smooth s) (ht : AlgebraicGeometry.Smooth t)
    (z : H_dR t hY 4) :
      Singular.pull (map hi) 4 (iso t hY ht z) = iso s hX hs (H_dR_pullback hi hX hY 4 z)

variable {X Y : Scheme} [X.IsSeparated] [Y.IsSeparated]
    {s : X ⟶ Scalar} {t : Y ⟶ Scalar} {i : X ⟶ Y} [IsOpenImmersion i]

theorem DeRhamComparison.restriction (D : DeRhamComparison)
    (hi : i ≫ t = s) (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hs : AlgebraicGeometry.Smooth s) (ht : AlgebraicGeometry.Smooth t) (z : H_dR t hY 4) :
    Singular.pull (map hi) 4 (D.iso t hY ht z) = 0 ↔ H_dR_pullback hi hX hY 4 z = 0 := by
  rw [D.natural hi hX hY hs ht,map_eq_zero_iff _ (D.iso s hX hs).injective]

end EllipticPoints.Analytic

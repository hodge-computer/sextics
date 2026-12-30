import HodgeComputer.Constructions.EllipticPoints.PolePoint
import HodgeComputer.Constructions.EllipticPoints.ResidueRestriction

/-!
# The global residue commutes with restriction to the chart

Both orders of applying restriction and residue coincide for all ambient
classes. In degree five, the composite to the function field is the
generic residue used in the support test.
-/

noncomputable section
namespace EllipticPoints.Projective.AmbientSpace
open Forms HodgeComputer.CechDeRham Poincare Coniveau
open EllipticPoints.Affine (U toField)
attribute [local instance] MvPolynomial.gradedAlgebra

variable (χ : ℂ) (hχ : χ^6 = -1)

theorem chart_computation (n : ℕ) (z : H O (n+2)) :
    onChart χ hχ (Int.ofNat (n+1))
      (Pole.diagram.global (R := O) (s := base) (V := atlas) (A := Pole.regular) (B := Pole.punctured)
        covered Pole.fromO Pole.resB_fromO n z) =
    Chart.Ambient.patch.residue Chart.Ambient.cut Chart.Ambient.patch_cut n
      ((deRhamComplexMap (toOpen χ hχ)).mapH (Int.ofNat (n+2)) z) := by
  have hf : Local.regular χ hχ (Pole.f Local.selected) =
      (-1 : Chart.Ambient.A) * Chart.Ambient.f := by rw [Local.regular_f,neg_one_mul]
  exact Pole.diagram.affine_natural (R := O) (s := base) (V := atlas) (U := U)
    (A := Pole.regular) (B := Pole.punctured) covered Pole.fromO Pole.resB_fromO
    (embedding_over χ hχ) selectedSlot (in_selected χ hχ)
    Chart.Ambient.patch Chart.Ambient.cut Chart.Ambient.patch_cut
    (Local.regular χ hχ) (Local.punctured χ hχ)
    (Local.square χ hχ) (Local.closed_square χ hχ)
    isUnit_one.neg hf (Local.fromO χ hχ) n z

theorem restriction (n : ℕ)
    (z : H_dR (specBase ℂ O) (cover O) (Int.ofNat (n+2))) :
    onChart χ hχ (Int.ofNat (n+1)) (residueMap n z) =
    Chart.Ambient.patch.residue Chart.Ambient.cut Chart.Ambient.patch_cut n
      ((affineClass ℂ Chart.Ambient.B (Int.ofNat (n+2))).symm
        (H_dR_pullback (specOver (toOpen χ hχ)) (cover Chart.Ambient.B) (cover O) _ z)) := by
  refine (chart_computation χ hχ n ((affineClass ℂ O _).symm z)).trans ?_
  apply congrArg (Chart.Ambient.patch.residue Chart.Ambient.cut Chart.Ambient.patch_cut n)
  apply (affineClass ℂ Chart.Ambient.B _).injective
  rw [← Forms.affine_natural,LinearEquiv.apply_symm_apply]
  exact congrArg (H_dR_pullback (specOver (toOpen χ hχ)) (cover Chart.Ambient.B)
    (cover O) (Int.ofNat (n+2))) ((affineClass ℂ O _).apply_symm_apply z)

theorem resX_chart (z : ComplementH) :
    onChart χ hχ 4 (resX z) = residueOnChart χ hχ z := restriction χ hχ 3 z

theorem resX_generic (z : ComplementH) :
    atGeneric χ hχ 4 (resX z) = genericRes χ hχ z :=
  congrArg ((deRhamComplexMap toField).mapH 4) (resX_chart χ hχ z)

theorem support_iff_generic (z : ComplementH) :
    CartierSupport (resX z) ↔ genericRes χ hχ z = 0 := by
  rw [← resX_generic]
  exact ((kernel χ hχ 3 (resX z)).trans (cartier_iff _)).symm

end EllipticPoints.Projective.AmbientSpace

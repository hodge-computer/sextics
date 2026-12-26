import HodgeComputer.Constructions.EllipticPoints.ProjectiveResidue
import HodgeComputer.Constructions.EllipticPoints.LocalResidueMap

/-!
# Evaluation on the chart a = 1, v = χw

The two algebra maps for the ambient open and its punctured part
identify the local equation with -J. The resulting restriction of
degree-zero homogeneous fractions is the proven open immersion.
-/

noncomputable section
namespace EllipticPoints.Projective.AmbientSpace.Local
open HodgeComputer.CechDeRham Forms Poincare MvPolynomial Chart Chart.Ambient
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "x₄" => Chart.Ambient.x

abbrev selected : Tuple Slot 0 := fun _ => selectedSlot

variable (χ : ℂ) (hχ : χ^6 = -1)

include hχ in
theorem units : IsUnit (aeval (atOne χ x₄ w) (Pole.den selected)) := by
  refine (Pole.unit_den _ _).mpr fun i => ?_
  change IsUnit (atOne χ x₄ w (frameIndex selectedSlot)) ∧
    IsUnit (grad (atOne χ x₄ w) F (normalIndex selectedSlot))
  rw [frame_selected,normal_selected]
  exact ⟨isUnit_one,isUnit_of_mul_isUnit_left ((invGrad_eq χ hχ x₄ wr).symm ▸ isUnit_one)⟩

def regular : Pole.A selected →ₐ[ℂ] A := Pole.lift _ _ (units χ hχ)

theorem regular_x : regular χ hχ ∘ Pole.x selected = atOne χ x₄ w := Pole.lift_x _ _ _

theorem regular_f : regular χ hχ (Pole.f selected) = -f := by
  rw [regular,Pole.f,Pole.lift_eval,F_chart x₄ χ hχ]
  rfl

theorem open_unit : IsUnit ((restrict.comp (regular χ hχ)) (Pole.f selected)) := by
  rw [AlgHom.comp_apply,regular_f,map_neg]
  exact Chart.Ambient.patch.unit.neg

def punctured : Pole.B selected →ₐ[ℂ] B :=
  awayLift _ _ (open_unit χ hχ)

theorem square :
    (punctured χ hχ).comp (Pole.j selected) = restrict.comp (regular χ hχ) :=
  awayLift_comp _ _ _

theorem punctured_x : punctured χ hχ ∘ Pole.xb selected = coordinates χ := by
  have e := congrArg (fun ψ : Pole.A selected →ₐ[ℂ] B => ψ ∘ Pole.x selected) (square χ hχ)
  refine e.trans ?_
  change restrict ∘ regular χ hχ ∘ Pole.x selected = _
  rw [regular_x,Frame.atOne_map]
  rfl

theorem punctured_inv : punctured χ hχ (Pole.invF selected) = -s := by
  have he := congrArg (punctured χ hχ) (Pole.value_invF selected)
  rw [map_mul,eval_map,punctured_x,map_one] at he
  exact left_inv_eq_right_inv ((mul_comm _ _).trans he) (invF_eq χ hχ xb fs)

theorem fromO :
    (punctured χ hχ).comp (Pole.fromO selected) = toOpen χ hχ := by
  apply AlgHom.ext
  intro a
  obtain ⟨n,p,hp,rfl⟩ := exists_part a
  rw [AlgHom.comp_apply,Pole.fromO,pull_part,map_mul,map_pow,eval_map,
    punctured_x,punctured_inv,toOpen_part]

theorem cut_x :
    (Chart.Ambient.cut.comp (regular χ hχ)) ∘ Pole.x selected = chartCoord χ := by
  change Chart.Ambient.cut ∘ regular χ hχ ∘ Pole.x selected = _
  rw [regular_x,Frame.atOne_map,Chart.Ambient.cut_x,Chart.Ambient.cut_w]
  rfl

end EllipticPoints.Projective.AmbientSpace.Local

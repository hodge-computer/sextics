import HodgeComputer.Constructions.EllipticPoints.PoleRestriction

/-!
# Restrict logarithmic coefficients to the fourfold

The evaluation on every tuple uses the normalized frame in the actual
ring of sections. The resulting target complex is definitionally the
Čech–de Rham complex used for the global class.
-/

noncomputable section
namespace EllipticPoints.Projective.Pole
open HodgeComputer.CechDeRham Forms Poincare MvPolynomial

variable {q k : ℕ} (α : Tuple Slot q)

abbrev C := Sec base (atlas.inter α)

theorem member (i : Fin (q+1)) : atlas.inter α ≤ atlas.open_ (α i) :=
  opensInter_le _ α i

def y : Index → C α := frame (frame_le (member α 0))

theorem unit_y : IsUnit (aeval (y α) (den α)) := by
  apply (unit_den _ _).mpr
  intro i
  exact ⟨frame_unit (frame_le (member α 0)) (frame_le (member α i)),
    isUnit_of_mul_isUnit_left (show IsUnit (grad (y α) F (normalIndex (α i)) *
      inverseNormal (frameIndex (α 0)) (normal_le (member α i))) from
        (inverse_normal (frame_le (member α 0)) (normal_le (member α i))).symm ▸ isUnit_one)⟩

def r : A α →ₐ[ℂ] C α := lift _ _ (unit_y α)

theorem r_x : r α ∘ x α = y α := lift_x _ _ _

theorem r_f : r α (f α) = 0 := by
  change lift _ _ (unit_y α) (ρ α F) = 0
  rw [lift_eval,eval_F,y,frame_equation]

theorem r_normal (i : Fin (q+1)) :
    r α (invN α i) = inverseNormal (frameIndex (α 0)) (normal_le (member α i)) := by
  have g := congrArg (r α) (grad_invN α i)
  rw [map_mul,grad_map,r_x,map_one] at g
  exact left_inv_eq_right_inv ((mul_comm _ _).trans g)
    (inverse_normal (frame_le (member α 0)) (normal_le (member α i)))

variable {α} {β : Tuple Slot k} (h : Subtuple α β)

theorem cut_square :
    (secRes base (RingAtlas.inter_le atlas h)).comp (r α) = (r β).comp (resA h) := by
  apply ext_A
  intro i
  let H := RingAtlas.inter_le atlas h
  have hi := H.trans (frame_le (member α 0))
  have hj := frame_le (member β 0)
  have hn : secRes base H (r α (x α i)) = frame hi i := by
    exact congrFun ((congrArg (fun z => secRes base H ∘ z) (r_x α)).trans (frame_res _ H)) i
  rw [AlgHom.comp_apply,AlgHom.comp_apply,hn]
  apply (frame_unit hj hi).mul_right_inj.mp
  rw [frame_mul]
  have he := congrArg (r β) (resA_mul h i)
  rw [map_mul,show r β (x β (frameIndex (α 0))) = frame hj _ from congrFun (r_x β) _,
    show r β (x β i) = frame hj _ from congrFun (r_x β) _] at he
  exact he.symm

abbrev target : RingAtlas Slot := RingAtlas.scheme base atlas

def diagram : AtlasLaw regular punctured target where
  T := T
  r := r
  cut := r_f
  open_square := resB_j
  cut_square := cut_square
  associate h := ⟨_,(scale_unit h).pow 6,resA_f h⟩

def law : ResidueLaw punctured.bicomp target.bicomp := diagram.law

end EllipticPoints.Projective.Pole

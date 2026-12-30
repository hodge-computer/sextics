import HodgeComputer.Constructions.EllipticPoints.PoleCharts

/-!
# Restrictions of the cone rings

Before pulling back, normalize by the first frame coordinate of the
source tuple. Successive normalizations compose strictly. The change
of local equation is the sixth power of the normalizing unit.
-/

noncomputable section
namespace EllipticPoints.Projective.Pole
open HodgeComputer.CechDeRham Forms Poincare MvPolynomial

variable {q k m : ℕ} {α : Tuple Slot q} {β : Tuple Slot k} {γ : Tuple Slot m}
    (h : Subtuple α β) (g : Subtuple β γ)

include h in
theorem larger (i : Fin (q+1)) :
    IsUnit (x β (frameIndex (α i))) ∧ IsUnit (grad (x β) F (normalIndex (α i))) := by
  obtain ⟨l,hl⟩ := h i
  rw [← hl]
  exact unit_pair β l

def scale (h : Subtuple α β) := ((larger h 0).1.exists_right_inv).choose

theorem scale_inv : x β (frameIndex (α 0)) * scale h = 1 :=
  ((larger h 0).1.exists_right_inv).choose_spec

theorem scale_unit : IsUnit (scale h) :=
  isUnit_of_mul_isUnit_right (show IsUnit (x β (frameIndex (α 0)) * scale h) by
    rw [scale_inv]; exact isUnit_one)

theorem unit_scaled : IsUnit (aeval (scale h • x β) (den α)) := by
  apply (unit_den _ _).mpr
  intro i
  rw [Pi.smul_apply,smul_eq_mul,normal_scale]
  exact ⟨(scale_unit h).mul (larger h i).1,((scale_unit h).pow 5).mul (larger h i).2⟩

def resA : A α →ₐ[ℂ] A β := lift _ _ (unit_scaled h)

theorem resA_x : resA h ∘ x α = scale h • x β := lift_x _ _ _

theorem resA_mul (i : Index) :
    x β (frameIndex (α 0)) * resA h (x α i) = x β i := by
  have he : resA h (x α i) = scale h * x β i := congrFun (resA_x h) i
  rw [he,← mul_assoc,scale_inv,one_mul]

theorem resA_f : resA h (f α) = scale h ^ 6 * f β := by
  change resA h (ρ α F) = scale h ^ 6 * ρ β F
  rw [resA,lift_eval,eval_scale homogeneous,aeval_x]

theorem resA_comp : (resA g).comp (resA h) = resA (h.trans g) := by
  apply ext_A
  intro i
  apply (larger (h.trans g) 0).1.mul_right_inj.mp
  rw [resA_mul,AlgHom.comp_apply]
  have e := congrArg (resA g) (resA_mul h i)
  rw [map_mul] at e
  have w := congrArg (x γ (frameIndex (β 0)) * ·) e
  rw [← mul_assoc,resA_mul,resA_mul] at w
  exact w

theorem invert_f : IsUnit ((j β).comp (resA h) (f α)) := by
  rw [AlgHom.comp_apply,resA_f,map_mul]
  exact (((scale_unit h).pow 6).map (j β)).mul (T β).unit

def resB : B α →ₐ[ℂ] B β := awayLift ((j β).comp (resA h)) (f α) (invert_f h)

theorem resB_j : (resB h).comp (j α) = (j β).comp (resA h) :=
  awayLift_comp _ _ _

theorem resB_x : resB h ∘ xb α = j β (scale h) • xb β := by
  funext i
  change resB h (j α (x α i)) = j β (scale h) * j β (x β i)
  rw [← AlgHom.comp_apply,resB_j,AlgHom.comp_apply,← map_mul]
  exact congrArg (j β) (congrFun (resA_x h) i)

theorem resB_comp : (resB g).comp (resB h) = resB (h.trans g) := by
  apply Chart.Ambient.away_ext (f α)
  change ((resB g).comp (resB h)).comp (j α) = (resB _).comp (j α)
  rw [AlgHom.comp_assoc,resB_j,← AlgHom.comp_assoc,resB_j,AlgHom.comp_assoc,resA_comp,resB_j]

def regular : RingAtlas Slot where
  A := A
  res := resA
  comp := resA_comp

def punctured : RingAtlas Slot where
  A := B
  res := resB
  comp := resB_comp

end EllipticPoints.Projective.Pole

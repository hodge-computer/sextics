import HodgeComputer.Constructions.EllipticPoints.PoleCut
import HodgeComputer.Constructions.EllipticPoints.PoleAugment
import HodgeComputer.Constructions.EllipticPoints.ConeLog

/-!
# The actual vertex correction and its coboundary

On every intersection use the inverse partial in the cone ring. The
normalized restrictions carry a correction on a vertex to the correction
with the corresponding partial on that intersection.
-/

noncomputable section
namespace EllipticPoints.Projective.Pole
open HodgeComputer.CechDeRham Poincare MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {q k : ℕ} (α : Tuple Slot q)

def localCorrection (i : Fin (q+1)) : Ω (B α) 4 :=
  correction (xb α) (normalIndex (α i)) (j α (invN α i)) (invF α)

def corrections : punctured.Obj 4 0 := fun β => localCorrection β 0

theorem res_correction {β : Tuple Slot k} (h : Subtuple α β)
    (i : Fin (q+1)) (l : Fin (k+1)) (he : α i = β l) :
    deRhamMap (resB h) _ (localCorrection α i) = localCorrection β l := by
  have ha := congrArg (resB h) (open_invN α i)
  have hu := congrArg (resB h) (value_invF α)
  rw [map_mul,grad_map,resB_x,he,map_one] at ha
  rw [map_mul,eval_map,resB_x,map_one] at hu
  rw [localCorrection,correction_map,resB_x,he]
  exact correction_scale ((scale_unit h).map (j β)) (open_invN β l) ha (value_invF β) hu

theorem overlap_formula (β : Tuple Slot 1) :
    punctured.dv 4 0 corrections β = localCorrection β 1 - localCorrection β 0 := by
  change ∑ i : Fin 2, (-1 : ℤ)^i.val • deRhamMap (resB (drop β i)) 4
    (localCorrection (β ∘ i.succAbove) 0) = _
  rw [Fin.sum_univ_two,res_correction _ _ _ 1 (by rfl),res_correction _ _ _ 0 (by rfl)]
  simp [sub_eq_add_neg]

theorem vertex_formula (β : Tuple Slot 0) :
    (T β).Coeff (r β)
      (doublePole (xb β) (invF β) + d (localCorrection β 0))
      (residueData.vertices β) := by
  refine ⟨vertex (x β) (normalIndex (β 0)) (invN β 0),
    regV (x β) (normalIndex (β 0)) (invN β 0),?_,?_⟩
  · have hl := vertex_log (j β) (grad_invN β 0) (value_invF β)
    rw [f_eq] at hl
    exact hl
  · rw [vertex_map,r_x,r_normal]
    rfl

theorem edge_formula (β : Tuple Slot 1) :
    (T β).Coeff (r β) (punctured.dv 4 0 corrections β) (residueData.edges β) := by
  rw [overlap_formula]
  refine ⟨edge (x β) (normalIndex (β 0)) (normalIndex (β 1)) (invN β 0) (invN β 1),
    regE (x β) (normalIndex (β 0)) (normalIndex (β 1)) (invN β 0) (invN β 1),?_,?_⟩
  · have hl := edge_log (j β) (grad_invN β 0) (grad_invN β 1) (value_invF β)
    rw [f_eq] at hl
    exact hl
  · rw [edge_map,r_x,r_normal,r_normal]
    rfl

theorem vertex_law : diagram.L
    (punctured.onVertices (R := AmbientSpace.O) fromO 5 AmbientSpace.globalForm +
     punctured.dh 4 0 corrections) residueData.vertices := by
  intro β
  change (T β).Coeff (r β)
    (deRhamMap (fromO β) 5 AmbientSpace.globalForm + d (localCorrection β 0))
    (residueData.vertices β)
  rw [show deRhamMap (fromO β) 5 AmbientSpace.globalForm = _ from vertex_global β]
  exact vertex_formula β

theorem edge_law : diagram.L (punctured.dv 4 0 corrections) residueData.edges :=
  fun β => edge_formula β

end EllipticPoints.Projective.Pole

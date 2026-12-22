import Proposal.SheetCalculus

/-! Value of one horizontal sheet after cancelling the direction
Jacobian and eliminating the two coordinate denominators. -/
noncomputable section
namespace SymmetricSexticResidual.SheetCalculus
open K5Field

section
variable {R : Type*} [Field R] [CharZero R]

def leftFactor (S Q U : R) : R := A1_of S Q U 1
def rightFactor (T V : R) : R := B1_of T 1 V

lemma fiber_relation (S Q T U V : R) (he : H_cub S Q T 1 U V = 0) :
    V * leftFactor S Q U + U * rightFactor T V =
    U * V * (leftFactor S Q U + rightFactor T V + 9 * H0_of S Q T) := by
  unfold leftFactor rightFactor A1_of B1_of H0_of
  unfold H_cub at he
  linear_combination -9 * he

def weight (S Q T x y a b U V : R) : R :=
  let s := S-a*T
  let q := Q-b*T
  let u := leftFactor S Q U
  let v := rightFactor T V
  let H := H0_of S Q T
  let C := u+v+9*H
  let X := DX2_of S Q x
  let Y := DY2_of T y
  A_0U a b s q U V * (V*C*Y-v*(X+Y)) +
    A_0V a b s q U V * (u*(X+Y)-U*C*X) +
    H*(A_Y a b s q U V*Y-A_X a b s q U V*X)

private lemma scalar_cancel (u v U V C X Y M J G H A B D E z : R)
    (hr : V*u+U*v=U*V*C) (hu : U ≠ 0) (hv : V ≠ 0)
    (hm : M ≠ 0) (hj : J ≠ 0) (hg : G ≠ 0) (hh : H ≠ 0) :
    (A/U+B/V)/(81*M) * ((V*u/H)*(Y/G*(M/J*z)) + (U*v/H)*(-X/G*(M/J*z))) +
      D/(81*M)*(Y/G*(M/J*z)) + E/(81*M)*(-X/G*(M/J*z)) =
    (A*(V*C*Y-v*(X+Y))+B*(u*(X+Y)-U*C*X)+H*(D*Y-E*X))/(81*H*G*J)*z := by
  have h₁ : V*C*Y-v*(X+Y) = (V*u*Y-U*v*X)/U := by
    rw [eq_div_iff hu]
    linear_combination -Y*hr
  have h₂ : u*(X+Y)-U*C*X = (V*u*Y-U*v*X)/V := by
    rw [eq_div_iff hv]
    linear_combination X*hr
  rw [h₁,h₂]
  field_simp
  ring
end

variable {L : Type*} [Field L] [Algebra K5 L] [FiniteDimensional K5 L]

omit [FiniteDimensional K5 L] in
lemma contract_scale (β : Fin 5 → L) (a b t : L) (i : Fin 4) :
    w_of_1form β (a*t) (b*t) t i = t * w_of_1form β a b 1 i := by
  fin_cases i <;> simp [w_of_1form] <;> ring

theorem sheet_value (a b U V : L)
    (hE : ∀ k : Fin 4, E_fn k SL QL TL a b U V = 0)
    (hU0 : U ≠ 0) (hV0 : V ≠ 0) (hU1 : U ≠ 1) (hV1 : V ≠ 1)
    (hJ : (J_fib SL QL TL a b U V).det ≠ 0)
    (hM : (M_abSQ SL QL TL a b U V).det ≠ 0) (i : Fin 4) :
    w_horiz a b U V i =
    weight SL QL TL xL yL a b U V /
      (81*H0_of SL QL TL*G_of SL QL TL xL yL U V*(J_fib SL QL TL a b U V).det) *
      w_of_1form (fun k => br_fn k SL QL TL xL yL U V) a b 1 i := by
  obtain ⟨_,hg,hs,hq,ht⟩ := (sheet_horiz_data a b U V hE hU0 hV0 hU1 hV1 hJ hM).1
  let β := fun k => br_fn k (SL (L := L)) QL TL xL yL U V
  let G := G_of (SL (L := L)) QL TL xL yL U V
  have hy : (fun k => PhiY_fn k SL QL TL xL yL U V / G) =
      fun k => DY2_of TL yL / G * β k := by
    funext k; dsimp [PhiY_fn,β]; ring
  have hx : (fun k => PhiX_fn k SL QL TL xL yL U V / G) =
      fun k => -DX2_of SL QL xL / G * β k := by
    funext k; dsimp [PhiX_fn,β]; ring
  have ha : A1_of SL QL U V = V * leftFactor SL QL U := by
    unfold leftFactor A1_of; ring
  have hb : B1_of TL U V = U * rightFactor TL V := by
    unfold rightFactor B1_of; ring
  have hh : H0_of (SL (L := L)) QL TL ≠ 0 := by rw [H0_of_L]; exact H0L_ne
  dsimp only [w_horiz]
  rw [hs,hq,ht,w_of_1form_add,w_of_1form_smul,w_of_1form_smul,hy,hx,ha,hb]
  simp only [w_of_1form_smul]
  simp only [contract_scale]
  exact scalar_cancel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fiber_relation SL QL TL U V (hE 0)) hU0 hV0 hM hJ hg hh

end SymmetricSexticResidual.SheetCalculus

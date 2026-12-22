import Proposal.Transport

noncomputable section
namespace Contact
open MvPolynomial HodgeTestbed HodgeComputer HodgeSubmission

def basePoint : Fin 6 → ℂ := ![1,0,1,0,0,0]
def axis : Fin 6 → ℂ := ![0,1,0,0,0,0]

theorem hs : p.s ≠ 0 := by
  apply ne_zero_of_eval_ne_zero basePoint
  norm_num [p,basePoint]

theorem ht : p.t ≠ 0 := by
  apply ne_zero_of_eval_ne_zero (fun _ => 1)
  norm_num [p]

theorem six (D : R) (W : Fin 6 → R) :
    directional (6*D) W = 6 * directional D W := by
  rw [← map_ofNat (C : ℂ →+* R) 6]
  simp [directional,Finset.mul_sum,mul_assoc]

variable (f : Data)

def D : R := 6 * poly p f.D
def W : Fin 6 → R := field (poly p f.X) (poly p f.Y) (poly p f.Z)

theorem field_contraction : directional F (W f) = A * D f := by
  have h := (equations f p (X_ne_zero _) (X_ne_zero _)).1
  obtain ⟨ha,hb,hc⟩ := action_F
  have he : δ*X 1^2*p.t = 4*A := by unfold δ p A; ring
  unfold Equation at h
  unfold W D
  rw [direction]
  apply mul_left_cancel₀ (show (28:R) ≠ 0 by norm_num)
  linear_combination X 1^2*δ*h + 42*poly p f.D*he +
    X 1^2*poly p f.X*ha + X 1^2*poly p f.Y*hb + X 1^2*δ*poly p f.Z*hc

theorem div_zero : divergenceNumerator (D f) (W f) = 0 := by
  have h := (equations f p (X_ne_zero _) (X_ne_zero _)).2
  unfold Cancellation at h
  unfold D W divergenceNumerator
  rw [six,direction,field_div,action_E_plus,action_E]
  apply mul_left_cancel₀ (mul_ne_zero hs ht)
  rw [mul_zero]
  linear_combination
    12*X 1^2*δ*h +
    6*X 1^2*p.t*poly p f.D*action_U f.X +
    6*X 1^2*p.s*poly p f.D*action_V f.Y -
    6*X 1^2*p.t*poly p f.X*action_U f.D -
    6*X 1^2*p.s*poly p f.Y*action_V f.D

theorem coords_scale (t : ℂ) (x : Fin 6 → ℂ) :
    p.map (eval (t • x)) = (p.map (eval x)).scale t := by
  ext <;> simp [Point.map,Point.scale,p] <;> ring

theorem verify : Verify F A 6 1 (D f) (W f) 0 := by
  refine Verify.of_sextic_evaluation (δ := 42) 1 basePoint axis (by decide) rfl ?_ ?_ ?_ ?_ ?_ ?_
  · simp [axis,F]
  · have h : p.map (eval basePoint) = ⟨2,0,0,1,0⟩ := by
      ext <;> simp [Point.map,p,basePoint]
    rw [D,map_mul,poly_map,h,point_eval,f.hp]
    norm_num
  · have h : p.map (lineEval (n := 5) basePoint axis) = ⟨2,0,0,1,0⟩ := by
      ext <;> simp [Point.map,p,basePoint,axis,lineEval]
    rw [D,map_mul,poly_map,h,point_eval,f.hp]
    refine ⟨0,Polynomial.C ((13325807905979498496 : ℂ)⁻¹),?_⟩
    rw [zero_mul,zero_add,map_ofNat]
    have he : (6 : Polynomial ℂ) * ((2220967984329916416 : ℤ) : Polynomial ℂ) =
        Polynomial.C (13325807905979498496 : ℂ) := by norm_num [map_ofNat]
    rw [he,← map_mul,inv_mul_cancel₀ (by norm_num),map_one]
  · intro t x
    refine ⟨?_,?_,?_,?_⟩
    · simp [F]; ring
    · simp [A]; ring
    · simp only [D,map_mul,poly_map,coords_scale,poly_scale _ _ _ _ _ f.hD,map_ofNat]
      ring
    · intro i
      fin_cases i <;> simp [W,field,δ,poly_map,coords_scale,
        poly_scale _ _ _ _ _ f.hX,poly_scale _ _ _ _ _ f.hY,poly_scale _ _ _ _ _ f.hZ] <;> ring
  · intro x
    rw [Nat.cast_one,one_mul,field_contraction]
  · intro x
    rw [div_zero,map_zero]

end Contact

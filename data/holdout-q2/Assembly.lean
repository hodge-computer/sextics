import Proposal.Transport

/-! # The endpoint certificate has denominator degree 42 -/

noncomputable section
namespace Endpoint
open MvPolynomial HodgeTestbed HodgeComputer HodgeSubmission

def base : Fin 6 → ℂ := ![0,1,1,0,0,0]
def axis : Fin 6 → ℂ := ![1,0,0,0,0,0]

theorem hm (k : ℂ) : (coordinates k).m ≠ 0 := by
  apply ne_zero_of_eval_ne_zero base
  simp [coordinates,base]

theorem hn (k : ℂ) (hk : (C k : R)^3 = 1) : (coordinates k).n ≠ 0 := by
  have he : (C k : R) ≠ 0 := by
    intro h
    simp [h] at hk
  exact mul_ne_zero (mul_ne_zero he (X_ne_zero _)) (X_ne_zero _)

theorem direction_four (D : R) (W : Fin 6 → R) :
    directional (4*D) W = 4 * directional D W := by
  rw [← map_ofNat (C : ℂ →+* R) 4]
  simp [directional,Finset.mul_sum,mul_assoc]

variable (f : Data) (k z : ℂ)

def D : R := 4 * poly (coordinates k) f.D
def W : Fin 6 → R := field k z (poly (coordinates k) f.X)
  (poly (coordinates k) f.Y) (poly (coordinates k) f.Z)
def target : R := C z * common * delta k

theorem direction (hk : (C k : R)^3 = 1) :
    2 * directional F (W f k z) = target k z * D f k := by
  have h := (equations f _ (hm k)).1
  obtain ⟨ha,hb,hc⟩ := action_F k hk
  unfold Equation at h
  unfold W target D
  rw [field_direction, ha, hb, hc]
  linear_combination 4*C z*common*delta k*h

theorem div_zero (hk : (C k : R)^3 = 1) :
    divergenceNumerator (D f k) (W f k z) = 0 := by
  have h := (equations f _ (hm k)).2
  unfold Cancellation at h
  unfold D W divergenceNumerator
  rw [direction_four,field_direction,field_div,action_E,action_E]
  apply mul_left_cancel₀ (mul_ne_zero (hm k) (hn k hk))
  rw [mul_zero]
  linear_combination
    8*C z*common*delta k*h +
    4*C z*common*(coordinates k).n*poly (coordinates k) f.D*action_U k f.Y +
    4*C z*common*(coordinates k).m*poly (coordinates k) f.D*action_V k hk f.Z -
    4*C z*common*(coordinates k).n*poly (coordinates k) f.Y*action_U k f.D -
    4*C z*common*(coordinates k).m*poly (coordinates k) f.Z*action_V k hk f.D

theorem coords_scale (t : ℂ) (x : Fin 6 → ℂ) :
    (coordinates k).map (eval (t • x)) = ((coordinates k).map (eval x)).scale (t^2) := by
  ext <;> simp [Coord.map,Coord.scale,coordinates] <;> ring

theorem verify (hk : (C k : R)^3 = 1) : Verify F (target k z) 6 2 (D f k) (W f k z) 0 := by
  refine Verify.of_sextic_evaluation (δ := 42) 0 base axis (by decide) rfl ?_ ?_ ?_ ?_ ?_ ?_
  · simp [axis,F]
  · have h : (coordinates k).map (eval base) = ⟨1,0,0,1,0⟩ := by
      ext <;> simp [Coord.map,coordinates,base]
    rw [D,map_mul,poly_map,h,point_eval,f.hp]
    norm_num
  · have h : (coordinates k).map (lineEval (n := 5) base axis) = ⟨1,0,0,1,0⟩ := by
      ext <;> simp [Coord.map,coordinates,base,axis,lineEval]
    rw [D,map_mul,poly_map,h,point_eval,f.hp]
    refine ⟨0, Polynomial.C ((-2834352 : ℂ)⁻¹), ?_⟩
    rw [zero_mul,zero_add,map_ofNat]
    have he : (4 : Polynomial ℂ) * ((-708588 : ℤ) : Polynomial ℂ) =
        Polynomial.C (-2834352 : ℂ) := by norm_num [map_ofNat]
    rw [he,← map_mul,inv_mul_cancel₀ (by norm_num),map_one]
  · intro t x
    refine ⟨?_,?_,?_,?_⟩
    · simp [F]; ring
    · simp [target,common,delta]; ring
    · simp only [D,map_mul,poly_map,coords_scale,poly_scale _ _ _ _ f.hD,map_ofNat]
      ring
    · intro i
      fin_cases i <;> simp [W,field,common,delta,poly_map,coords_scale,
        poly_scale _ _ _ _ f.hX,poly_scale _ _ _ _ f.hY,poly_scale _ _ _ _ f.hZ] <;> ring
  · intro x
    rw [Nat.cast_ofNat,direction f k z hk]
  · intro x
    rw [div_zero f k z hk,map_zero]

end Endpoint

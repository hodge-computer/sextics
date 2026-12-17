import Proposal.Incidence

/-!
# The homogeneous sextic and the original quartic

Keep y as a coordinate throughout. Use p = ru/y², Q = zv/y² and
q = (z/v)³. The normal r∂r − u∂u preserves p, and its first two
derivatives on the equation determine the residue density.
Prepared with OpenAI Codex and Lean Beam.
-/

noncomputable section
namespace OffPaired.Sextic

variable {K : Type} [Field K]

def equation (x r z u y v : K) :=
  x^6 + x^3*r*u*y*(1/2) + x^2*r*z*u*v*(1/3) + r^6 + r^3*z*y*v*(1/2) +
    z^6 + u^6 + y^6 + v^6

def drift (r z u y v : K) := 3*(2*r^6+r^3*z*y*v/2-2*u^6)
def accel (r z u y v : K) := 9*(4*r^6+r^3*z*y*v/2+4*u^6)

variable [CharZero K] {x r z u y v a q Q p R h f i : K}

theorem root (hy : y ≠ 0) (hz : z ≠ 0) (hv : v ≠ 0)
    (he : equation x r z u y v = 0) :
    Sheets.Root (x/y) ((z/v)^3) (z*v/y^2) (r*u/y^2) (r^3/y^3) := by
  unfold Sheets.Root Plane.base
  have hb : ((z/v)^3+1/(z/v)^3)*(z*v/y^2)^3 = (z^6+v^6)/y^6 := by field_simp
  rw [hb]
  unfold equation at he
  field_simp
  linear_combination 6*r^6*he

theorem drift_eq (hr : r ≠ 0) (hy : y ≠ 0) :
    drift r z u y v = 3*y^6*Sheets.slope (z*v/y^2) (r*u/y^2) (r^3/y^3) / (r^3/y^3) := by
  unfold drift Sheets.slope
  field_simp

theorem rate_eq (hr : r ≠ 0) (hy : y ≠ 0) :
    3*drift r z u y v + accel r z u y v =
      9*y^6*Sheets.rate (z*v/y^2) (r*u/y^2) (r^3/y^3) := by
  unfold drift accel Sheets.rate
  field_simp
  ring

theorem density (hr : r ≠ 0) (hy : y ≠ 0) (hh : drift r z u y v ≠ 0) (x : K) :
    x^3*u^3*(-3*drift r z u y v - accel r z u y v)/(drift r z u y v)^3 =
      -((x/y)^3*(r*u/y^2)^3)/(3*y^6)*Sheets.density (z*v/y^2) (r*u/y^2) (r^3/y^3) := by
  rw [show -3*drift r z u y v - accel r z u y v = -(3*drift r z u y v + accel r z u y v)
    by ring,rate_eq hr hy,drift_eq hr hy,Sheets.density]
  have hs : Sheets.slope (z*v/y^2) (r*u/y^2) (r^3/y^3) ≠ 0 := by
    intro e; rw [drift_eq hr hy,e,mul_zero,zero_div] at hh; exact hh rfl
  field_simp
  ring

omit [CharZero K] in
theorem ratio (c : Chart K ![y,a,v,Q,p]) (hv : v ≠ 0) (hy : y ≠ 0)
    (hQ : Q = z*v/y^2) :
    c.D 2 ((z/v)^3) = -6*(z/v)^3/v := by
  have he : z/v = Q*y^2/v^2 := by rw [hQ]; field_simp
  rw [he]
  simp [Derivation.leibniz_div,Derivation.leibniz_pow,Derivation.leibniz,c.d₀,c.d₂,c.d₃]
  field_simp
  ring

theorem pull (c : Chart K ![y,x,v,z,u]) (hd : c.D 4 (r*u) = h/f)
    (hh : h ≠ 0) (hf : f ≠ 0)
    {b : K} (hb : ∀ w : Chart K ![y,x/y,(z/v)^3,z*v/y^2,r*u/y^2], Diverges w.D b) :
    Diverges c.D (h/f*(-6*(z/v)^3/y^5)*b) := by
  have hy : y ≠ 0 := c.ne 0
  have hv : v ≠ 0 := c.ne 2
  have hz : z ≠ 0 := c.ne 3
  have hq : (z/v)^3 ≠ 0 := pow_ne_zero _ (div_ne_zero hz hv)
  let p := r*u/y^2
  have hp : c.D 4 p = h/f/y^2 := by
    unfold p
    rw [Derivation.leibniz_div,hd]
    simp [Derivation.leibniz_pow,c.d₀]
    field_simp
  rw [show h/f*(-6*(z/v)^3/y^5)*b =
    h/f/y^2*(1/y*(v/y^2*(-6*(z/v)^3/v*b))) by field_simp]
  refine c.replace (z := ![y,x,v,z,p]) 4 hp (by positivity)
    (by intro l hl; fin_cases l <;> first | rfl | exact (hl rfl).elim) ?_
  intro c₁
  refine c₁.replace (z := ![y,x/y,v,z,p]) 1 ?_ (one_div_ne_zero hy)
    (by intro l hl; fin_cases l <;> first | rfl | exact (hl rfl).elim) ?_
  · change c₁.D 1 (x/y) = _
    simp [Derivation.leibniz_div,c₁.d₀,c₁.d₁]
    field_simp
  intro c₂
  refine c₂.replace (z := ![y,x/y,v,z*v/y^2,p]) 3 ?_ (by positivity)
    (by intro l hl; fin_cases l <;> first | rfl | exact (hl rfl).elim) ?_
  · change c₂.D 3 (z*v/y^2) = _
    simp [Derivation.leibniz_div,Derivation.leibniz,Derivation.leibniz_pow,c₂.d₀,c₂.d₂,c₂.d₃]
    field_simp
  intro c₃
  exact c₃.replace (z := ![y,x/y,(z/v)^3,z*v/y^2,p]) 2 (ratio c₃ hv hy rfl)
    (div_ne_zero (mul_ne_zero (by norm_num) hq) hv)
    (by intro l hl; fin_cases l <;> first | rfl | exact (hl rfl).elim) hb

theorem normal (c : Chart K ![y,x,v,z,u]) (hi : i^2 = -1) (he : equation x r z u y v = 0)
    (hr : r ≠ 0) (hf : f ≠ 0) (hh : drift r z u y v ≠ 0)
    (hd : c.D 4 (r*u) = drift r z u y v/f) :
    Diverges c.D (drift r z u y v/f *
      (x^3*u^3*(-3*drift r z u y v - accel r z u y v)/(drift r z u y v)^3)) := by
  have hy : y ≠ 0 := c.ne 0
  have hv : v ≠ 0 := c.ne 2
  have hz : z ≠ 0 := c.ne 3
  have h := root hy hz hv he
  have ht := (pull c hd hh hf (fun w => Sheets.solve w hi h)).rat (1/18)
  push_cast at ht
  rw [density hr hy hh]
  convert ht using 1
  field_simp
  ring


end OffPaired.Sextic

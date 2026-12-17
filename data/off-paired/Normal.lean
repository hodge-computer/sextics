import Proposal.Sextic

/-!
# Returning to the r-normal chart

The field derivation in u is tangent to the sextic. An explicit
u-derivative compensates for replacing the normal r∂r − u∂u by
the coordinate normal ∂r. This is the residue source required for
the polynomial clearing theorem.
Prepared with OpenAI Codex and Lean Beam.
-/

noncomputable section
namespace OffPaired.Sextic

variable {K : Type} [Field K]

def fr (x r z u y v : K) :=
  x^3*u*y/2 + x^2*z*u*v/3 + 6*r^5 + 3*r^2*z*y*v/2

def fu (x r z u y v : K) := x^3*r*y/2 + x^2*r*z*v/3 + 6*u^5
def frr (r z y v : K) := 30*r^4 + 3*r*z*y*v
def driftR (r z y v : K) := 36*r^5 + 9*r^2*z*y*v/2

theorem change_normal (d : Diff K) {A u h f g e w : K} (hf : f ≠ 0) (hh : h ≠ 0)
    (ha : d (A*u) = 4*A) (hd : u*d h + e = h/f*w) (hd' : u*d f + w = f+h/f*g) :
    -A*g/f^3 = h/f*(A*(-3*h-e)/h^3) + d (A*u/(h*f)) := by
  rw [Derivation.leibniz_div,ha,Derivation.leibniz]
  simp only [smul_eq_mul]
  field_simp at hd hd' ⊢
  linear_combination A*f*hd + A*h*hd'

variable [CharZero K] {x r z u y v i : K}

theorem drift_identity (x r z u y v : K) :
    drift r z u y v = r*fr x r z u y v - u*fu x r z u y v := by
  unfold drift fr fu
  ring

theorem tangent (c : Chart K ![y,x,v,z,u])
    (hf : fr x r z u y v ≠ 0) (hr : c.D 4 r = -fu x r z u y v/fr x r z u y v) :
    c.D 4 (r*u) = drift r z u y v / fr x r z u y v := by
  rw [drift_identity]
  simp [Derivation.leibniz,c.d₄,hr]
  field_simp
  ring

theorem drift_tangent (c : Chart K ![y,x,v,z,u]) (r : K) :
    u*c.D 4 (drift r z u y v) + accel r z u y v = c.D 4 (r*u) * driftR r z y v := by
  simp [drift,accel,driftR,Derivation.leibniz,Derivation.leibniz_div,Derivation.leibniz_pow,
    dnum _ 2,dnum _ 3,c.d₀,c.d₂,c.d₃,c.d₄]
  ring

theorem fr_tangent (c : Chart K ![y,x,v,z,u]) (r : K) :
    u*c.D 4 (fr x r z u y v) + driftR r z y v = fr x r z u y v + c.D 4 (r*u)*frr r z y v := by
  simp [fr,driftR,frr,Derivation.leibniz,Derivation.leibniz_div,Derivation.leibniz_pow,
    dnum _ 2,dnum _ 3,dnum _ 6,c.d₀,c.d₁,c.d₂,c.d₃,c.d₄]
  ring

theorem residue (c : Chart K ![y,x,v,z,u]) (hi : i^2 = -1)
    (he : equation x r z u y v = 0) (hr : r ≠ 0)
    (hf : fr x r z u y v ≠ 0) (hh : drift r z u y v ≠ 0)
    (hd : c.D 4 r = -fu x r z u y v/fr x r z u y v) :
    Diverges c.D (-(x^3*u^3)*frr r z y v/(fr x r z u y v)^3) := by
  have h := tangent c hf hd
  have h₁ := drift_tangent c r
  have h₂ := fr_tangent c r
  rw [h] at h₁ h₂
  have ha : c.D 4 (x^3*u^3*u) = 4*(x^3*u^3) := by
    simp [Derivation.leibniz,Derivation.leibniz_pow,c.d₁,c.d₄]
    ring
  rw [change_normal (c.D 4) hf hh ha h₁ h₂]
  exact (normal c hi he hr hf hh h).add (Diverges.single _ _ _)

end OffPaired.Sextic


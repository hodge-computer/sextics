import Proposal.Covariant

/-!
# The quartic of the projected cubic

Translate p by mQ, with km³ = b. Completing the square in Q gives a
quartic in U = p − mQ. The perturbation g ↦ g + ε has tangent 2g on
this quartic. We compute the ordinary and tangent invariants together.
Prepared with OpenAI Codex and Lean Beam.
-/

noncomputable section
namespace OffPaired.Quartic

open Weierstrass

section Polynomial
variable {K : Type} [CommRing K]

def constant (A D k U : K) := A + D*U - k*U^3
def middle (D E k m U : K) := m*D + E*U - 3*k*m*U^2
def leading (E H k m U : K) := m*E - 3*k*m^2*U + H

def t₀ (A D E H k m U : K) := middle D E k m U ^ 2 - 4*leading E H k m U * constant A D k U

def t₁ (A D E H k m U : K) :=
  12*A*k*m^2 - 2*D*E*m - 4*D*H + 12*D*U*k*m^2 + 2*E^2*U -
    6*E*U^2*k*m + 12*H*U^2*k - 12*U^3*k^2*m^2

def t₂ (D E H k m U : K) :=
  6*D*k*m^2 + E^2 - 6*E*U*k*m + 12*H*U*k - 18*U^2*k^2*m^2

def t₃ (E H k m U : K) := 2*k*(-E*m + 2*H - 6*U*k*m^2)

def t₄ (k m : K) := -3*k^2*m^2

def v₁ (E k m U : K) := 2*(E-6*k*m*U)
def v₂ (k m : K) := -6*k*m

/-- Numerator of the derivative of the covariant, divided by three. -/
def numerator (A D E H k m U : K) :=
  4*t₁ A D E H k m U*t₂ D E H k m U*t₀ A D E H k m U -
    (t₁ A D E H k m U)^3 - 8*t₃ E H k m U*(t₀ A D E H k m U)^2

theorem map_num {L : Type} [CommRing L] (f : K →+* L) (A D E H k m U : K) :
    f (numerator A D E H k m U) = numerator (f A) (f D) (f E) (f H) (f k) (f m) (f U) := by
  simp only [numerator,t₀,t₁,t₂,t₃,constant,middle,leading,
    map_add,map_sub,map_neg,map_pow,map_mul,map_ofNat]

theorem num_zero (H k m : K) :
    numerator 1 0 0 H k m 0 = -(12*k*m^2)^3 - 512*k*H^3 := by
  unfold numerator t₀ t₁ t₂ t₃ constant middle leading
  ring

end Polynomial

variable {K : Type} [Field K] [CharZero K] (A D E H k m U : K)

omit [CharZero K] in
theorem inv_quad :
    quad (t₀ A D E H k m U) (t₁ A D E H k m U) (t₂ D E H k m U)
      (t₃ E H k m U) (t₄ k m) = invI A D E H k (k*m^3) := by
  unfold quad t₀ t₁ t₂ t₃ t₄ constant middle leading invI
  ring

theorem inv_cub :
    cub (t₀ A D E H k m U) (t₁ A D E H k m U) (t₂ D E H k m U)
      (t₃ E H k m U) (t₄ k m) = invK A D E H k (k*m^3) := by
  unfold cub t₀ t₁ t₂ t₃ t₄ constant middle leading invK
  ring

omit [CharZero K] in
theorem inv_quadDot :
    quadDot (t₂ D E H k m U) (t₃ E H k m U) (t₄ k m)
      (2*middle D E k m U) (v₁ E k m U) (v₂ k m) = dotI D E H k (k*m^3) := by
  unfold quadDot t₂ t₃ t₄ middle v₁ v₂ dotI
  ring

theorem inv_cubDot :
    cubDot (t₀ A D E H k m U) (t₁ A D E H k m U) (t₂ D E H k m U)
      (t₃ E H k m U) (t₄ k m) (2*middle D E k m U) (v₁ E k m U) (v₂ k m) =
      dotK A D E H k (k*m^3) := by
  unfold cubDot t₀ t₁ t₂ t₃ t₄ constant middle leading v₁ v₂ dotK
  ring

omit [CharZero K] in
theorem tangent (d : Diff K) (hA : d A = 0) (hD : d D = 0) (hE : d E = 0)
    (hH : d H = 0) (hk : d k = 0) (hm : d m = 0) (hU : d U = 1) :
    d (t₀ A D E H k m U) = t₁ A D E H k m U ∧
    d (t₁ A D E H k m U) = 2*t₂ D E H k m U ∧
    d (t₂ D E H k m U) = 3*t₃ E H k m U ∧
    d (t₃ E H k m U) = 4*t₄ k m ∧ d (t₄ k m) = 0 ∧
    d (2*middle D E k m U) = v₁ E k m U ∧ d (v₁ E k m U) = 2*v₂ k m ∧ d (v₂ k m) = 0 := by
  simp [t₀,t₁,t₂,t₃,t₄,v₁,v₂,constant,middle,leading,Derivation.leibniz,Derivation.leibniz_pow,
    dnum _ 2,dnum _ 3,dnum _ 4,dnum _ 6,dnum _ 12,dnum _ 18,hA,hD,hE,hH,hk,hm,hU]
  repeat' first | apply And.intro | apply Or.inl | ring1

theorem projected (d : Diff K) {j b W : K}
    (hA : d A = 0) (hD : d D = 0) (hE : d E = 0) (hH : d H = 0)
    (hk : d k = 0) (hm : d m = 0) (hU : d U = 1) (dj : d j = 0)
    (hb : k*m^3 = b) (hW : W ≠ 0) (hj : j ≠ 0) (hw : W^2 = t₀ A D E H k m U)
    (hn : numerator A D E H k m U ≠ 0) :
    ∃ ξ η z : K, η ≠ 0 ∧ η^2 = cubic (j^2) (invI A D E H k b) (invK A D E H k b) ξ ∧
      d ξ = η/(3*j*W) ∧ linear (j^2) (dotI D E H k b) (dotK A D E H k b) ξ /
        (2*η^2*W) = middle D E k m U / W^3 + d z := by
  obtain ⟨d₀,d₁,d₂,d₃,d₄,h₀,h₁,h₂⟩ := tangent A D E H k m U d hA hD hE hH hk hm hU
  have h := transport d hW hj hw hn dj d₀ d₁ d₂ d₃ d₄ h₀ h₁ h₂
  rw [inv_quad,inv_cub,inv_quadDot,inv_cubDot,hb] at h
  exact h


end OffPaired.Quartic

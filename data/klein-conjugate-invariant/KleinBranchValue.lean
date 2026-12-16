import Proposal.KleinBranch
import Proposal.KleinDiscriminant

/-!
# Evaluating the base forms

Cancel the parameter denominators using x² - u² = 4L², the consequence
of ab = c². This computes the values of the quadratic, cubic and sextic
forms of the branch on the original coordinates.
Prepared with OpenAI Codex.
-/

namespace KleinBranchValue

open KleinBranch

noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def base (x y u v : K) : Fin 4 → K := ![x/14, y/14, u/14, v/14]

def dc (y v w : K) := 2*v^2-y^2+w^2

def pc (x y u v l w : K) :=
  8*x^3-200*x^2*y+540*x*y^2+520*y^3-26*x*u^2+320*x*u*v-1600*x*v^2
    + 180*y*u^2-320*y*u*v-640*y*v^2 + 4*w*(l*(60*x+220*y)-w*(225*x+90*y))

def kc (l w : K) := 7*(3*w+5*l)

def ac (x y u v : K) := 20*y*u+(5*x-2*y)*v

def cc (u v l w : K) := 20*w*u-(19*w+5*l)*v

def bc (x y u v l w : K) :=
  20*w*(x*y+8*u*v)+(20*l+68*w)*y^2-320*(l+w)*v^2-4*kc l w*w^2

def ec (x y u v l w : K) :=
  7*(4*bc x y u v l w^2 + 128*dc y v w*(4*kc l w*v*cc u v l w-ac x y u v^2))

variable {x u l : K} (y v w : K) (hr : x^2 - u^2 = 4*l^2) (hl : l ≠ 0)

include hr in
theorem r_base : r (base x y u v) = 4*l^2/14^2 := by
  simp [r, base]
  linear_combination (1/14^2)*hr

include hr hl

theorem d_base : d (w/l) 8⁻¹ (base x y u v) = dc y v w / (2*14^2) := by
  rw [d, r_base y v hr, dc]
  simp [base]
  field_simp
  ring

theorem p_base : P (w/l) (base x y u v) = pc x y u v l w / 14^3 := by
  rw [P, r_base y v hr, pc]
  simp [base]
  field_simp

theorem b_base : b₂ (w/l) (base x y u v) = bc x y u v l w / (l * 14^2) := by
  rw [b₂, r_base y v hr, bc, κ, kc]
  simp [base]
  field_simp

theorem e_base : E (w/l) 8⁻¹ (base x y u v) = ec x y u v l w / 14^6 := by
  have hk : κ (w/l) = kc l w/l := by
    rw [κ, kc]
    field_simp
  have ha : a₂ (base x y u v) = ac x y u v / 14^2 := by
    simp [a₂, ac, base]
    ring
  have hc : c₁ (w/l) (base x y u v) = cc u v l w / (l * 14) := by
    simp [c₁, cc, base]
    field_simp
  rw [E, ec, ha, hk, hc, r_base y v hr, b_base y v w hr hl, d_base y v w hr hl]
  change 7*(4*l^2/14^2*(bc x y u v l w/(l*14^2))^2 +
    256*(dc y v w/(2*14^2))*(kc l w/l*(4*l^2/14^2)*(v/14)*(cc u v l w/(l*14))
      -(ac x y u v / 14^2)^2)) = _
  field_simp
  ring

end
end KleinBranchValue

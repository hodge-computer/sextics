import Proposal.Physical
import Proposal.Cancel

/-!
Average the vector fields on the two sheets. The resulting directional
equation cancels g from the radial coefficient. This leaves one common
denominator for all six coordinates.
-/

set_option autoImplicit false
noncomputable section
namespace Reflection408
open HodgeComputer ReflectionLift HodgeSubmission

def Works (i j p q : K) : Prop :=
  frameDefect E Y P Q (φ F) i j p q = φ A ∧ E i + 2*i + Y j + P p + p + Q q + q = q

private theorem Works.mean {i j p q i' j' p' q' : K}
    (h : Works i j p q) (h' : Works i' j' p' q') :
    Works ((i+i')/2) ((j+j')/2) ((p+p')/2) ((q+q')/2) := by
  obtain ⟨a, b⟩ := h
  obtain ⟨a', b'⟩ := h'
  have h2 (D : Derivation ℤ K K) : D (2 : K) = 0 := D.map_natCast 2
  unfold frameDefect at a a'
  constructor
  · simp only [frameDefect, Derivation.leibniz_div, smul_eq_mul, map_add, h2]
    linear_combination a / 2 + a' / 2
  · simp only [Derivation.leibniz_div, smul_eq_mul, map_add, h2]
    linear_combination b / 2 + b' / 2

theorem descend (D M J B T : Poly)
    (hd : Homogeneous D 408) (hm : Homogeneous M 414) (hj : Homogeneous J 409)
    (hb : Homogeneous B 408) (ht : Homogeneous T 408) (hne : D ≠ 0)
    (hle : IsRelPrime F D) (i j p q i' j' p' q' : K)
    (h : Works i j p q) (h' : Works i' j' p' q')
    (ei : φ M/(φ g*φ D) = (i+i')/2) (ej : φ J/φ D = (j+j')/2)
    (ep : φ B/φ D = (p+p')/2) (eq : φ T/φ D = (q+q')/2) :
    HasCertificate F HodgeSubmission.q A := by
  have he := h.mean h'
  rw [← ei, ← ej, ← ep, ← eq] at he
  obtain ⟨defect, div⟩ := he
  have hφ : φ D ≠ 0 := (map_ne_zero_iff φ inj).mpr hne
  obtain ⟨I, hi, hi'⟩ := cancel D M J B T hφ hm (by
    rw [frameDefect, div] at defect
    exact defect)
  exact physical D I J B T hd hi hj hb ht hne hle (by rw [← hi']; exact defect)

end Reflection408

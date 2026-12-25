import Proposal.PfChart

/-!
# Evaluating the forty coefficients
Prepared with OpenAI Codex assistance.
-/

set_option autoImplicit false

namespace PfaffianCurrent.Separation.Presentation

open Matrix MvPolynomial
noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S]

def atForm (z a : Form R) : R := a 0*z 0 + a 1*z 1 + a 2*z 2 + a 3*z 3

def atCubic (z : Form R) (a : Fin 20 → R) : R :=
  ∑ i, a i * (z (triples i).1 * z (triples i).2.1 * z (triples i).2.2)

set_option maxHeartbeats 3000000 in
theorem atCubic_mul (z a b c : Form R) :
    atCubic z (cubic a b c) = atForm z a * atForm z b * atForm z c := by
  simp [atCubic, atForm, Fin.sum_univ_succ, cubic, triples]
  ring

def atMixed (z : Form R) (p : Fin 3 → R) (m : Fin 5 → Form R) : R :=
  atForm z (m 0)*p 0^2 + atForm z (m 1)*p 0*p 1 + atForm z (m 2)*p 0*p 2 +
  atForm z (m 3)*p 1^2 + atForm z (m 4)*p 1*p 2

def atForty (z : Form R) (p : Fin 3 → R) (y : Fin 40 → R) : R :=
  atCubic z (fun i => y (i.castAdd 20)) +
  atMixed z p (fun i j => y ((Fin.mk (4*i.val+j.val) (by omega) : Fin 20).natAdd 20))

theorem atOutput (z : Form R) (p : Fin 3 → R) (w : Input R) :
    atForty z p (output w) = atCubic z (purePart w) + atMixed z p (mixed w) := by
  simp only [atForty, output, Fin.append_right, Fin.append_left]
  congr 2
  funext i j
  congr 1
  · exact Fin.ext (by change (4*i.val + j.val)/4 = i.val; omega)
  · exact Fin.ext (by change (4*i.val + j.val)%4 = j.val; omega)

private theorem ev_add (z : Form R) (a b : Fin 20 → R) :
    atCubic z (fun t => a t + b t) = atCubic z a + atCubic z b := by
  simp only [atCubic, add_mul, Finset.sum_add_distrib]
private theorem ev_sub (z : Form R) (a b : Fin 20 → R) :
    atCubic z (fun t => a t - b t) = atCubic z a - atCubic z b := by
  simp only [atCubic, sub_mul, Finset.sum_sub_distrib]
private theorem ev_scale (z : Form R) (k : R) (a : Fin 20 → R) :
    atCubic z (fun t => k * a t) = k * atCubic z a := by
  simp only [atCubic, mul_assoc, Finset.mul_sum]

def det3 (a : Fin 3 → Fin 3 → R) : R :=
  a 0 0 * a 1 1 * a 2 2 + a 0 1 * a 1 2 * a 2 0 +
  a 0 2 * a 1 0 * a 2 1 - a 0 2 * a 1 1 * a 2 0 -
  a 0 1 * a 1 0 * a 2 2 - a 0 0 * a 1 2 * a 2 1

def atN (z : Form R) (w : Input R) (i j : Fin 3) : R := atForm z (n w i j)

theorem det_at (z : Form R) (w : Input R) :
    atCubic z (determinant w) = det3 (atN z w) := by
  unfold determinant
  simp only [ev_sub, ev_add, atCubic_mul]
  rfl

theorem pure_at (z : Form R) (w : Input R) :
    atCubic z (purePart w) =
      w 0 * det3 (atN z w) + z 2*z 3*atN z w 2 2 +
      z 0*z 0*atForm z (r w) - w 41^2*(z 1*z 1*atForm z (r w)) := by
  unfold purePart
  simp only [ev_sub, ev_add, ev_scale, atCubic_mul, det_at]
  simp [atN, atForm, z0, z1, z2, z3]

def square (p : Fin 3 → R) (a : Fin 3 → Fin 3 → R) : R :=
  p 0^2 * a 0 0 + p 0*p 1*(a 0 1 + a 1 0) + p 0*p 2*(a 0 2 + a 2 0) +
  p 1^2 * a 1 1 + p 1*p 2*(a 1 2 + a 2 1) + p 2^2 * a 2 2

set_option maxHeartbeats 1000000 in
theorem mixed_at (z : Form R) (p : Fin 3 → R) (w : Input R) :
    atMixed z p (mixed w) = square p (atN z w) - p 2^2 * atN z w 2 2 -
      4*(p 0^2-w 41^2*p 1^2)*atForm z (r w) := by
  simp [atMixed, mixed, square, atN, atForm]
  ring

theorem eval_presentation (z : Form R) (p : Fin 3 → R) (w : Input R) (d e : R)
    (h₀ : d^2 = z 0^2 - 4*p 0^2) (h₁ : e^2 = z 1^2 - 4*p 1^2) (h₂ : p 2^2 = z 2*z 3) :
    atForty z p (output w) = w 0 * det3 (atN z w) + square p (atN z w) +
      (d + w 41*e) * ((d - w 41*e) * atForm z (r w)) := by
  rw [atOutput, pure_at, mixed_at, h₂]
  linear_combination -atForm z (r w) * h₀ + w 41^2*atForm z (r w) * h₁

end
end PfaffianCurrent.Separation.Presentation

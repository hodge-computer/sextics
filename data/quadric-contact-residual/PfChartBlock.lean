import Proposal.PfChartEvaluation

/-!
# The skew matrix of the paired-exchange family

Scale row and column five by −1/c² to absorb the unit in the Pfaffian.
Keep its inverse explicit so that specialization uses the same formula in
the local ring as in the presentation field.
Prepared with OpenAI Codex assistance.
-/

set_option autoImplicit false

namespace PfaffianCurrent.Separation.Presentation
open Matrix MvPolynomial
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S]

def last (t : R) (p : Fin 3 → R) (m : Fin 3 → Fin 3 → R) : Fin 5 → R :=
  ![-t*m 0 2, -t*m 1 2, -t*m 2 2, -t^2*p 1, t^2*p 0]

def skewBlock (c t : R) (p : Fin 3 → R) (m : Fin 3 → Fin 3 → R) : Six R :=
  let u := last t p m
  skew (Matrix.of ![
    ![0, c*p 2, -(c*p 1), c*m 0 0, c*m 0 1, u 0],
    ![0, 0, c*p 0, c*m 1 0, c*m 1 1, u 1],
    ![0, 0, 0, c*m 2 0, c*m 2 1, u 2],
    ![0, 0, 0, 0, -p 2, u 3],
    ![0, 0, 0, 0, 0, u 4],
    ![0, 0, 0, 0, 0, 0]])

set_option maxHeartbeats 1000000 in
theorem pf_skewBlock (c t : R) (p : Fin 3 → R) (m : Fin 3 → Fin 3 → R) (hc : c*t = 1) :
    pf (skewBlock c t p m) = c * det3 m + square p m := by
  let h := p 2 * (p 0*m 0 2 + p 1*m 1 2 + p 2*m 2 2)
  trans (c*t)*(c*det3 m + h) + (c*t)^2*(square p m - h)
  · simp [pf, Fin.sum_univ_five, cof, pf4, skewBlock, skew, last, h, det3, square]
    ring
  · rw [hc]
    ring

def z : Form (Poly R) := ![X 0^2 + X 3^2, X 1^2 + X 4^2, X 2^2, X 5^2]

def pairs (i : Fin 3) : Poly R := X (i.castAdd 3) * X (i.natAdd 3)

def family (y : Fin 40 → R) : Poly R := atForty z pairs (C ∘ y)

def q (w : Input R) : Poly R :=
  (X 0^2 - X 3^2) + C (w 41)*(X 1^2 - X 4^2)

def Q (w : Input R) : Poly R :=
  ((X 0^2 - X 3^2) - C (w 41)*(X 1^2 - X 4^2)) * atForm z (r (C ∘ w))

def Y (w : Input R) (t : R) : Six (Poly R) :=
  skewBlock (C (w 0)) (C t) pairs (atN z (C ∘ w))

theorem family_eq (w : Input R) (t : R) (hc : w 0*t = 1) :
    pf (Y w t) + q w * Q w = family (output w) := by
  have h0 : ((X 0 : Poly R)^2 - X 3^2)^2 = z 0^2 - 4*pairs 0^2 := by
    change _ = (X 0^2 + X 3^2)^2 - 4*(X 0*X 3)^2
    ring
  have h1 : ((X 1 : Poly R)^2 - X 4^2)^2 = z 1^2 - 4*pairs 1^2 := by
    change _ = (X 1^2 + X 4^2)^2 - 4*(X 1*X 4)^2
    ring
  have h2 : (pairs 2 : Poly R)^2 = z 2*z 3 := mul_pow (X 2) (X 5) 2
  have he : (C (σ := Fin 6)) ∘ output w = output (C ∘ w) := funext (map_output _ w)
  rw [Y, pf_skewBlock _ _ _ _ (by rw [← map_mul, hc, map_one]), family, he,
    eval_presentation _ _ _ _ _ h0 h1 h2]
  rfl

theorem map_z (φ : R →+* S) (i : Fin 4) :
    MvPolynomial.map φ (z i) = z i := by
  fin_cases i <;> simp [z]

theorem map_p (φ : R →+* S) (i : Fin 3) :
    MvPolynomial.map φ (pairs i) = pairs i := by
  simp [pairs]

theorem map_family (φ : R →+* S) (y : Fin 40 → R) :
    MvPolynomial.map φ (family y) = family (φ ∘ y) := by
  simp only [family, atForty, atCubic, atMixed, atForm, map_add, map_sum, map_mul,
    map_pow, map_z, map_p, Function.comp_apply, map_C]

theorem map_q (φ : R →+* S) (w : Input R) :
    MvPolynomial.map φ (q w) = q (φ ∘ w) := by
  simp [q]

theorem map_Q (φ : R →+* S) (w : Input R) :
    MvPolynomial.map φ (Q w) = Q (φ ∘ w) := by
  simp only [Q, map_mul, map_sub, map_pow, map_X, map_C, r, atForm, Function.comp_apply, map_z,
    map_add]

theorem map_N (φ : R →+* S) (w : Input R) (i j : Fin 3) :
    MvPolynomial.map φ (atN z (C ∘ w) i j) = atN z (C ∘ (φ ∘ w)) i j := by
  simp only [atN, atForm, n, map_add, map_mul, map_z, Function.comp_apply, map_C]

set_option maxHeartbeats 1500000 in
theorem map_Y (φ : R →+* S) (w : Input R) (t : R) :
    (Y w t).map (MvPolynomial.map φ) = Y (φ ∘ w) (φ t) := by
  unfold Y skewBlock
  rw [map_skew]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [last, map_p, map_N]

end
end PfaffianCurrent.Separation.Presentation

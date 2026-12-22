import Proposal.SlopeTransfer
import Mathlib.Algebra.DualNumber

/-! The marked point of the slope cubic. Keep the differential of the
directional resultant in numerator form. Only its normal component enters
the correction, even if the resultant itself vanishes. -/

noncomputable section
namespace SymmetricSexticResidual.SheetCalculus
open K5Field

section
variable {R : Type*} [CommRing R]

open TrivSqZeroExt

/-- In an adapted frame the linear Taylor form is the first coordinate.
For a perturbation by that form times a quadric of value m, the restricted
forms are unchanged. Differentiate the remaining pivot factor without
inverting the binary resultant. -/
theorem pivot_variation (p m r : R) :
    (((inl p + inr (p*m) : DualNumber R)^6 * inl r).snd) = 6*m*(p^6*r) := by
  simp [snd_pow, snd_mul]
  ring

/-- The contractions on the affine chart in order S,Q,T,x,y.
The first three and the last are the four independent velocities. -/
def marked (S T x y h : R) (z : Fin 3 → R) : Fin 5 → R :=
  let c := 6*S*x*(2*S*T*x) - 6*T*y*(-2*S*T*y)
  let t := (S*z 2-T*z 0)*x*y
  let j := h+3*x^2*z 0+3*y^2*z 2
  ![c*z 0, c*z 1, c*z 2, 6*T*y*t-j*(2*S*T*x), j*(-2*S*T*y)-6*S*x*t]

/-- Explicit cofactor of H in the difference from the marked value. -/
def excess (S T x y : R) (z : Fin 3 → R) : Fin 5 → R :=
  ![-4*S*T*z 0, -4*S*T*z 1, -4*S*T*z 2, 2*T*x*z 0, 2*S*y*z 2]

/-- z is the numerator of the three directional variations, h = dH(z).
Here m is the sum of the two frozen quadrics at the point. The linear
term of e is 243 dH and the perturbing quadric takes the value -9m.
No cancellation of H, of ρ, or of an integer is used. -/
theorem marked_excess (S T x y H m ρ h b : R) (z : Fin 3 → R)
    (hf : H + 3*S*x^2 + 3*T*y^2 = 0)
    (hz : 243*h = 6*(-9*m)*ρ) (hb : 729*b = 12*S*T*m)
    (i : Fin 5) :
    243*(marked S T x y h z i - 27*b*(![0,0,0,x,y] : Fin 5 → R) i*ρ) =
      243*H*excess S T x y z i := by
  fin_cases i <;> simp [marked,excess]
  · linear_combination 972*S*T*z 0*hf
  · linear_combination 972*S*T*z 1*hf
  · linear_combination 972*S*T*z 2*hf
  · linear_combination -486*T*x*z 0*hf - 2*S*T*x*hz - 9*x*ρ*hb
  · linear_combination -486*S*y*z 2*hf - 2*S*T*y*hz - 9*y*ρ*hb

open Polynomial

/-- Apply cubic transfer to all five components using one adjugate.
The normal variation hz is written in an adapted frame with pivot p and
restricted binary resultant r. Neither one has to be a unit in this identity. -/
theorem marked_transfer [Nontrivial R] {f : R[X]} (hf : f.Monic) (hd : f.natDegree = 3)
    (ρ : R[X]) (ν : Fin 5 → R[X]) (S T x y H m p r h b l s j : R) (z : Fin 3 → R)
    (hl : l*s = 1) (hj : 243*j = 1) (h1 : l*f.eval 1 = 243*H)
    (hF : H + 3*S*x^2 + 3*T*y^2 = 0) (hb : 729*b = 12*S*T*m)
    (hr : ρ.eval 1 = p^6*r)
    (hz : 243*h = ((inl p + inr (p*(-9*m)) : DualNumber R)^6 * inl r).snd)
    (hv : ∀ i, (ν i).eval 1 = marked S T x y h z i) :
    let N := (slopeMatrix f ρ).det
    ∃ ι : R[X], (ι*ρ) %ₘ f = C N ∧ ∀ i,
      let B := b*(![0,0,0,x,y] : Fin 5 → R) i
      let c := j*excess S T x y z i
      ((ι*ν i) %ₘ f).eval 1 - 27*B*N =
        -243*H*(s * ((ι*slopeDifference f ρ (ν i) B c l) %ₘ f).coeff 2) := by
  rw [pivot_variation,← hr] at hz
  obtain ⟨ι,hi⟩ := slope_adjugate hf hd ρ
  refine ⟨ι,hi,fun i => ?_⟩
  apply slope_cancellation hf hd _ _ _ _ _ _ _ _ _ hl h1 hi
  rw [hv]
  have e := marked_excess S T x y H m (ρ.eval 1) h b z hF hz hb i
  linear_combination j*e - (marked S T x y h z i -
    27*b*(![0,0,0,x,y] : Fin 5 → R) i*ρ.eval 1)*hj

end

variable {L : Type*} [Field L] [Algebra K5 L]

/-- Compatibility with the contraction used in the moving-line trace. -/
theorem marked_eq_sheet (z : Fin 3 → L) :
    let h := dH0_fn 0 SL QL TL*z 0 + dH0_fn 1 SL QL TL*z 1 + dH0_fn 2 SL QL TL*z 2
    let v := marked SL TL xL yL h z
    w_of_1form (fun i => br_fn i SL QL TL xL yL 1 1) (z 0) (z 1) (z 2) =
      ![v 0,v 1,v 2,v 4] := by
  funext i
  fin_cases i <;>
    simp [w_of_1form,br_fn,dF5_fn,marked,LX_of,LY_of,u3_of,v3_of,
      dLX_fn,dLY_fn,u_of,v_of, -mul_eq_mul_right_iff] <;> ring

end SymmetricSexticResidual.SheetCalculus

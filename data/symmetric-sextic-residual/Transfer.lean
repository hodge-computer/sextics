import Proposal.SheetValue

/-! Local determinant calculation for the second residue transfer. -/

noncomputable section
namespace SymmetricSexticResidual.SheetCalculus
open Matrix
variable {R : Type*} [Field R]

/-- Coefficients in ascending powers of t of the ten monomials of
degree two in (S+at,Q+bt,T+t,1), indexed as in numM. -/
def quadLine (i : Fin 10) (S Q T a b : R) : Fin 3 → R :=
  let v := ![S,Q,T,1]
  let h := ![a,b,1,0]
  let j : Fin 4 := (![0,0,1,0,0,1,1,2,2,3] : Fin 10 → Fin 4) i
  let k : Fin 4 := (![0,1,1,2,3,2,3,2,3,3] : Fin 10 → Fin 4) i
  ![v j*v k, v j*h k+h j*v k, h j*h k]

def minor3 (p q z : Fin 3 → R) : R :=
  (!![p 0,q 0,z 0; p 1,q 1,z 1; p 2,q 2,z 2] : Matrix (Fin 3) (Fin 3) R).det

def dirA (S Q T a b U V : R) := fun j : Fin 3 => dE_da j.succ S Q T a b U V
def dirB (S Q T a b U V : R) := fun j : Fin 3 => dE_db j.succ S Q T a b U V

private def translateQuad (t : R) (v : Fin 3 → R) : Fin 3 → R :=
  ![v 0+v 1*t+v 2*t^2, v 1+2*v 2*t,v 2]

private lemma minor_shift (p q z : Fin 3 → R) (t : R) :
    minor3 (translateQuad t p) (translateQuad t q) (translateQuad t z) = minor3 p q z := by
  simp [minor3,Matrix.det_fin_three,translateQuad]
  ring

/-- Numerator of the implicit variation at the moving line. -/
theorem sheet_numerator [CharZero R] (i : Fin 10) (S Q T a b U V : R) :
    minor3 (dirA S Q T a b U V) (dirB S Q T a b U V) (quadLine i S Q T a b) =
      -16 * numM i a b (S-a*T) (Q-b*T) U V := by
  let s := S-a*T
  let q := Q-b*T
  let p₁ := ![q1_a0 s q U V, q1_a1 a b s q U V, q1_a2 a b U V]
  let p₂ := ![q2_b0 s q U V, q2_b1 a b s q U V, q2_b2 a b U V]
  have ha : dirA S Q T a b U V = translateQuad T p₁ := by
    funext j; fin_cases j <;>
      simp [dirA,translateQuad,dE_da,p₁,s,q,q1_a0,q1_a1,q1_a2,dH_dS] <;> ring
  have hb : dirB S Q T a b U V = translateQuad T p₂ := by
    funext j; fin_cases j <;>
      simp [dirB,translateQuad,dE_db,p₂,s,q,q2_b0,q2_b1,q2_b2,dH_dQ] <;> ring
  have hm : quadLine i S Q T a b = translateQuad T (quadLine i s q 0 a b) := by
    funext j; fin_cases i <;> fin_cases j <;> simp [quadLine,s,q,translateQuad] <;> ring
  rw [ha,hb,hm,minor_shift]
  change _ = -16 * numM i a b s q U V
  fin_cases i <;> simp [minor3,det_fin_three,p₁,p₂,numM,quadLine] <;> ring

/-- Derivative column along the parameter curve, multiplied by the
V-pivot. This formulation avoids any assumption on that pivot. -/
def along (S Q T a b U V : R) (j : Fin 3) : R :=
  dE_dV 0 S Q T a b U V * dE_dU j.succ S Q T a b U V -
  dE_dU 0 S Q T a b U V * dE_dV j.succ S Q T a b U V

private lemma expand (M : Matrix (Fin 4) (Fin 4) R) (h₀ : M 0 0 = 0) (h₁ : M 0 1 = 0) :
    minor3 (fun i => M i.succ 0) (fun i => M i.succ 1)
      (fun i => M 0 3 * M i.succ 2 - M 0 2 * M i.succ 3) = -M.det := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four,h₀,h₁,mul_zero,mul_zero,zero_mul,zero_mul,
    zero_add,zero_add]
  change _ = -((-1:R)^2*M 0 2*minor3 (fun i => M i.succ 0) (fun i => M i.succ 1)
    (fun i => M i.succ 3) + (-1:R)^3*M 0 3*minor3 (fun i => M i.succ 0)
    (fun i => M i.succ 1) (fun i => M i.succ 2))
  simp [minor3,det_fin_three]
  ring

theorem sheet_denominator (S Q T a b U V : R) :
    minor3 (dirA S Q T a b U V) (dirB S Q T a b U V) (along S Q T a b U V) =
      -(J_fib S Q T a b U V).det :=
  expand (J_fib S Q T a b U V) rfl rfl

/-- The coefficient in the second residue transfer, on each of the ten
basis quadrics. The V-pivot is already absorbed into the along column. -/
theorem sheet_ratio [CharZero R] (i : Fin 10) (S Q T a b U V : R) :
    (729/16 : R) *
      (minor3 (dirA S Q T a b U V) (dirB S Q T a b U V) (quadLine i S Q T a b) /
       minor3 (dirA S Q T a b U V) (dirB S Q T a b U V) (along S Q T a b U V)) / 243^2 =
    numM i a b (S-a*T) (Q-b*T) U V / (81 * (J_fib S Q T a b U V).det) := by
  rw [sheet_numerator,sheet_denominator]
  simp only [div_eq_mul_inv, _root_.mul_inv_rev,inv_neg]
  ring

/-- Restrict the weight to G=0. Multiplication by U-1 avoids a
division at the exceptional section through (1,1). -/
theorem slope_weight (A B H X Y U V mU mV mY mX : R)
    (hg : (U-1)*X+(V-1)*Y = 0) (he : V*A+U*B = U*V*(A+B+9*H)) :
    (U-1)*(mU*(V*(A+B+9*H)*Y-B*(X+Y))+mV*(A*(X+Y)-U*(A+B+9*H)*X)+H*(mY*Y-mX*X)) =
      H*Y*((U-1)*mY+(V-1)*mX-9*V*mU-9*U*mV) := by
  linear_combination (-B*mU + (A-U*(A+B+9*H))*mV-H*mX)*hg - Y*(mU+mV)*he

/-- After reduction in the cubic algebra the sum with the derivative
denominator extracts the top coefficient, with no discriminant left. -/
theorem cubic_sum (l a b c u v w : R) (hl : l ≠ 0)
    (hu : u ≠ v) (hv : v ≠ w) (hw : w ≠ u) :
    let p := fun z => a + b*z + c*z^2
    p u / (l*(u-v)*(u-w)) + p v / (l*(v-u)*(v-w)) + p w / (l*(w-u)*(w-v)) = c/l := by
  dsimp only
  rw [show v-u = -(u-v) by ring, show w-u = -(u-w) by ring, show w-v = -(v-w) by ring]
  field_simp [sub_ne_zero.mpr hu, sub_ne_zero.mpr hv, sub_ne_zero.mpr hw.symm]
  ring

/-! At the mixed corners write the binary coefficients as
(t r, t h, q), (t b, t v, t w, d). Vary the quadratic by (x,y,z)
and the cubic by (t i,0,0,0). The following factorization keeps the
order-two zero explicit before any logarithmic derivative is taken. -/

def binaryTop (q₀ q₁ q₂ c₀ c₁ c₂ c₃ : R) : R :=
  let A := q₂^2*c₀-q₀*(q₂*c₂-q₁*c₃)
  let B := q₂^2*c₁-q₂*q₀*c₃-q₁*(q₂*c₂-q₁*c₃)
  q₂*A^2-q₁*A*B+q₀*B^2

private def mixedA (t r h q b w d : R) := q^2*b-t*r*(q*w-h*d)
private def mixedB (t r h q v w d : R) := q^2*v-q*r*d-t*h*(q*w-h*d)

theorem mixed_top (t r h q b v w d : R) :
    let A := mixedA t r h q b w d
    let B := mixedB t r h q v w d
    binaryTop (t*r) (t*h) q (t*b) (t*v) (t*w) d =
      t^2 * (q*A^2-t*h*A*B+t*r*B^2) := by
  dsimp [binaryTop,mixedA,mixedB]
  ring

/-- First variation of the top, divided by t². The auxiliary B
varies to order zero, so its derivative enters with no extra t. -/
def mixedVariation (t r h q b v w d x y z i : R) : R :=
  let A := mixedA t r h q b w d
  let B := mixedB t r h q v w d
  let a := 2*q*z*b+q^2*i-x*(q*w-h*d)-r*(t*z*w-y*d)
  let e := 2*q*z*t*v-z*t*r*d-q*x*d-y*t*(q*w-h*d)-t*h*(t*z*w-y*d)
  z*A^2+2*q*A*a-y*A*B-t*h*a*B-h*A*e+x*B^2+2*r*B*e

theorem mixed_variation (t r h q b v w d x y z i : R) :
    let A := q^2*(t*b)-(t*r)*(q*(t*w)-(t*h)*d)
    let B := q^2*(t*v)-q*(t*r)*d-(t*h)*(q*(t*w)-(t*h)*d)
    let a := 2*q*z*(t*b)+q^2*(t*i)-x*(q*(t*w)-(t*h)*d)-(t*r)*(z*(t*w)-y*d)
    let e := 2*q*z*(t*v)-z*(t*r)*d-q*x*d-y*(q*(t*w)-(t*h)*d)-(t*h)*(z*(t*w)-y*d)
    z*A^2+2*q*A*a-y*A*B-t*h*a*B-t*h*A*e+x*B^2+2*t*r*B*e =
      t^2*mixedVariation t r h q b v w d x y z i := by
  dsimp [mixedVariation,mixedA,mixedB]
  ring

/-- Subtract the variation of the pivot q² in the binary resultant.
The coefficients of x,y,z are the three logarithmic partials. -/
theorem mixed_log [CharZero R] (r h q v w x y z i : R) (hq : q ≠ 0) :
    let α := (-54*w+27*h+v^2-4*v*r/3+r^2/3)/729
    let β := (r-v)/27
    mixedVariation 0 r h q 27 v w (q/3) x y z i / (q^5*27^2) - 2*z/q =
      (α*x+β*y+3*z)/q + 2*i/27 := by
  dsimp [mixedVariation,mixedA,mixedB]
  field_simp
  ring

end SymmetricSexticResidual.SheetCalculus

import Proposal.Slope

/-! Removing the frame factors in the slope norm. These identities hold in
the cubic algebra itself, without choosing roots or assuming reducedness. -/

namespace SymmetricSexticResidual.Slope
section
variable {R : Type*} [CommRing R]

/-- Binary forms in increasing powers of the second variable. -/
@[ext] structure Pair (R : Type*) where
  a : R
  b : R
  c : R
  d : R
  e : R
  f : R
  g : R

namespace Pair

/-- The numerator computed by the quadratic pseudo-remainder in the circuit. -/
def top (p : Pair R) : R :=
  let r := p.c^2*p.d - p.a*(p.c*p.f-p.b*p.g)
  let t := p.c^2*p.e - p.c*p.a*p.g - p.b*(p.c*p.f-p.b*p.g)
  p.c*r^2 - p.b*r*t + p.a*t^2

/-- Sylvester determinant of the quadratic and cubic. -/
def res (p : Pair R) : R :=
  let ⟨a,b,c,d,e,f,g⟩ := p
  a^3*g^2 - a^2*b*f*g - 2*a^2*c*e*g + a^2*c*f^2 + a*b^2*e*g +
  3*a*b*c*d*g - a*b*c*e*f - 2*a*c^2*d*f + a*c^2*e^2 - b^3*d*g +
  b^2*c*d*f - b*c^2*d*e + c^3*d^2

theorem top_eq (p : Pair R) : p.top = p.c^2 * p.res := by
  cases p; simp only [top,res]; ring

def scale (x : R) (p : Pair R) : Pair R :=
  ⟨p.a*x^2,p.b*x,p.c,p.d*x^3,p.e*x^2,p.f*x,p.g⟩

def shear (x : R) (p : Pair R) : Pair R :=
  ⟨p.a+p.b*x+p.c*x^2,p.b+2*p.c*x,p.c,p.d+p.e*x+p.f*x^2+p.g*x^3,
    p.e+2*p.f*x+3*p.g*x^2,p.f+3*p.g*x,p.g⟩

theorem res_scale (p : Pair R) (x : R) : (p.scale x).res = x^6 * p.res := by
  cases p; simp only [scale,res]; ring

private theorem top_shear (p : Pair R) (x : R) : (p.shear x).top = p.top := by
  let q := p.shear x
  let r := fun (p : Pair R) => p.c^2*p.d - p.a*(p.c*p.f-p.b*p.g)
  let t := fun (p : Pair R) => p.c^2*p.e - p.c*p.a*p.g - p.b*(p.c*p.f-p.b*p.g)
  have hr : r q = r p + x*t p := by simp only [r,t,q,shear]; ring
  have ht : t q = t p := by simp only [t,q,shear]; ring
  change q.c*(r q)^2-q.b*r q*t q+q.a*(t q)^2 = p.c*(r p)^2-p.b*r p*t p+p.a*(t p)^2
  rw [hr,ht]
  simp only [q,shear]
  ring

open Polynomial in
theorem res_shear (p : Pair R) (x : R) : (p.shear x).res = p.res := by
  let q : Pair R[X] := ⟨C p.a,C p.b,X,C p.d,C p.e,C p.f,C p.g⟩
  have h := top_shear q (C x)
  rw [top_eq,top_eq] at h
  have h' : (q.shear (C x)).res = q.res := by
    ext i
    change X^2 * (q.shear (C x)).res = X^2*q.res at h
    rw [← coeff_X_pow_mul _ 2 i,h,coeff_X_pow_mul]
  have he := congrArg (evalRingHom p.c) h'
  simpa only [q,shear,res,map_add,map_mul,map_sub,map_pow,map_ofNat,
    coe_evalRingHom,eval_C,eval_X] using he

/-- The two forms reduce to multiples of the same square and cube. -/
theorem content (u a b c d e f g : R) :
    u^2 ∣ (Pair.mk (u*a) (u*b) c (u*d) (u*e) (u*f) g).res := by
  refine ⟨u*a^3*g^2 - u^2*a^2*b*f*g - 2*u*a^2*c*e*g + u^2*a^2*c*f^2 +
    u^2*a*b^2*e*g + 3*u*a*b*c*d*g - u^2*a*b*c*e*f - 2*u*a*c^2*d*f +
    u*a*c^2*e^2 - u^2*b^3*d*g + u^2*b^2*c*d*f - u*b*c^2*d*e + c^3*d^2, ?_⟩
  simp only [res]
  ring

end Pair

/-- After scaling the third direction by v and dividing all three forms by v,
every monomial involving that direction has a coefficient divisible by u.
Restrict to (x,y,z) and (s,t,0). -/
def restrict (u : R) (q : Fin 6 → R) (c : Fin 10 → R) (x y z s t : R) : Pair R :=
  ⟨q 0*x^2+q 1*x*y+q 2*y^2+u*(q 3*x*z+q 4*y*z+q 5*z^2),
   2*q 0*x*s+q 1*(x*t+y*s)+2*q 2*y*t+u*(q 3*s*z+q 4*t*z),
   q 0*s^2+q 1*s*t+q 2*t^2,
   c 0*x^3+c 1*x^2*y+c 2*x*y^2+c 3*y^3+
    u*(c 4*x^2*z+c 5*x*y*z+c 6*y^2*z+c 7*x*z^2+c 8*y*z^2+c 9*z^3),
   3*c 0*x^2*s+c 1*(x^2*t+2*x*y*s)+c 2*(2*x*y*t+y^2*s)+3*c 3*y^2*t+
    u*(2*c 4*x*s*z+c 5*(x*t+y*s)*z+2*c 6*y*t*z+c 7*s*z^2+c 8*t*z^2),
   3*c 0*x*s^2+c 1*(2*x*s*t+y*s^2)+c 2*(x*t^2+2*y*s*t)+3*c 3*y*t^2+
    u*(c 4*s^2*z+c 5*s*t*z+c 6*t^2*z),
   c 0*s^3+c 1*s^2*t+c 2*s*t^2+c 3*t^3⟩

variable (u h f g : R) (q : Fin 6 → R) (c : Fin 10 → R)

-- For A = (-u h,0,f), B = (-g,f,0), A′ = (0,-u h,g), use g A = f A′ + u h B.
private theorem change_frame :
    (restrict u q c (-u*h) 0 f (-g) f).scale g =
    ((restrict u q c 0 (-u*h) g (-g) f).scale f).shear (u*h) := by
  ext <;> simp only [Pair.scale,Pair.shear,restrict] <;> ring

private theorem pivot :
    f^6*u^2 ∣ g^6 * (restrict u q c (-u*h) 0 f (-g) f).res := by
  rw [← Pair.res_scale,change_frame,Pair.res_shear,Pair.res_scale]
  apply mul_dvd_mul_left
  let a := q 2*u*h^2 - q 4*h*u*g + q 5*g^2
  let b := q 1*h*g-2*q 2*h*f-q 3*g^2+q 4*f*g
  let d := -c 3*u^2*h^3+c 6*u^2*h^2*g-c 8*u*h*g^2+c 9*g^3
  let e := -c 2*u*h^2*g+3*c 3*u*h^2*f+c 5*h*u*g^2-2*c 6*h*u*f*g-c 7*g^3+c 8*f*g^2
  let l := -c 1*h*g^2+2*c 2*h*g*f-3*c 3*h*f^2+c 4*g^3-c 5*g^2*f+c 6*f^2*g
  have eq : restrict u q c 0 (-u*h) g (-g) f =
      ⟨u*a,u*b,(restrict u q c 0 (-u*h) g (-g) f).c,u*d,u*e,u*l,
        (restrict u q c 0 (-u*h) g (-g) f).g⟩ := by
    ext <;> simp only [restrict,a,b,d,e,l] <;> ring
  rw [eq]
  apply Pair.content

open Polynomial in
/-- First use g as an indeterminate. The change of frame yields the desired
divisibility after multiplication by g⁶. Coefficient comparison removes
this monomial, after which g can be specialized arbitrarily. -/
theorem restricted_content :
    f^6*u^2 ∣ (restrict u q c (-u*h) 0 f (-g) f).res := by
  let b := (restrict (C u) (fun i => C (q i)) (fun i => C (c i)) (-C u*C h) 0 (C f)
    (-X) (C f)).res
  have hp : C (f^6*u^2) ∣ X^6 * b := by
    rw [map_mul,map_pow,map_pow]
    apply pivot
  have hr : C (f^6*u^2) ∣ b := by
    rw [C_dvd_iff_dvd_coeff] at hp ⊢
    intro i
    rw [← coeff_X_pow_mul _ 6 i]
    apply hp
  have he := map_dvd (evalRingHom g) hr
  simpa only [b,restrict,Pair.res,map_add,map_mul,map_sub,map_pow,map_neg,map_ofNat,map_zero,
    coe_evalRingHom,eval_C,eval_X] using he

open Polynomial in
/-- The same quotient works on both pivot charts. Temporarily replace f by X
so that cancellation of f⁶ is legitimate over any coefficient ring. -/
private theorem common_content :
    ∃ z, (restrict u q c (-u*h) 0 f (-g) f).res = f^6*u^2*z ∧
      (restrict u q c 0 (-u*h) g (-g) f).res = g^6*u^2*z := by
  let a := fun i => C (q i)
  let b := fun i => C (c i)
  obtain ⟨p,hp⟩ := restricted_content (C u) (C h) X (C g) a b
  have hq : (restrict (C u) a b 0 (-C u*C h) (C g) (-C g) X).res = C g^6*C u^2*p := by
    have e : X^6 * (restrict (C u) a b 0 (-C u*C h) (C g) (-C g) X).res =
        X^6 * (C g^6*C u^2*p) := by
      rw [← Pair.res_scale,← Pair.res_shear _ (C u*C h),← change_frame,Pair.res_scale,hp]
      ring
    ext i
    rw [← coeff_X_pow_mul _ 6 i,e,coeff_X_pow_mul]
  refine ⟨eval f p, ?_, ?_⟩
  · simpa only [a,b,restrict,Pair.res,map_add,map_mul,map_sub,map_pow,map_neg,map_ofNat,
      map_zero,coe_evalRingHom,eval_C,eval_X] using congrArg (evalRingHom f) hp
  · simpa only [a,b,restrict,Pair.res,map_add,map_mul,map_sub,map_pow,map_neg,map_ofNat,
      map_zero,coe_evalRingHom,eval_C,eval_X] using congrArg (evalRingHom f) hq

variable (v : R)

/-- Before changing the T direction, every pure (S,Q) coefficient is a
multiple of v. This is the shape of the two positive higher Taylor forms
of the trilinear circuit with linear form (v f, v g, u h). -/
def rawFrame : Pair R :=
  restrict u ![v*q 0,v*q 1,v*q 2,q 3,q 4,q 5]
    ![v*c 0,v*c 1,v*c 2,v*c 3,c 4,c 5,c 6,c 7,c 8,c 9]
    (-u*h) 0 (v*f) (-(v*g)) (v*f)

/-- Pivot in the second coordinate, keeping the second frame vector fixed. -/
def rawFrameAlt : Pair R :=
  restrict u ![v*q 0,v*q 1,v*q 2,q 3,q 4,q 5]
    ![v*c 0,v*c 1,v*c 2,v*c 3,c 4,c 5,c 6,c 7,c 8,c 9]
    0 (-u*h) (v*g) (-(v*g)) (v*f)

private theorem res_frame (x y z : R) :
    (restrict u ![v*q 0,v*q 1,v*q 2,q 3,q 4,q 5]
      ![v*c 0,v*c 1,v*c 2,v*c 3,c 4,c 5,c 6,c 7,c 8,c 9]
      x y (v*z) (-(v*g)) (v*f)).res =
    v^11*(restrict u ![q 0,q 1,q 2,q 3,q 4,v*q 5]
      ![c 0,c 1,c 2,c 3,c 4,c 5,c 6,v*c 7,v*c 8,v^2*c 9] x y z (-g) f).res := by
  let p := restrict u ![q 0,q 1,q 2,q 3,q 4,v*q 5]
    ![c 0,c 1,c 2,c 3,c 4,c 5,c 6,v*c 7,v*c 8,v^2*c 9] x y z (-g) f
  have e : restrict u ![v*q 0,v*q 1,v*q 2,q 3,q 4,q 5]
      ![v*c 0,v*c 1,v*c 2,v*c 3,c 4,c 5,c 6,c 7,c 8,c 9]
      x y (v*z) (-(v*g)) (v*f) =
      ⟨v*p.a,v^2*p.b,v^3*p.c,v*p.d,v^2*p.e,v^3*p.f,v^4*p.g⟩ := by
    ext <;> simp [p,restrict] <;> ring
  rw [e]
  change _ = v^11*p.res
  simp only [Pair.res]
  ring

/-- A common directional resultant after removing the two frame pivots
and the boundary monomial, without choosing a unit pivot. -/
theorem frame_quotient :
    ∃ z, (rawFrame u h f g q c v).res = (v*f)^6*u^2*v^5*z ∧
      (rawFrameAlt u h f g q c v).res = (v*g)^6*u^2*v^5*z := by
  obtain ⟨z,hf,hg⟩ := common_content u h f g ![q 0,q 1,q 2,q 3,q 4,v*q 5]
    ![c 0,c 1,c 2,c 3,c 4,c 5,c 6,v*c 7,v*c 8,v^2*c 9]
  refine ⟨z, ?_, ?_⟩
  · rw [rawFrame,res_frame,hf]; ring
  · rw [rawFrameAlt,res_frame,hg]; ring

/-- All the divisors inside the norm can be removed simultaneously,
even when some of them are zero divisors in the cubic algebra. -/
theorem frame_divides :
    let p := rawFrame u h f g q c v
    p.c^2 * (v*f)^6 * u^2 * v^5 ∣ p.top := by
  obtain ⟨r,hr,_⟩ := frame_quotient u h f g q c v
  refine ⟨r, ?_⟩
  rw [Pair.top_eq,hr]
  ring

end

section
variable {R : Type*} [CommRing R] (u v d l m n s q t w : R)

/-! The concrete Taylor forms. On dW = 0 the two blocks separate. The
four scalar arguments d,l,m,n stand for d, dL, dL² and d²L². -/
private def jet (i j k : R) : R × R × R :=
  let side := fun i j k l m r : R =>
    7*(143*i*k*m-828*i*k*r+1404*i*l*r-594*j*l*r)
  let tr := fun (A B C : Fin 4 → R) =>
    let i := A 0
    let j := A 1
    let k := A 2
    let l' := A 3
    let p := B 0
    let q := B 1
    let r := B 2
    let w := B 3
    let x := C 0
    let y := C 1
    let z := C 2
    let t := C 3
    (-28*(i-3*j)*(p-3*q)*(x-3*y)*d*u -28*(k-3*l')*(r-3*w)*(z-3*t)*v +
     (side i j p q x y + side k l' r w z t + 1215*j*w*(y+2*t))*l)*u*v -
    175*i*(5*p-9*q)*(5*x-9*y)*m*v -
    175*k*(5*r-9*w)*(5*z-9*t)*n*u
  let Z := ![s,q,t,w]
  let h := ![i,j,k,0]
  (2*(tr Z Z h + tr Z h Z + tr h Z Z),2*(tr Z h h + tr h Z h + tr h h Z),tr h h h)

-- Coefficients in the binary block after collecting the cubic terms.
def px (a b e : R) : Fin 4 → R :=
  ![143*a+b-25*e,-828*a-9*b+90*e,1404*a+27*b-81*e,-594*a-27*b]

private def splitJet (a b : Fin 4 → R) (c i j k : R) : R × R × R :=
  (2*(v*((3*a 0*s^2+2*a 1*s*q+a 2*q^2)*i+
    (a 1*s^2+2*a 2*s*q+3*a 3*q^2+2*c*(q+w))*j)+u*(3*b 0*t^2+2*b 1*t*w+b 2*w^2)*k),
   2*(v*((3*a 0*s+a 1*q)*i^2+(2*a 1*s+2*a 2*q)*i*j+(a 2*s+3*a 3*q+c)*j^2)+
    u*(3*b 0*t+b 1*w)*k^2),
   v*(a 0*i^3+a 1*i^2*j+a 2*i*j^2+a 3*j^3)+u*b 0*k^3)

private theorem jet_eq (i j k : R) :
    jet u v d l m n s q t w i j k =
    splitJet u v s q t w (px (7*l*u) (-28*d*u^2) (175*m))
      (px (7*l*v) (-28*v^2) (175*n)) (1215*l*u*w) i j k := by
  simp [jet,splitJet,px]
  constructor
  · ring
  constructor <;> ring

private def polars (line : R → R → R → R × R × R) (fa fb ft : R) : Pair R :=
  let z := (line (-ft) 0 fa).2
  let p := (line (-ft-fb) fa fa).2
  let m := (line (fb-ft) (-fa) fa).2
  let y := (line (-fb) fa 0).2
  ⟨2*z.1,p.1-m.1,2*y.1,2*z.2,p.2-m.2-2*y.2,p.2+m.2-2*z.2,2*y.2⟩

private theorem polars_eq (a b : Fin 4 → R) (c f g h : R) :
    polars (splitJet u v s q t w a b c) (v*f) (v*g) (u*h) =
    rawFrame u h f g ![4*(3*a 0*s+a 1*q),4*(2*a 1*s+2*a 2*q),
      4*(a 2*s+3*a 3*q+c),0,0,4*(3*b 0*t+b 1*w)]
      ![2*a 0,2*a 1,2*a 2,2*a 3,0,0,0,0,0,2*b 0] v := by
  ext <;> simp [polars,splitJet,rawFrame,restrict] <;> ring

private theorem jet_divides :
    let line := jet u v d l m n s q t w
    let f := (line 1 0 0).1
    let p := polars line f (line 0 1 0).1 (line 0 0 1).1
    p.c^2 * f^6 * u^2 * v^5 ∣ p.top := by
  let a := px (7*l*u) (-28*d*u^2) (175*m)
  let b := px (7*l*v) (-28*v^2) (175*n)
  let c := 1215*l*u*w
  let j := splitJet u v s q t w a b c
  have hj : jet u v d l m n s q t w = j := by
    funext i j k
    exact jet_eq ..
  have hf : (j 1 0 0).1 = v*(2*(3*a 0*s^2+2*a 1*s*q+a 2*q^2)) := by
    simp only [j,splitJet]; ring
  have hg : (j 0 1 0).1 = v*(2*(a 1*s^2+2*a 2*s*q+3*a 3*q^2+2*c*(q+w))) := by
    simp only [j,splitJet]; ring
  have hh : (j 0 0 1).1 = u*(2*(3*b 0*t^2+2*b 1*t*w+b 2*w^2)) := by
    simp only [j,splitJet]; ring
  dsimp only
  rw [hj,hf,hg,hh]
  unfold j
  rw [polars_eq]
  exact frame_divides ..

end

open PolynomialEncoding.SignedExpressions Lean.Grind.CommRing
section
variable {R : Type*} [CommRing R] (z : ℕ → R) (r : Tri)
open Polynomial Matrix
noncomputable section

/-! Interpret Tri in the monic cubic algebra. Evaluating its generator at
the companion matrix gives a ring homomorphism, so the divisibility in
that algebra passes through the determinant without any root choices. -/
private def rel : R[X] :=
  X^3-(C (ringEval z r.a) + C (ringEval z r.b)*X + C (ringEval z r.c)*X^2)

private abbrev A := AdjoinRoot (rel z r)
private def val (p : Tri) : A z r :=
  let a := AdjoinRoot.of (rel z r)
  let x := AdjoinRoot.root (rel z r)
  a (ringEval z p.a) + a (ringEval z p.b)*x + a (ringEval z p.c)*x^2

private theorem val_shift (p : Tri) :
    val z r (shift r p) = AdjoinRoot.root (rel z r) * val z r p := by
  have h := AdjoinRoot.mk_self (f := rel z r)
  change AdjoinRoot.mk (rel z r)
    (X^3-(C (ringEval z r.a) + C (ringEval z r.b)*X + C (ringEval z r.c)*X^2)) = 0 at h
  rw [map_sub, map_add, map_add, map_pow, map_mul, map_mul, map_pow,
    AdjoinRoot.mk_X, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_C] at h
  simp only [val,shift,ringEval,map_mul,map_add]
  linear_combination -AdjoinRoot.of (rel z r) (ringEval z p.c) * h

private theorem val_prod (p q : Tri) :
    val z r (prod r p q) = val z r p * val z r q := by
  let a := AdjoinRoot.of (rel z r)
  have eq : val z r (prod r p q) =
      a (ringEval z p.a)*val z r q + a (ringEval z p.b)*val z r (shift r q) +
      a (ringEval z p.c)*val z r (shift r (shift r q)) := by
    simp only [a,prod,val,ringEval,map_mul,map_add]
    ring
  rw [eq,val_shift,val_shift,val_shift]
  simp only [a,val]
  ring

private def compMat : Matrix (Fin 3) (Fin 3) R :=
  !![0,0,ringEval z r.a;1,0,ringEval z r.b;0,1,ringEval z r.c]

private theorem compRel :
    aeval (compMat z r) (rel z r) = 0 := by
  simp only [rel,map_sub,map_add,map_mul,aeval_X,aeval_C,compMat,
    Algebra.algebraMap_eq_smul_one,smul_one_eq_diagonal,pow_succ,pow_zero,one_mul]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.diagonal_apply] <;> ring

private def rep : A z r →+* Matrix (Fin 3) (Fin 3) R :=
  Ideal.Quotient.lift (Ideal.span {rel z r}) (aeval (compMat z r)).toRingHom
    (fun _ hp => (Ideal.span_singleton_le_iff_mem
      (RingHom.ker (aeval (compMat z r)).toRingHom)).mpr (compRel z r) hp)

attribute [local instance] instSubExpr_proposal instAddExpr_proposal instMulExpr_proposal

private theorem val_det (p : Tri) :
    ringEval z (norm r p) = (rep z r (val z r p)).det := by
  have h : rep z r (val z r p) = aeval (compMat z r)
      (C (ringEval z p.a) + C (ringEval z p.b)*X + C (ringEval z p.c)*X^2) := by
    change _ = rep z r (AdjoinRoot.mk (rel z r) _)
    rw [map_add (AdjoinRoot.mk _),map_add (AdjoinRoot.mk _),map_mul (AdjoinRoot.mk _),
      map_mul (AdjoinRoot.mk _),map_pow (AdjoinRoot.mk _),AdjoinRoot.mk_X,
      AdjoinRoot.mk_C,AdjoinRoot.mk_C,AdjoinRoot.mk_C]
    rfl
  rw [h]
  have hs (x y : Expr) : ringEval z (x-y) = ringEval z x - ringEval z y := rfl
  simp only [norm,shift,ringEval,hs,map_add,map_mul,aeval_X,aeval_C,compMat,
    Algebra.algebraMap_eq_smul_one,smul_one_eq_diagonal,pow_two,Matrix.det_fin_three]
  simp [Matrix.mul_apply,Matrix.diagonal_apply]
  ring

attribute [local instance] instOfNatTri instAddTri instSubTri instNegTri instPowExprNat_proposal

private theorem val_add (p q : Tri) :
    val z r (p+q) = val z r p + val z r q := by
  change val z r ⟨p.a+q.a,p.b+q.b,p.c+q.c⟩ = _
  simp only [val,ringEval,map_add]
  ring

private theorem val_sub (p q : Tri) :
    val z r (p-q) = val z r p - val z r q := by
  change val z r ⟨p.a-q.a,p.b-q.b,p.c-q.c⟩ = _
  have hs (x y : Expr) : ringEval z (x-y) = ringEval z x - ringEval z y := rfl
  simp only [val,hs,map_sub]
  ring

private theorem val_neg (p : Tri) : val z r (-p) = -val z r p := by
  change val z r ⟨.neg p.a,.neg p.b,.neg p.c⟩ = _
  simp only [val,ringEval,map_neg]
  ring

private theorem val_mul (p q : Tri) :
    letI : Mul Tri := ⟨prod r⟩
    val z r (p*q) = val z r p * val z r q := val_prod z r p q

private theorem val_num (n : ℕ) :
    val z r (no_index (OfNat.ofNat n)) = (n : A z r) := by
  change val z r ⟨.num n,.num 0,.num 0⟩ = _
  simp [val,ringEval]

private theorem det_dvd (p q : Tri) (h : val z r p ∣ val z r q) :
    ringEval z (norm r p) ∣ ringEval z (norm r q) := by
  rw [val_det,val_det]
  obtain ⟨u,hu⟩ := h
  rw [hu,map_mul,Matrix.det_mul]
  exact dvd_mul_right ..

private theorem raw_divides (u v d l m n s q t w : R) :
    let line := jet u v d l m n s q t w
    let f := (line 1 0 0).1
    let p := polars line f (line 0 1 0).1 (line 0 0 1).1
    (p.c*p.c) * ((f*f*f)*(f*f*f)) * (u*u) * (v*v) * (v*v*v) ∣ p.top := by
  let line := jet u v d l m n s q t w
  let f := (line 1 0 0).1
  let p := polars line f (line 0 1 0).1 (line 0 0 1).1
  change (p.c*p.c) * ((f*f*f)*(f*f*f)) * (u*u) * (v*v) * (v*v*v) ∣ p.top
  rw [show (p.c*p.c) * ((f*f*f)*(f*f*f)) * (u*u) * (v*v) * (v*v*v) =
    p.c^2*f^6*u^2*v^5 by ring]
  exact jet_divides ..

private theorem frameLine_eval (u v : Tri) (d L s q t w : Expr) (i j k : Tri) :
    let l := frameLine r u v d L s q t w i j k
    (val z r l.1,val z r l.2.1,val z r l.2.2) =
    jet (val z r u) (val z r v) (val z r (scalar d)) (val z r (scalar (d*L)))
      (val z r (scalar (d*L^2))) (val z r (scalar (d^2*L^2))) (val z r (scalar s))
      (val z r (scalar q)) (val z r (scalar t)) (val z r (scalar w))
      (val z r i) (val z r j) (val z r k) := by
  simp only [frameLine,jet,Matrix.cons_val,val_add,val_neg,val_sub,val_mul,val_num,
    Nat.cast_ofNat,Nat.cast_zero]

private theorem frameNorm_exact (u v : Tri) (d l m n s q t w : A z r)
    (line : Tri → Tri → Tri → Tri × Tri × Tri)
    (he : ∀ i j k,
       (val z r (line i j k).1,val z r (line i j k).2.1,val z r (line i j k).2.2) =
       jet (val z r u) (val z r v) d l m n s q t w (val z r i) (val z r j) (val z r k)) :
    ringEval z (frameNorm r u v line).2 ∣ ringEval z (frameNorm r u v line).1 := by
  have he1 (i j k) := congrArg Prod.fst (he i j k)
  have he2 (i j k) := congrArg (fun x => x.2.1) (he i j k)
  have he3 (i j k) := congrArg (fun x => x.2.2) (he i j k)
  dsimp only at he1 he2 he3
  dsimp only [frameNorm]
  apply det_dvd
  simp only [val_add,val_sub,val_neg,val_mul,val_num,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,
    he1,he2,he3]
  have e := raw_divides (val z r u) (val z r v) d l m n s q t w
  simp only [Pair.top,pow_two] at e
  exact e

theorem frameCircuit_exact (u v : Tri) (d L s q t w : Expr) :
    ringEval z (frameCircuit r u v d L s q t w).2 ∣
    ringEval z (frameCircuit r u v d L s q t w).1 := by
  rw [frameCircuit]
  exact frameNorm_exact z r u v _ _ _ _ _ _ _ _ (frameLine r u v d L s q t w)
    (frameLine_eval z r u v d L s q t w)

/-- Exact division by the entire determinant factor of the denominator.
The scalar boundary product is the separate expression factors.2. -/
theorem factors_exact : ringEval z factors.1.2 ∣ ringEval z circuit.1 := by
  exact frameCircuit_exact z _ _ _ _ _ _ _ _ _

end
end
end SymmetricSexticResidual.Slope

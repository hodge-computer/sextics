import Proposal.Primitive
import Proposal.SlopeTransfer

/-! Test the directional norm at one sheet at a time. The two charts use
the same binary resultant, with the same sixth-power covariance. -/

noncomputable section
namespace SymmetricSexticResidual.SheetCalculus
open Slope Polynomial
variable {K : Type*} [Field K]

private lemma shear_zero (p : Pair K) (t : K) (h : (p.shear t).a = 0)
    (h' : (p.shear t).d = 0) : p.res = 0 := by
  rw [← p.res_shear t]
  simp [Pair.res,h,h']

/-- Either pivot can be used. Shear the first column by a multiple
of the second so that it points along the given line. -/
private lemma direction_zero (u f g h a b : K) (q : Fin 6 → K) (c : Fin 10 → K)
    (hl : f*a+g*b+h = 0) (hq : (restrict u q c a b 1 0 0).a = 0)
    (hc : (restrict u q c a b 1 0 0).d = 0) :
    (restrict u q c (-h) 0 f (-g) f).res = 0 ∧
    (restrict u q c 0 (-h) g (-g) f).res = 0 := by
  rw [show h = -(f*a+g*b) by linear_combination hl]
  simp only [restrict] at hq hc
  constructor
  · apply shear_zero _ b
    · simp only [restrict, Pair.shear]
      linear_combination f^2*hq
    · simp only [restrict, Pair.shear]
      linear_combination f^3*hc
  · apply shear_zero _ (-a)
    · simp only [restrict, Pair.shear]
      linear_combination g^2*hq
    · simp only [restrict, Pair.shear]
      linear_combination g^3*hc

/-- Positive Taylor coefficients of 1701 H_cub on W = 1, grouped by
the visible factors of U and V exactly as in the integral norm circuit. -/
structure LineData (R : Type*) where
  f : R
  g : R
  h : R
  q : Fin 6 → R
  c : Fin 10 → R

def lineData {R : Type*} [CommRing R] (S Q T U V : R) : LineData R :=
  let side := fun u : R => px (7*u) (-28*u^2) 175
  let a := side U
  let b := side V
  ⟨3*a 0*S^2+2*a 1*S*Q+a 2*Q^2,
    a 1*S^2+2*a 2*S*Q+3*a 3*Q^2+2430*U*(Q+1),
    3*b 0*T^2+2*b 1*T+b 2,
    ![3*a 0*S+a 1*Q,2*a 1*S+2*a 2*Q,a 2*S+3*a 3*Q+1215*U,0,0,3*b 0*T+b 1],
    ![a 0,a 1,a 2,a 3,0,0,0,0,0,b 0]⟩

variable [CharZero K]

private theorem line_terms (S Q T a b U V : K) :
    let d := lineData S Q T U V
    let q := ![V*d.q 0,V*d.q 1,V*d.q 2,d.q 3,d.q 4,d.q 5]
    let c := ![V*d.c 0,V*d.c 1,V*d.c 2,V*d.c 3,d.c 4,d.c 5,d.c 6,d.c 7,d.c 8,d.c 9]
    let p := restrict U q c a b 1 0 0
    V*d.f = 1701*dH_dS S Q U V ∧ V*d.g = 1701*dH_dQ S Q 1 U V ∧
    V*d.f*a + V*d.g*b + U*d.h = 1701*E_fn 1 S Q T a b U V ∧
    p.a = 1701*E_fn 2 S Q T a b U V ∧ p.d = 1701*E_fn 3 S Q T a b U V := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    simp [restrict,lineData,px,E_fn,H_cub,dH_dS,dH_dQ] <;> ring

omit [CharZero K] in
private theorem sheet_pivot (S Q T a b U V : K)
    (h : (M_abSQ S Q T a b U V).det ≠ 0) :
    dH_dS S Q U V ≠ 0 ∨ dH_dQ S Q 1 U V ≠ 0 := by
  by_contra! h0
  apply h
  apply Matrix.det_eq_zero_of_row_eq_zero 0
  intro i
  fin_cases i <;> simp [M_abSQ,dE_da,dE_db,dE_dS,dE_dQ,h0.1,h0.2]

/-- Both pivot equations for the regularized resultant on V = 1+k(U-1).
The polynomial has U as outer variable and slope k as coefficient variable. -/
def Represents (S Q T : K) (ρ : K[X][X]) : Prop :=
  ∀ k U : K, let V := 1+k*(U-1)
             let d := lineData S Q T U V
             let y := (ρ.map (evalRingHom k)).eval U
             (rawFrame U d.h d.f d.g d.q d.c V).res = (V*d.f)^6*U^2*V^5*y ∧
             (rawFrameAlt U d.h d.f d.g d.q d.c V).res = (V*d.g)^6*U^2*V^5*y

omit [CharZero K] in
theorem directional_polynomial (S Q T : K) : ∃ ρ, Represents S Q T ρ := by
  let V : K[X][X] := 1 + C X * (X-1)
  let d := lineData (C (C S)) (C (C Q)) (C (C T)) X V
  obtain ⟨ρ,h1,h2⟩ := frame_quotient X d.h d.f d.g d.q d.c V
  refine ⟨ρ, fun k U => ?_⟩
  let e : K[X][X] →+* K := (evalRingHom U).comp (mapRingHom (evalRingHom k))
  have hX : e X = U := by simp [e]
  have hV : e V = 1+k*(U-1) := by simp [e,V]
  have hC (x : K) : e (C (C x)) = x := by simp [e]
  have hρ : e ρ = (ρ.map (evalRingHom k)).eval U := rfl
  dsimp only
  constructor
  · simpa only [d,lineData,px,rawFrame,restrict,Pair.res,Matrix.cons_val,
      map_add,map_mul,map_sub,map_neg,map_pow,map_ofNat,map_zero,map_one,
      hX,hV,hC,hρ] using congrArg e h1
  · simpa only [d,lineData,px,rawFrameAlt,restrict,Pair.res,Matrix.cons_val,
      map_add,map_mul,map_sub,map_neg,map_pow,map_ofNat,map_zero,map_one,
      hX,hV,hC,hρ] using congrArg e h2

/-- Every nondegenerate sheet in the monic chart kills this norm.
The cubic can have a multiple root. -/
theorem sheet_norm_zero (S Q T a b U V k : K) (ρ : K[X][X])
    (hk : V = 1+k*(U-1)) (hl : slopeLead S Q T k ≠ 0)
    (he : ∀ j, E_fn j S Q T a b U V = 0)
    (hU : U ≠ 0) (hV : V ≠ 0) (hm : (M_abSQ S Q T a b U V).det ≠ 0)
    (hρ : Represents S Q T ρ) :
    (slopeMatrix (slopeCubic S Q T k) (ρ.map (evalRingHom k))).det = 0 := by
  have hE : H_cub S Q T 1 U V = 0 := he 0
  have hu := slope_equation S Q T k U hl
  rw [← hk,hE,mul_zero] at hu
  have h0 := (mul_eq_zero.mp hu).resolve_left hl
  obtain ⟨hf,hd⟩ := slope_monic S Q T k
  obtain ⟨ι,hι⟩ := slope_adjugate hf hd (ρ.map (evalRingHom k))
  have hv : (ρ.map (evalRingHom k)).eval U = 0 := by
    obtain ⟨hx,hy,h1,h2,h3⟩ := line_terms S Q T a b U V
    rw [he 1,mul_zero] at h1
    rw [he 2,mul_zero] at h2
    rw [he 3,mul_zero] at h3
    obtain ⟨ha,hb⟩ := direction_zero _ _ _ _ _ _ _ _ h1 h2 h3
    specialize hρ k U
    dsimp only at hρ
    rw [← hk] at hρ
    obtain ⟨hs,ht⟩ := hρ
    simp only [rawFrame,rawFrameAlt,neg_mul] at hs ht
    rw [ha,hx] at hs
    rw [hb,hy] at ht
    rcases sheet_pivot _ _ _ _ _ _ _ hm with h | h
    · exact (mul_eq_zero.mp hs.symm).resolve_left
        (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero (by norm_num) h))
          (pow_ne_zero _ hU)) (pow_ne_zero _ hV))
    · exact (mul_eq_zero.mp ht.symm).resolve_left
        (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero (by norm_num) h))
          (pow_ne_zero _ hU)) (pow_ne_zero _ hV))
  have e := congrArg (eval U) hι
  rw [modByMonic_eq_sub_mul_div,eval_sub,eval_mul,eval_mul,h0,hv,
    eval_C,mul_zero,zero_mul,sub_zero] at e
  exact e.symm

end SymmetricSexticResidual.SheetCalculus

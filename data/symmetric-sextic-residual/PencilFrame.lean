import Proposal.PencilLift
import Proposal.CubicSurface

/-! Nonvanishing on each of the three conics by specializing the
integral norm in the tangent frame. -/
noncomputable section
namespace SymmetricSexticResidual.Pencil

open K5Field ThreeConics Slope PolynomialEncoding.SignedExpressions Polynomial
open Lean.Grind.CommRing (Expr)
variable {K : Type*} [Field K]

attribute [local instance] instSubExpr_proposal instPowExprNat_proposal

private theorem at_root (z : ℕ → K) (r u v : Tri) (d l s q t w : Expr)
    (hn : ringEval z (frameCircuit r u v d l s q t w) ≠ 0)
    (x : K) (hx : eval₂ (RingHom.id K) x (rel z r) = 0) :
    let y := fun b : Tri => ringEval z b.a + ringEval z b.b*x + ringEval z b.c*x^2
    (data (y u) (y v) (ringEval z d) (ringEval z l) (ringEval z s)
      (ringEval z q) (ringEval z t) (ringEval z w)) ≠ 0 := by
  let e := fun a => AdjoinRoot.of (rel z r) (ringEval z a)
  have E := frame_data z r u v (e d) (e l) (e s) (e q) (e t) (e w)
    (frameLine r u v d l s q t w) (by
      intro i k m
      rw [frameLine_eval]
      have hs (a : Expr) : ringEval z (a^(2:ℕ)) = ringEval z a^2 := rfl
      simp only [line,e,val_scalar,ringEval,hs,map_mul,map_pow])
  rw [frameCircuit,E] at hn
  let f := AdjoinRoot.lift (RingHom.id K) x hx
  have h₁ (b : Expr) : f (e b) = ringEval z b := AdjoinRoot.lift_of hx
  have h₂ (b : Tri) : f (val z r b) =
      ringEval z b.a + ringEval z b.b*x + ringEval z b.c*x^2 := by
    simp [f,val]
  have en := data_map (val z r u) (val z r v) (e d) (e l) (e s) (e q) (e t) (e w) f
  simp only [h₁,h₂] at en
  dsimp only
  rw [en]
  exact fun h => hn (det_specialize z r (RingHom.id K) x hx _ h)

private lemma monic_at {K : Type*} [Field K] (u v a b c D E n d : K)
    (he : a*u^2*v+b*u*v^2+c*u*v+D*v+E*u = 0) (hv : d*v = n*u+(d-n)) :
    let L := n*(d*a+n*b)
    let h := d-n
    let g₂ := (d*a+2*n*b)*h + c*d*n
    let g₁ := b*h^2 + c*d*h + D*d*n + E*d^2
    let g₀ := D*d*h
    (L*u)^3 - (-(g₀*L^2) + -(g₁*L)*(L*u) + -g₂*(L*u)^2) = 0 := by
  intro L h g₂ g₁ g₀
  have h0 : L*u^3 + g₂*u^2 + g₁*u + g₀ = 0 := by
    dsimp only [L,h,g₂,g₁,g₀]
    linear_combination d^2*he - (a*d*u^2+b*u*(d*v+n*u+(d-n))+c*d*u+D*d)*hv
  linear_combination L^2*h0

private def on_surface (S Q T U V : K) : Prop :=
  (-28*(S-3*Q)^3)*U^2*V + (-28*(T-3*1)^3)*U*V^2 +
  (7*(143*S^3-828*S^2*Q+1404*S*Q^2-594*Q^3) +
    7*(143*T^3-828*T^2*1+1404*T*1^2-594*1^3) + 1215*Q*1*(Q+2*1))*U*V +
    (-175*S*(5*S-9*Q)^2)*V + (-175*T*(5*T-9*1)^2)*U = 0

private theorem data_ne (S Q T n d U V : K)
    (hn : ringEval (chart S Q T n d) circuit ≠ 0) (he : on_surface S Q T U V)
    (hv : d*V = n*U+(d-n)) :
    let L := n*(d*(-28*(S-3*Q)^3)+n*(-28*(T-3*1)^3))
    (data (L*U) (d*L*V) d L S Q T 1) ≠ 0 := by
  intro L
  let A := -28*(S-3*Q)^3
  let B := -28*(T-3*1)^3
  let C := 7*(143*S^3-828*S^2*Q+1404*S*Q^2-594*Q^3) +
    7*(143*T^3-828*T^2*1+1404*T*1^2-594*1^3) + 1215*Q*1*(Q+2*1)
  let D := -175*S*(5*S-9*Q)^2
  let E := -175*T*(5*T-9*1)^2
  have h0 := monic_at U V A B C D E n d he hv
  have hv' : (d-n)*L+n*(L*U) = d*L*V := by linear_combination -L*hv
  have hs (z : ℕ → K) (x y : Expr) : ringEval z (x-y) = ringEval z x-ringEval z y := rfl
  have hp (z : ℕ → K) (x : Expr) (m : ℕ) : ringEval z (x^m) = ringEval z x ^ m := rfl
  unfold circuit at hn
  dsimp only at hn
  have e := at_root _ _ _ _ _ _ _ _ _ _ hn (L*U) (by
    simp only [rel,eval₂_sub,eval₂_pow,eval₂_X,eval₂_add,eval₂_C,eval₂_mul,RingHom.id_apply]
    simp only [ringEval,hs,hp,block,chart,Nat.cast_ofNat,Int.cast_ofNat]
    exact h0)
  simp only [ringEval,hs,hp,chart,Nat.cast_ofNat,Int.cast_zero,Int.cast_one,Nat.cast_zero,
    Nat.cast_one,Int.cast_ofNat,zero_mul,one_mul,add_zero,zero_add] at e
  rw [← hv']
  exact e

open SymmetricSexticResidual.Cubic (Surface)

/-- The integral tangent frame and the normalized one differ by a
common scale, with the two tangent directions interchanged. -/
private def tangent (z : Surface K) (a i j t : K) : K × K × K :=
  (2*a*(z.f*i+z.g*j+z.h*t),
   2*a*(z.xx*i^2+z.xy*i*j+z.yy*j^2+z.zz*t^2),
   a*(z.A*i^3+z.B*i^2*j+z.C*i*j^2+z.D*j^3+z.E*t^3))

private theorem line_eq [CharZero K] (p : Data K) (Q r d L : K) :
    line (L*(1+r)) (d*L*p.V r) d L p.S Q p.T 1 =
    tangent (Cubic.surface p Q r) (5103*d^2*L^3) := by
  funext i j t
  simp [line,jet_eq,splitJet,px,tangent,Surface.f,Surface.g,Surface.h,Surface.xx,
    Surface.xy,Surface.yy,Surface.zz,Cubic.surface]
  constructor
  · ring
  constructor <;> ring

private def reverse (p : Pair K) (a b : K) : Pair K :=
  ⟨a*p.c,a*p.b,a*p.a,b*p.g,b*p.f,b*p.e,b*p.d⟩

private theorem reverse_res (p : Pair K) (a b : K) :
    (reverse p a b).res = a^3*b^2*p.res := by
  simp only [reverse,Pair.res]
  ring

private theorem polar_eq (z : Surface K) (a b : K) :
    polars (tangent z a) b (b*z.s) (b*z.t) = reverse z.pair (4*a*b^2) (2*a*b^3) := by
  ext <;> simp only [reverse,polars,tangent,Surface.pair] <;> ring

private theorem polar_axial (z : Surface K) (a g h : K) :
    (polars (tangent z a) 0 g h).res = 0 := by
  simp only [polars,tangent,Pair.res,zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),
    neg_zero,mul_zero,add_zero]
  ring

private theorem tangent_ne (z : Surface K) (a : K)
    (hn : (polars (tangent z a) (2*a*z.f) (2*a*z.g) (2*a*z.h)).top ≠ 0) :
    z.f ≠ 0 ∧ z.pair.res ≠ 0 := by
  rw [Pair.top_eq] at hn
  have hr := right_ne_zero_of_mul hn
  have hf : z.f ≠ 0 := by
    intro hf
    rw [hf,mul_zero,polar_axial] at hr
    exact hr rfl
  refine ⟨hf,?_⟩
  rw [show 2*a*z.g = 2*a*z.f*z.s by rw [Surface.s,mul_assoc (2*a),mul_div_cancel₀ _ hf],
    show 2*a*z.h = 2*a*z.f*z.t by rw [Surface.t,mul_assoc (2*a),mul_div_cancel₀ _ hf],
    polar_eq,reverse_res] at hr
  exact right_ne_zero_of_mul hr

variable [CharZero K]

private theorem on_cubic (p : Data K) (q r : K)
    (hR : p.R₀ = 5*(5*p.S-9*q)/27)
    (hN : p.N = 5*(5*p.T-9)/27)
    (hH : 3*p.P+ConicChart.H0_of p.S q p.T = 0)
    (hk : p.S*p.α^2+p.k*p.T*p.β^2-4/729*((p.S-3*q)^3+p.k*(p.T-3)^3) = 0)
    (hr : p.h r = 0) :
    on_surface p.S q p.T (1+r) (p.V r) := by
  simp only [on_surface,Data.h,Data.V,Data.l,Data.n,Data.P,Data.α,Data.β,hR,hN,
    ConicChart.H0_of] at hH hk hr ⊢
  linear_combination 1701*(1+r)*(1+p.k*r)*hH+5103*r*(1+r)*(1+p.k*r)*hk-5103*hr

private theorem tangent_specialize (p : Data K) (q r n d : K)
    (hn : ringEval (chart p.S q p.T n d) circuit ≠ 0)
    (he : on_surface p.S q p.T (1+r) (p.V r)) (hk : d*p.k = n) :
    let z := Cubic.surface p q r
    z.f ≠ 0 ∧ z.pair.res ≠ 0 := by
  let L := n*(d*(-28*(p.S-3*q)^3)+n*(-28*(p.T-3*1)^3))
  have hv : d*p.V r = n*(1+r)+(d-n) := by
    rw [Data.V]
    linear_combination r*hk
  have e := data_ne _ _ _ _ _ _ _ hn he hv
  dsimp only [data] at e
  rw [line_eq] at e
  have f (z : Surface K) (a : K) : (tangent z a 1 0 0).1 = 2*a*z.f := by simp [tangent]
  have g (z : Surface K) (a : K) : (tangent z a 0 1 0).1 = 2*a*z.g := by simp [tangent]
  have h (z : Surface K) (a : K) : (tangent z a 0 0 1).1 = 2*a*z.h := by simp [tangent]
  rw [f,g,h] at e
  exact tangent_ne _ (5103*d^2*L^3) e

/-- Neither the pivot derivative nor the polar resultant vanishes for
any of the three roots. -/
theorem frame_ne (φ : K5 →+* K) (r : K) (h : (point.map φ).h r = 0) :
    let z := Cubic.surface (point.map φ) (φ Q_K) r
    z.f ≠ 0 ∧ z.pair.res ≠ 0 := by
  apply tangent_specialize _ _ _ (φ (-DX2_K)) (φ DY2_K)
  · have he := (map_ne_zero φ).mpr raw_ne
    rw [raw,map_chart,map_chart,map_neg] at he
    rw [DX2_K]
    simpa only [Data.map,point,toK5,DY2_K,MvPolynomial.eval₂Hom_X',Matrix.cons_val] using he
  · apply on_cubic _ _ _ _ _ _ _ h
    · simp [Data.map,point,R,map_ofNat]
    · simp [Data.map,point,N,map_ofNat]
    · simpa only [Data.map,point,Data.P,ConicChart.H0_of,map_add,map_mul,map_ofNat,
        map_pow,map_neg,map_sub,map_div₀,map_zero] using congrArg φ H_eq
    · simpa only [Data.map,point,Data.α,Data.β,α,β,map_add,map_mul,map_ofNat,map_pow,map_sub,
        map_div₀,map_zero] using congrArg φ ratio
  · change φ DY2_K * φ k = _
    rw [← map_mul,k,mul_div_cancel₀ _ DY2_K_ne_zero]

end SymmetricSexticResidual.Pencil

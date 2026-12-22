import Proposal.Cancel

/-! Detect zeros after removing the frame determinant. A root of the cubic
specializes the integral quotient in the cubic algebra; this works even
when the determinant by which we divided vanishes at another root. -/
noncomputable section
namespace SymmetricSexticResidual.Slope
open Lean.Grind.CommRing (Expr)
open PolynomialEncoding.SignedExpressions Polynomial Matrix SheetCalculus
variable {R K : Type*} [CommRing R] [Field K] (z : ℕ → R) (r : Tri)
attribute [local instance] instPowExprNat_proposal

lemma det_specialize (φ : R →+* K) (x : K)
    (hx : eval₂ φ x (rel z r) = 0) (p : A z r)
    (hp : AdjoinRoot.lift φ x hx p = 0) : φ (rep z r p).det = 0 := by
  let v := ![(1 : K),x,x^2]
  have hv : v ᵥ* φ.mapMatrix (compMat z r) = x • v := by
    have h := hx
    simp only [rel,eval₂_sub,eval₂_pow,eval₂_X,eval₂_add,eval₂_C,eval₂_mul] at h
    ext i
    fin_cases i <;> simp [v,compMat,RingHom.mapMatrix_apply,vecMul,dotProduct,Fin.sum_univ_succ]
    all_goals first | ring1 | linear_combination -h
  have he (u : A z r) :
      v ᵥ* φ.mapMatrix (rep z r u) = AdjoinRoot.lift φ x hx u • v := by
    obtain ⟨q,rfl⟩ := AdjoinRoot.mk_surjective u
    induction q using Polynomial.induction_on with
    | C a =>
      rw [AdjoinRoot.mk_C,AdjoinRoot.lift_of,rep_of]
      ext i
      simp [RingHom.mapMatrix_apply,vecMul,dotProduct,Matrix.one_apply,mul_comm,apply_ite]
    | add a b ha hb =>
      simp only [map_add,vecMul_add,ha,hb,add_smul]
    | monomial n a ih =>
      rw [pow_succ,← mul_assoc,map_mul,AdjoinRoot.mk_X,map_mul,map_mul,
        ← vecMul_vecMul,ih,rep_root,smul_vecMul,hv,map_mul (AdjoinRoot.lift φ x hx),AdjoinRoot.lift_root,mul_smul]
  rw [RingHom.map_det]
  apply exists_vecMul_eq_zero_iff.mp
  refine ⟨v,fun h => one_ne_zero (congrFun h 0),?_⟩
  rw [he,hp,zero_smul]

private lemma cancel_data (u v d L s q t w p : R)
    (h : Compatible (line u v d L s q t w) u v p) :
    (data u v d L s q t w).1 = (data u v d L s q t w).2 * p := by
  simp only [data,Pair.top_eq,h.1]
  ring

def embed (y : Expr) := AdjoinRoot.of (rel z r) (ringEval z y)

theorem divide_frame (u v : Tri) (d L s q t w : Expr) :
    ∃ p : A z r,
      Compatible (line (val z r u) (val z r v) (embed z r d) (embed z r L)
        (embed z r s) (embed z r q) (embed z r t) (embed z r w))
        (val z r u) (val z r v) p ∧
      ringEval z (frameCircuit r u v d L s q t w).1 =
        ringEval z (frameCircuit r u v d L s q t w).2 * (rep z r p).det := by
  let e := embed z r
  obtain ⟨p,h⟩ := jet_quotient (val z r u) (val z r v) (e d) (e d*e L)
    (e d*e L^2) (e d^2*e L^2) (e s) (e q) (e t) (e w)
  refine ⟨p,h,?_⟩
  have E := frame_data z r u v (e d) (e L) (e s) (e q) (e t) (e w)
    (frameLine r u v d L s q t w) (by
      intro i k m
      rw [frameLine_eval]
      have hs (x : Expr) : ringEval z (x^(2:ℕ)) = ringEval z x^2 := rfl
      simp only [line,e,embed,val_scalar,ringEval,hs,map_mul,map_pow])
  rw [frameCircuit,E.1,E.2,← det_mul,← map_mul]
  exact congrArg (fun b => (rep z r b).det) (cancel_data _ _ _ _ _ _ _ _ _ h)

theorem quotient_zero [CharZero K] (u v : Tri) (d L s q t w : Expr) (p : A z r)
    (h : Compatible (line (val z r u) (val z r v) (embed z r d) (embed z r L)
      (embed z r s) (embed z r q) (embed z r t) (embed z r w)) (val z r u) (val z r v) p)
    (φ : R →+* K) (S Q T a b U V D l : K)
    (he : ∀ j, E_fn j S Q T a b U V = 0)
    (hu : U ≠ 0) (hv : V ≠ 0) (hd : D ≠ 0) (hl : l ≠ 0)
    (hm : (M_abSQ S Q T a b U V).det ≠ 0)
    (hx : eval₂ φ (l*U) (rel z r) = 0)
    (hZ : φ (ringEval z s) = S ∧ φ (ringEval z q) = Q ∧ φ (ringEval z t) = T ∧
      φ (ringEval z w) = 1 ∧ φ (ringEval z d) = D ∧ φ (ringEval z L) = l)
    (hU : φ (ringEval z u.a) + φ (ringEval z u.b)*(l*U) + φ (ringEval z u.c)*(l*U)^2 = l*U)
    (hV : φ (ringEval z v.a) + φ (ringEval z v.b)*(l*U) + φ (ringEval z v.c)*(l*U)^2 = D*l*V) :
    φ (rep z r p).det = 0 := by
  refine det_specialize z r φ (l*U) hx p ?_
  let f := AdjoinRoot.lift φ (l*U) hx
  have h₁ (y : Expr) : f (embed z r y) = φ (ringEval z y) := AdjoinRoot.lift_of hx
  have h₂ (y : Tri) : f (val z r y) =
      φ (ringEval z y.a) + φ (ringEval z y.b)*(l*U) + φ (ringEval z y.c)*(l*U)^2 := by
    simp [f,val]
  obtain ⟨hS,hQ,hT,hW,hD,hL⟩ := hZ
  apply scaled_quotient_zero S Q T a b U V D l _ he hu hv hd hl hm
  have e := map_compatible f h
  rw [h₂,h₂,hU,hV] at e
  simp only [map_mul,map_pow,h₁,hS,hQ,hT,hW,hD,hL] at e
  exact e

end SymmetricSexticResidual.Slope

namespace SymmetricSexticResidual.Slope
open Lean.Grind.CommRing (Expr)
open PolynomialEncoding.SignedExpressions Polynomial SheetCalculus K5Field

variable (K : Type*) [Field K] [Algebra K5 K]
private theorem clears_aux (r u v : Tri) (d L s q t w : Expr)
    (ch : ∀ a b U V n D : K, (∀ j, E_fn j SL QL TL a b U V = 0) →
      U ≠ 0 → V ≠ 1 → D ≠ 0 → D*V = n*U+(D-n) →
      let φ := plug SL QL TL n D
      let l := n*(D*(-28*(SL-3*QL)^3)+n*(-28*(TL-3*1)^3))
      eval₂ φ (l*U) (rel chartVars r) = 0 ∧
      (φ (ringEval chartVars s) = SL ∧ φ (ringEval chartVars q) = QL ∧
        φ (ringEval chartVars t) = TL ∧ φ (ringEval chartVars w) = 1 ∧
        φ (ringEval chartVars d) = D ∧ φ (ringEval chartVars L) = l) ∧
      φ (ringEval chartVars u.a) + φ (ringEval chartVars u.b)*(l*U) +
        φ (ringEval chartVars u.c)*(l*U)^2 = l*U ∧
      φ (ringEval chartVars v.a) + φ (ringEval chartVars v.b)*(l*U) +
        φ (ringEval chartVars v.c)*(l*U)^2 = D*l*V) :
    ∃ p, ringEval chartVars (frameCircuit r u v d L s q t w).1 =
        ringEval chartVars (frameCircuit r u v d L s q t w).2 * p ∧ Vanishes K p := by
  obtain ⟨p,h,e⟩ := divide_frame chartVars r u v d L s q t w
  refine ⟨_,e,?_⟩
  intro a b U V he hu hv hv1 hm n D hd hV
  obtain ⟨hx,hZ,h₁,h₂⟩ := ch a b U V n D he hu hv1 hd hV
  exact quotient_zero chartVars r u v d L s q t w p h (plug SL QL TL n D)
    SL QL TL a b U V D _ he hu hv hd (lead_ne a b U V n D he hu hv1 hd hV) hm hx hZ h₁ h₂

attribute [local instance] instSubExpr_proposal instPowExprNat_proposal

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

theorem frame_clears :
    ∃ p, ringEval chartVars circuit.1 = ringEval chartVars factors.1.2 * p ∧ Vanishes K p := by
  unfold circuit factors
  dsimp only
  refine clears_aux K _ _ _ _ _ _ _ _ _ ?_
  intro a b U V n d he hu hv1 hd hv
  let S : K := SL
  let Q : K := QL
  let T : K := TL
  let A := -28*(S-3*Q)^3
  let B := -28*(T-3*1)^3
  let C := 7*(143*S^3-828*S^2*Q+1404*S*Q^2-594*Q^3) +
    7*(143*T^3-828*T^2*1+1404*T*1^2-594*1^3) + 1215*Q*1*(Q+2*1)
  let D := -175*S*(5*S-9*Q)^2
  let E := -175*T*(5*T-9*1)^2
  let L := n*(d*A+n*B)
  have e : A*U^2*V+B*U*V^2+C*U*V+D*V+E*U = 0 := by
    have h : H_cub S Q T 1 U V = 0 := he 0
    dsimp only [A,B,C,D,E]
    unfold H_cub at h
    linear_combination 1701*h
  have h0 := monic_at U V A B C D E n d e hv
  have hv' : (d-n)*L+n*(L*U) = d*L*V := by linear_combination -L*hv
  have hs (z : ℕ → K) (x y : Expr) : ringEval z (x-y) = ringEval z x-ringEval z y := rfl
  have hp (z : ℕ → K) (x : Expr) (m : ℕ) : ringEval z (x^m) = ringEval z x ^ m := rfl
  dsimp only
  simp only [rel,eval₂_sub,eval₂_pow,eval₂_X,eval₂_add,eval₂_C,eval₂_mul,plug_chart]
  simp only [ringEval,hs,hp,block,chart,Nat.cast_ofNat,Int.cast_zero,Int.cast_one,Nat.cast_zero,
    Nat.cast_one,Int.cast_ofNat,zero_mul,one_mul,add_zero,zero_add]
  exact ⟨h0,⟨trivial,trivial,trivial,trivial,trivial,trivial⟩,trivial,hv'⟩

/-- The quotient after the frame and the forced powers of
the leading coefficient and the slope denominator is a nonzero horizontal multiplier. -/
theorem reduced_clears :
    ∃ p, ringEval chartVars circuit.1 =
        ringEval chartVars factors.1.2 * ringEval chartVars leading^52 * chartVars 5^34 * p ∧
      toK5 (conicValue p) ≠ 0 ∧ Vanishes K p := by
  obtain ⟨q,hq,hz⟩ := frame_clears K
  obtain ⟨_,hf,p,hp⟩ := chart_exact
  refine ⟨p,hp,conicValue_ne p ⟨_,hp.trans (mul_comm _ _)⟩,?_⟩
  have hc : q = ringEval chartVars leading^52 * (chartVars 5^34 * p) := by
    apply mul_left_cancel₀ hf
    rw [← hq,hp,mul_assoc,mul_assoc]
  have hv := cancel_leading hc hz
  intro a b U V he hu hv' hv1 hm n d hd hnd
  have he' := hv a b U V he hu hv' hv1 hm n d hd hnd
  change plug SL QL TL n d ((MvPolynomial.X 4)^34 * p) = 0 at he'
  rw [map_mul,map_pow,plug_var] at he'
  exact (mul_eq_zero.mp he').resolve_left (pow_ne_zero _ hd)

/-- If the scalar division is exact, the quotient clears every sheet,
even where the cancelled frame norm vanishes. -/
theorem primitive_clears (p : MvPolynomial (Fin 5) ℤ)
    (hp : ringEval chartVars circuit.1 = ringEval chartVars circuit.2 * p) :
    toK5 (conicValue p) ≠ 0 ∧ Vanishes K p := by
  obtain ⟨q,hq,hz⟩ := frame_clears K
  refine ⟨conicValue_ne p ⟨_,hp.trans (mul_comm _ _)⟩, cancel_boundary ?_ hz⟩
  exact mul_left_cancel₀ chart_exact.2.1
    (hq.symm.trans (hp.trans (mul_assoc (ringEval chartVars factors.1.2)
      (ringEval chartVars factors.2) p)))

end SymmetricSexticResidual.Slope

import Proposal.Horizontal
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-! Exclude the two exceptional directions on every moving sheet.
In each direction the incidence cubic reduces to a quadratic. Testing its
norm at one integral base point suffices over the generic base. -/

noncomputable section
namespace SymmetricSexticResidual.SheetCalculus
open Slope K5Field

section
variable {R B : Type*} [CommRing R] [CommRing B]

private def raw (S Q T d L u v : R) : R :=
  let line := jet u v d (d*L) (d*L^2) (d^2*L^2) S Q T 1
  (polars line (line 1 0 0).1 (line 0 1 0).1 (line 0 0 1).1).res

private lemma map_raw (φ : R →+* B) (S Q T d L u v : R) :
    φ (raw S Q T d L u v) = raw (φ S) (φ Q) (φ T) (φ d) (φ L) (φ u) (φ v) := by
  have h := map_jet φ u v d (d*L) (d*L^2) (d^2*L^2) S Q T 1
  have h₁ (i j k) := congrArg Prod.fst (h i j k)
  have h₂ (i j k) := congrArg (fun x => x.2.1) (h i j k)
  have h₃ (i j k) := congrArg (fun x => x.2.2) (h i j k)
  dsimp only at h₁ h₂ h₃
  simp only [raw,polars,Pair.res,h₁,h₂,h₃,map_one,map_zero,map_mul,map_pow,map_add,
    map_sub,map_neg,map_ofNat]

open QuadraticAlgebra

private def obstruction (S Q T d n A α β : R) : R :=
  let i := algebraMap R (QuadraticAlgebra R α β)
  norm (raw (i S) (i Q) (i T) (i d) (i A) omega (i n*omega + i ((d-n)*A)))

private theorem map_obstruction (φ : R →+* B) (S Q T d n A α β : R) :
    φ (obstruction S Q T d n A α β) =
      obstruction (φ S) (φ Q) (φ T) (φ d) (φ n) (φ A) (φ α) (φ β) := by
  have h (x : R) : mapRingHom φ α β (algebraMap R (QuadraticAlgebra R α β) x) =
      algebraMap B (QuadraticAlgebra B (φ α) (φ β)) (φ x) := by ext <;> simp
  unfold obstruction
  rw [← norm_mapRingHom]
  simp only [map_raw,map_add,map_mul,map_sub,h,mapRingHom_omega]

end

variable {K : Type*} [Field K] [CharZero K]

private lemma obstructed (S Q T a b U V d n A B C : K)
    (he : ∀ j, E_fn j S Q T a b U V = 0)
    (hv : d*V = n*U + (d-n)) (hu : A*U^2+B*U+C = 0) :
    obstruction S Q T d n A (-A*C) (-B) = 0 := by
  let Z := QuadraticAlgebra K (-A*C) (-B)
  let i := algebraMap K Z
  have hw : A*U*(A*U) = (-A*C) • (1 : K) + (-B) • (A*U) := by
    simp only [smul_eq_mul]
    linear_combination A*hu
  let φ : Z →ₐ[K] K := QuadraticAlgebra.lift ⟨A*U,hw⟩
  let x := raw (i S) (i Q) (i T) (i d) (i A)
    QuadraticAlgebra.omega (i n*QuadraticAlgebra.omega + i ((d-n)*A))
  have hi (z : K) : φ.toRingHom (i z) = z := φ.commutes z
  have hw' : φ.toRingHom QuadraticAlgebra.omega = A*U := by
    change φ QuadraticAlgebra.omega = _
    change (QuadraticAlgebra.omega : Z).re • (1 : K) +
      (QuadraticAlgebra.omega : Z).im • (A*U) = A*U
    simp
  have hx : φ x = 0 := by
    change φ.toRingHom x = 0
    dsimp only [x]
    rw [map_raw,hi,hi,hi,hi,hi,hw',map_add,map_mul,hi,hi,hw']
    rw [show n * (A*U) + (d-n)*A = d*A*V by linear_combination -A*hv]
    exact scaled_frame_zero S Q T a b U V d A he
  change x.norm = 0
  rw [← hi x.norm]
  change φ (algebraMap K Z x.norm) = 0
  rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star,map_mul,hx,zero_mul]

private def exceptionNorm {R : Type*} [CommRing R] (S Q T : R) (diag : Bool) :=
  let a := -28*(S-3*Q)^3
  let b := -28*(T-3)^3
  let c := 7*(143*S^3-828*S^2*Q+1404*S*Q^2-594*Q^3 +
    143*T^3-828*T^2+1404*T-594) + 1215*Q*(Q+2)
  let D := -175*S*(5*S-9*Q)^2
  let E := -175*T*(5*T-9)^2
  if diag then obstruction S Q T 1 1 (a+b) (-(a+b)*(D+E)) (-c)
  else
    let A := -a*(a+b+c)
    let B := (a+b)*(a+b+c) - a*D + b*E
    obstruction S Q T b (-a) A (-A*(D*(a+b))) (-B)

private lemma test_norm (diag : Bool) : exceptionNorm (2 : ℤ) 3 5 diag ≠ 0 := by
  cases diag <;> decide +kernel

private lemma map_exceptionNorm {R B : Type*} [CommRing R] [CommRing B] (φ : R →+* B)
    (S Q T : R) (diag : Bool) :
    φ (exceptionNorm S Q T diag) = exceptionNorm (φ S) (φ Q) (φ T) diag := by
  cases diag <;> simp [exceptionNorm,map_obstruction,map_ofNat]

variable {L : Type*} [Field L] [Algebra K5 L]

open MvPolynomial in
private lemma generic_norm_ne (diag : Bool) : exceptionNorm (SL (L := L)) QL TL diag ≠ 0 := by
  let φ : Poly4 →+* L := ιL.comp poly4ToK5
  have hi : Function.Injective φ :=
    ιL.injective.comp (k4ToK5.injective.comp (IsFractionRing.injective _ _))
  change exceptionNorm (φ (X 0)) (φ (X 1)) (φ (X 2)) diag ≠ 0
  rw [← map_exceptionNorm,map_ne_zero_iff φ hi]
  intro h
  have hs := congrArg (eval ![(2 : ℂ),3,5,0]) h
  simp only [map_exceptionNorm,eval_X,Matrix.cons_val,map_zero] at hs
  have hn := (map_ne_zero_iff (Int.castRingHom ℂ) Int.cast_injective).mpr (test_norm diag)
  rw [map_exceptionNorm] at hn
  exact hn (by simpa using hs)

/-- The slope of every moving sheet is in the monic chart and avoids
the diagonal. Here the quadratic for the diagonal comes from cancelling
U. For the other direction use a U + b V = a + b in the cubic twice. -/
theorem sheet_slopes (a b U V k : L) (he : ∀ j, E_fn j SL QL TL a b U V = 0)
    (hu : U ≠ 0) (hv1 : V ≠ 1) (hk : V = 1+k*(U-1)) :
    k ≠ 1 ∧ slopeLead SL QL TL k ≠ 0 := by
  let S : L := SL
  let Q : L := QL
  let T : L := TL
  let x := -28*(S-3*Q)^3
  let y := -28*(T-3)^3
  let c := 7*(143*S^3-828*S^2*Q+1404*S*Q^2-594*Q^3+
    143*T^3-828*T^2+1404*T-594) + 1215*Q*(Q+2)
  let D := -175*S*(5*S-9*Q)^2
  let E := -175*T*(5*T-9)^2
  have hE : (x*U+y*V+c)*U*V + D*V + E*U = 0 := by
    have h₀ : H_cub S Q T 1 U V = 0 := he 0
    unfold x y c D E
    unfold H_cub at h₀
    linear_combination 1701*h₀
  constructor
  · intro h
    have hUV : V = U := by rw [hk,h]; ring
    apply generic_norm_ne (L := L) true
    apply obstructed S Q T a b U V 1 1 (x+y) c (D+E) he (by rw [hUV]; ring)
    suffices hz : U*((x+y)*U^2+c*U+(D+E)) = 0 from (mul_eq_zero.mp hz).resolve_left hu
    rw [hUV] at hE
    linear_combination hE
  · intro h
    have hk0 : k ≠ 0 := fun e => hv1 (by rw [hk,e,zero_mul,add_zero])
    have hz := (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) hk0)
    have hxy : x + k*y = 0 := by
      unfold x y
      linear_combination -28*hz
    have hw : y*V = -x*U + (y- -x) := by
      rw [hk]
      linear_combination (U-1)*hxy
    apply generic_norm_ne (L := L) false
    apply obstructed S Q T a b U V y (-x) (-x*(x+y+c))
      ((x+y)*(x+y+c) - x*D + y*E) (D*(x+y)) he hw
    have he' : (x+y+c)*U*V + D*V + E*U = 0 := by
      linear_combination hE - U*V*hw
    linear_combination y*he' - ((x+y+c)*U+D)*hw

end SymmetricSexticResidual.SheetCalculus

namespace SymmetricSexticResidual.Slope
open K5Field SheetCalculus Lean.Grind.CommRing PolynomialEncoding.SignedExpressions
variable {K : Type*} [Field K] [Algebra K5 K]

theorem lead_ne (a b U V n d : K) (he : ∀ j, E_fn j SL QL TL a b U V = 0)
    (hu : U ≠ 0) (hv1 : V ≠ 1) (hd : d ≠ 0) (h : d*V = n*U+(d-n)) :
    n*(d*(-28*(SL-3*QL)^3)+n*(-28*(TL-3*1)^3)) ≠ 0 := by
  have hk : V = 1+(n/d)*(U-1) := by
    field_simp
    linear_combination h
  have hc := (sheet_slopes a b U V (n/d) he hu hv1 hk).2
  rw [show n*(d*(-28*(SL-3*QL)^3)+n*(-28*(TL-3*1)^3)) =
      7*d^2*slopeLead SL QL TL (n/d) by unfold slopeLead; field_simp; ring]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hd)) hc

open MvPolynomial in
private lemma content_ne : (5*SL-9*QL : K) ≠ 0 ∧ (5*TL-9 : K) ≠ 0 := by
  let φ : Poly4 →+* K := ιL.comp poly4ToK5
  have hi : Function.Injective φ :=
    ιL.injective.comp (k4ToK5.injective.comp (IsFractionRing.injective _ _))
  change 5*φ (X 0)-9*φ (X 1) ≠ 0 ∧ 5*φ (X 2)-9 ≠ 0
  have ha : 5*X 0 - 9*X 1 ≠ (0 : Poly4) := by
    intro e
    have he := congrArg (eval ![(1 : ℂ),0,1,0]) e
    norm_num at he
  have hb : 5*X 2 - 9 ≠ (0 : Poly4) := by
    intro e
    have he := congrArg (eval ![(1 : ℂ),0,1,0]) e
    norm_num at he
  simpa only [map_mul,map_sub,map_ofNat] using
    And.intro ((map_ne_zero_iff φ hi).mpr ha) ((map_ne_zero_iff φ hi).mpr hb)

attribute [local instance] instSubExpr_proposal instPowExprNat_proposal

/-- None of the scalar factors removed outside the determinant vanishes
at a moving slope with nonzero second coordinate. -/
theorem boundary_ne (a b U V n d : K) (he : ∀ j, E_fn j SL QL TL a b U V = 0)
    (hu : U ≠ 0) (hv1 : V ≠ 1) (hd : d ≠ 0) (h : d*V = n*U+(d-n)) :
    ringEval (chart SL QL TL n d) factors.2 ≠ 0 := by
  have hnd : n-d ≠ 0 := by
    apply sub_ne_zero.mpr
    intro e
    subst n
    have hv : V = 1+1*(U-1) := by
      apply mul_left_cancel₀ hd
      linear_combination h
    exact (sheet_slopes a b U V 1 he hu hv1 hv).1 rfl
  have hl := lead_ne a b U V n d he hu hv1 hd h
  have hn := left_ne_zero_of_mul hl
  have ha := right_ne_zero_of_mul hl
  obtain ⟨hc,hp⟩ := content_ne (K := K)
  have hs (z : ℕ → K) (x y : Expr) : ringEval z (x-y) = ringEval z x-ringEval z y := rfl
  have hw (z : ℕ → K) (x : Expr) (m : ℕ) : ringEval z (x^m) = ringEval z x ^ m := rfl
  simp only [factors,ringEval,hs,hw,chart,Nat.cast_ofNat,Int.cast_ofNat]
  rw [_root_.mul_comm (-28*(SL-3*QL : K)^3) d,_root_.mul_comm (-28*(TL-3*1 : K)^3) n]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero _ hd) (pow_ne_zero _ hl)) (pow_ne_zero _ hn))
    (pow_ne_zero _ hnd)) (pow_ne_zero _ ha)) ?_
  simpa using mul_ne_zero (mul_ne_zero (pow_ne_zero 3 (SL_ne (L := K)))
    (pow_ne_zero 12 hc)) (pow_ne_zero 6 hp)

end SymmetricSexticResidual.Slope

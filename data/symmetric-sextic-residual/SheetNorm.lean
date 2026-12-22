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

variable [CharZero K]

theorem map_jet {R B : Type*} [CommRing R] [CommRing B] (φ : R →+* B)
    (u v d l m n s q t w i j k : R) :
    let y := jet u v d l m n s q t w i j k
    (φ y.1,φ y.2.1,φ y.2.2) =
      jet (φ u) (φ v) (φ d) (φ l) (φ m) (φ n) (φ s) (φ q) (φ t) (φ w) (φ i) (φ j) (φ k) := by
  simp only [jet,Matrix.cons_val,map_mul,map_add,map_neg,map_sub,map_ofNat,map_zero]

theorem polars_alt_eq {R : Type*} [CommRing R] (u v s q t w : R) (a b : Fin 4 → R)
    (c f g h : R) :
    polars (fun i j k => splitJet u v s q t w a b c (-j) i k) (v*g) (-(v*f)) (u*h) =
    rawFrameAlt u h f g ![4*(3*a 0*s+a 1*q),4*(2*a 1*s+2*a 2*q),
      4*(a 2*s+3*a 3*q+c),0,0,4*(3*b 0*t+b 1*w)]
      ![2*a 0,2*a 1,2*a 2,2*a 3,0,0,0,0,0,2*b 0] v := by
  ext <;> simp [polars,splitJet,rawFrameAlt,restrict] <;> ring

/-- The incidence equations annihilate the raw numerator before
any division by the pivot, the chart denominator or the leading coefficient. -/
theorem scaled_frames_zero (S Q T a b U V d L : K)
    (he : ∀ j, E_fn j S Q T a b U V = 0) :
    let line := jet (L*U) (d*L*V) d (d*L) (d*L^2) (d^2*L^2) S Q T 1
    (polars line (line 1 0 0).1 (line 0 1 0).1 (line 0 0 1).1).res = 0 ∧
    (polars (fun i j k => line (-j) i k) (line 0 1 0).1 (-(line 1 0 0).1) (line 0 0 1).1).res = 0 := by
  let u := L*U
  let v := d*L*V
  let x := px (7*(d*L)*u) (-28*d*u^2) (175*(d*L^2))
  let y := px (7*(d*L)*v) (-28*v^2) (175*(d^2*L^2))
  let c := 1215*(d*L)*u*1
  let j := splitJet u v S Q T 1 x y c
  have hj : jet u v d (d*L) (d*L^2) (d^2*L^2) S Q T 1 = j := by
    funext i j k
    exact jet_eq ..
  have hz : j a b 1 = (0,0,0) := by
    have ht : j a b 1 = (3402*d^2*L^3*E_fn 1 S Q T a b U V,
        3402*d^2*L^3*E_fn 2 S Q T a b U V,1701*d^2*L^3*E_fn 3 S Q T a b U V) := by
      simp [j,splitJet,u,v,x,y,c,px,E_fn,H_cub]
      exact ⟨by ring,by ring,by ring⟩
    simp only [ht,he 1,he 2,he 3,mul_zero]
  let f := 2*(3*x 0*S^2+2*x 1*S*Q+x 2*Q^2)
  let g := 2*(x 1*S^2+2*x 2*S*Q+3*x 3*Q^2+2*c*(Q+1))
  let h := 2*(3*y 0*T^2+2*y 1*T+y 2*1^2)
  have hf : (j 1 0 0).1 = v*f := by simp only [j,splitJet,f]; ring
  have hg : (j 0 1 0).1 = v*g := by simp only [j,splitJet,g]; ring
  have hh : (j 0 0 1).1 = u*h := by simp only [j,splitJet,h]; ring
  dsimp only
  rw [hj,hf,hg,hh]
  unfold j
  rw [polars_eq,polars_alt_eq]
  simp only [rawFrame,rawFrameAlt,neg_mul]
  refine direction_zero _ _ _ _ a b _ _ ?_ ?_ ?_
  · have h₁ : (j a b 1).1 = 0 := by rw [hz]
    simp only [j,splitJet] at h₁
    simp only [f,g,h]
    linear_combination h₁
  · have h₂ : (j a b 1).2.1 = 0 := by rw [hz]
    simp only [j,splitJet] at h₂
    simp only [restrict,Matrix.cons_val]
    linear_combination 2*h₂
  · have h₃ : (j a b 1).2.2 = 0 := by rw [hz]
    simp only [j,splitJet] at h₃
    simp only [restrict,Matrix.cons_val]
    linear_combination 2*h₃

theorem scaled_frame_zero (S Q T a b U V d L : K)
    (he : ∀ j, E_fn j S Q T a b U V = 0) :
    let line := jet (L*U) (d*L*V) d (d*L) (d*L^2) (d^2*L^2) S Q T 1
    (polars line (line 1 0 0).1 (line 0 1 0).1 (line 0 0 1).1).res = 0 :=
  (scaled_frames_zero S Q T a b U V d L he).1

omit [CharZero K] in
theorem sheet_pivot (S Q T a b U V : K)
    (h : (M_abSQ S Q T a b U V).det ≠ 0) :
    dH_dS S Q U V ≠ 0 ∨ dH_dQ S Q 1 U V ≠ 0 := by
  by_contra! h0
  apply h
  apply Matrix.det_eq_zero_of_row_eq_zero 0
  intro i
  fin_cases i <;> simp [M_abSQ,dE_da,dE_db,dE_dS,dE_dQ,h0.1,h0.2]

end SymmetricSexticResidual.SheetCalculus

namespace SymmetricSexticResidual.Slope
open SheetCalculus

section
variable {R B : Type*} [CommRing R] [CommRing B]

/-- The second picture uses the first frame direction (0,-h,g),
keeping the second direction (-g,f,0). -/
def Compatible (line : R → R → R → R × R × R) (u v z : R) : Prop :=
  let f := (line 1 0 0).1
  let g := (line 0 1 0).1
  let h := (line 0 0 1).1
  (polars line f g h).res = f^6*u^2*v^5*z ∧
  (polars (fun i j k => line (-j) i k) g (-f) h).res = g^6*u^2*v^5*z

theorem jet_quotient (u v d l m n s q t w : R) :
    ∃ z, Compatible (jet u v d l m n s q t w) u v z := by
  let x := px (7*l*u) (-28*d*u^2) (175*m)
  let y := px (7*l*v) (-28*v^2) (175*n)
  let c := 1215*l*u*w
  let j := splitJet u v s q t w x y c
  have hj : jet u v d l m n s q t w = j := by
    funext i j k
    exact jet_eq ..
  let f := 2*(3*x 0*s^2+2*x 1*s*q+x 2*q^2)
  let g := 2*(x 1*s^2+2*x 2*s*q+3*x 3*q^2+2*c*(q+w))
  let h := 2*(3*y 0*t^2+2*y 1*t*w+y 2*w^2)
  have hf : (j 1 0 0).1 = v*f := by simp only [j,splitJet,f]; ring
  have hg : (j 0 1 0).1 = v*g := by simp only [j,splitJet,g]; ring
  have hh : (j 0 0 1).1 = u*h := by simp only [j,splitJet,h]; ring
  dsimp only [Compatible]
  rw [hj,hf,hg,hh]
  unfold j
  rw [polars_eq,polars_alt_eq]
  exact frame_quotient ..

theorem map_compatible (φ : R →+* B) {u v d l m n s q t w z : R}
    (h : Compatible (jet u v d l m n s q t w) u v z) :
    Compatible (jet (φ u) (φ v) (φ d) (φ l) (φ m) (φ n) (φ s) (φ q) (φ t) (φ w))
      (φ u) (φ v) (φ z) := by
  have he := map_jet φ u v d l m n s q t w
  have h₁ (i j k) := congrArg Prod.fst (he i j k)
  have h₂ (i j k) := congrArg (fun x => x.2.1) (he i j k)
  have h₃ (i j k) := congrArg (fun x => x.2.2) (he i j k)
  dsimp only at h₁ h₂ h₃
  have hh := And.intro (congrArg φ h.1) (congrArg φ h.2)
  simpa only [Compatible,polars,Pair.res,h₁,h₂,h₃,map_one,map_zero,map_mul,map_pow,map_add,
    map_sub,map_neg,map_ofNat] using hh

end

variable {K : Type*} [Field K] [CharZero K]

theorem scaled_quotient_zero (S Q T a b U V d L z : K)
    (he : ∀ j, E_fn j S Q T a b U V = 0)
    (hu : U ≠ 0) (hv : V ≠ 0) (hd : d ≠ 0) (hl : L ≠ 0)
    (hm : (M_abSQ S Q T a b U V).det ≠ 0)
    (hz : Compatible (jet (L*U) (d*L*V) d (d*L) (d*L^2) (d^2*L^2) S Q T 1)
      (L*U) (d*L*V) z) : z = 0 := by
  let j := jet (L*U) (d*L*V) d (d*L) (d*L^2) (d^2*L^2) S Q T 1
  have hf : (j 1 0 0).1 = 3402*d^2*L^3*dH_dS S Q U V := by
    simp [j,jet_eq,splitJet,px,dH_dS]
    ring
  have hg : (j 0 1 0).1 = 3402*d^2*L^3*dH_dQ S Q 1 U V := by
    simp [j,jet_eq,splitJet,px,dH_dQ]
    ring
  have h0 := scaled_frames_zero S Q T a b U V d L he
  obtain ⟨h₁,h₂⟩ := hz
  rw [h0.1,hf] at h₁
  rw [h0.2,hg] at h₂
  rcases sheet_pivot _ _ _ _ _ _ _ hm with h | h
  · exact (mul_eq_zero.mp h₁.symm).resolve_left (by simp [h,hd,hl,hu,hv])
  · exact (mul_eq_zero.mp h₂.symm).resolve_left (by simp [h,hd,hl,hu,hv])

end SymmetricSexticResidual.Slope

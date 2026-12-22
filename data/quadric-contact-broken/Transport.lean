import Proposal.Lift
import HodgeTarget

/-! # Three horizontal derivatives and their divergence equations -/

noncomputable section
namespace Contact
open MvPolynomial HodgeTestbed HodgeComputer
abbrev R := AmbientPoly 5

/-- A coordinate derivation, with the product rule exposed for the monomial check. -/
structure Rules (d : R → R) : Prop where
  plus (x y) : d (x+y) = d x + d y
  times (x y) : d (x*y) = d x * y + x * d y
  const (a : ℤ) : d (a : R) = 0

theorem Rules.power {d : R → R} (h : Rules d) (s t x : R) (e : ℕ)
    (hx : s * d x = t * e * x) (a : ℕ) :
    s * d (x^a) = t * (a : R) * e * x^a := by
  induction a with
  | zero =>
    have h1 : d 1 = 0 := by simpa using h.const 1
    simp [h1]
  | succ a ih =>
    rw [pow_succ, h.times, Nat.cast_succ]
    linear_combination x * ih + x^a * hx

theorem Rules.sum {d : R → R} (h : Rules d) (s t : R)
    {α : Type} (xs : List α) (f g : α → R) (he : ∀ i, s*d (f i) = t * g i) :
    s * d (xs.map f).sum = t * (xs.map g).sum := by
  induction xs with
  | nil =>
    have h0 : d 0 = 0 := by simpa using h.const 0
    simp [h0]
  | cons x xs ih => simp only [List.map_cons, List.sum_cons,h.plus,mul_add,he,ih]

theorem Rules.action {d : R → R} (h : Rules d) (s t : R) (p : Point R)
    (ei ej ek el em : ℕ)
    (hi : s * d p.s = t * ei * p.s)
    (hj : s * d p.t = t * ej * p.t)
    (hk : s * d p.r = t * ek * p.r)
    (hl : s * d p.c = t * el * p.c)
    (hm : s * d p.d = t * em * p.d)
    (w : Weight) (hw : ∀ r, w r = r.i*ei + r.j*ej + r.k*ek + r.l*el + r.m*em)
    (u : Table) :
    s * d (poly p u) = t * poly p u w := by
  apply h.sum
  rintro ⟨n,rs⟩
  apply h.sum
  intro r
  dsimp only [term,one]
  rw [hw]
  simp only [Nat.cast_one,mul_one,h.times,h.const,Nat.cast_add,Nat.cast_mul]
  linear_combination
    (r.coeff:R)*p.t^r.j*p.r^r.k*p.c^r.l*p.d^r.m * h.power s t _ _ hi r.i +
    (r.coeff:R)*p.s^r.i*p.r^r.k*p.c^r.l*p.d^r.m * h.power s t _ _ hj r.j +
    (r.coeff:R)*p.s^r.i*p.t^r.j*p.c^r.l*p.d^r.m * h.power s t _ _ hk r.k +
    (r.coeff:R)*p.s^r.i*p.t^r.j*p.r^r.k*p.d^r.m * h.power s t _ _ hl r.l +
    (r.coeff:R)*p.s^r.i*p.t^r.j*p.r^r.k*p.c^r.l * h.power s t _ _ hm r.m

def pair (a b : R) (i j : Fin 6) (p : R) : R :=
  a*pderiv i p + b*pderiv j p

theorem pair_rules (a b : R) (i j : Fin 6) : Rules (pair a b i j) := by
  constructor
  · intro x y; simp only [pair,map_add]; ring
  · intro x y; simp only [pair,pderiv_mul]; ring
  · intro z; rw [← map_intCast (C : ℂ →+* R) z]; simp [pair]

def U := pair (X 0) (-X 3) 0 3
def V := pair (-X 3) (X 0) 0 3
def E := pair (X 2) (X 5) 2 5
def p : Point R := ⟨2*(X 0^2+X 3^2),4*X 0*X 3,X 1*X 4,X 2,X 5⟩
def δ : R := X 0^2-X 3^2

theorem action_U (u : Table) : p.s * U (poly p u) = 4*δ*poly p u Row.i := by
  apply Rules.action (pair_rules _ _ _ _) _ _ _ 1 0 0 0 0
  · simp [p,pair,δ]; ring
  · simp [p,pair]; right; ring
  · simp [p,pair]
  · simp [p,pair]
  · simp [p,pair]
  · intro r; simp

theorem action_V (u : Table) : p.t * V (poly p u) = 4*δ*poly p u Row.j := by
  apply Rules.action (pair_rules _ _ _ _) _ _ _ 0 1 0 0 0
  · simp [p,pair]; ring
  · simp [p,pair,δ]; ring
  · simp [p,pair]
  · simp [p,pair]
  · simp [p,pair]
  · intro r; simp

theorem action_E (u : Table) : E (poly p u) = poly p u e := by
  rw [← one_mul (E _),← one_mul (poly p u e)]
  apply Rules.action (pair_rules _ _ _ _) _ _ _ 0 0 0 1 1
  all_goals simp [p,pair,e]

theorem action_E_plus (u : Table) :
    E (poly p u) + 2 * poly p u = poly p u (fun r => e r+2) := by
  rw [action_E]
  have aux (rs : List Row) :
      (rs.map (term p e)).sum + 2 * (rs.map (term p one)).sum =
      (rs.map (term p (fun r => e r+2))).sum := by
    induction rs with
    | nil => simp
    | cons r rs ih =>
      simp only [List.map_cons,List.sum_cons,term,Nat.cast_add,Nat.cast_ofNat,one,Nat.cast_one] at ih ⊢
      linear_combination ih
  induction u with
  | nil => simp [poly]
  | cons a u ih =>
    simp only [poly,List.map_cons,List.sum_cons] at ih ⊢
    linear_combination ih + aux (rows a.2)

def field (b c t : R) : Fin 6 → R :=
  ![X 1^2*(X 0*b-X 3*c),0,2*X 1^2*δ*X 2*t,
    X 1^2*(-X 3*b+X 0*c),0,2*X 1^2*δ*X 5*t]

theorem direction (b c t q : R) :
    directional q (field b c t) = X 1^2*(b*U q + c*V q + 2*δ*t*E q) := by
  simp [directional,field,Fin.sum_univ_six,E,U,V,pair]
  ring

theorem field_div (b c t : R) :
    divergence (field b c t) = X 1^2*(U b+V c+2*δ*(E t+2*t)) := by
  simp [divergence,field,Fin.sum_univ_six,E,U,V,pair,δ]
  ring

open HodgeSubmission in
theorem action_F :
    28*U F = δ*fs p ∧ 28*V F = δ*ft p ∧ 56*E F = fz p := by
  have ha : 7*(C (1/7 : ℂ):R) = 1 := by
    rw [← map_ofNat (C : ℂ →+* R) 7,← map_mul]
    norm_num
  simp only [one_div] at ha
  refine ⟨?_,?_,?_⟩
  · simp [U,pair,F,δ,fs,p]
    ring
  · simp [V,pair,F,δ,ft,p]
    linear_combination 20*(X 0^2-X 3^2)*X 1*X 4*(X 2^2+2*X 5^2)*ha
  · simp [E,pair,F,fz,p]
    linear_combination 80*X 0*X 3*X 1*X 4*(X 2^2+2*X 5^2)*ha

end Contact

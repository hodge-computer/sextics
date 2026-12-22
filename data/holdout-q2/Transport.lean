import Proposal.Endpoint
import HodgeTarget

/-! # Three horizontal derivatives and their divergence equations -/

noncomputable section
namespace Endpoint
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

theorem Rules.action {d : R → R} (h : Rules d) (s t : R) (p : Coord R)
    (em en ej el ek : ℕ)
    (hm : s * d p.m = t * em * p.m)
    (hn : s * d p.n = t * en * p.n)
    (hj : s * d p.j = t * ej * p.j)
    (hl : s * d p.l = t * el * p.l)
    (hk : s * d p.k = t * ek * p.k)
    (w : Weight) (hw : ∀ n r, w n r = r.m*em + n*en + r.j*ej + r.l*el + r.k*ek)
    (u : Table) :
    s * d (poly p u) = t * poly p u w := by
  apply h.sum
  rintro ⟨n,rs⟩
  apply h.sum
  intro r
  dsimp only [term, one]
  rw [hw]
  simp only [Nat.cast_one,mul_one,h.times,h.const,Nat.cast_add,Nat.cast_mul]
  linear_combination
    (r.c:R)*p.n^n*p.j^r.j*p.l^r.l*p.k^r.k * h.power s t _ _ hm r.m +
    (r.c:R)*p.m^r.m*p.j^r.j*p.l^r.l*p.k^r.k * h.power s t _ _ hn n +
    (r.c:R)*p.m^r.m*p.n^n*p.l^r.l*p.k^r.k * h.power s t _ _ hj r.j +
    (r.c:R)*p.m^r.m*p.n^n*p.j^r.j*p.k^r.k * h.power s t _ _ hl r.l +
    (r.c:R)*p.m^r.m*p.n^n*p.j^r.j*p.l^r.l * h.power s t _ _ hk r.k

def pair (a b : R) (i j : Fin 6) (p : R) : R :=
  a*pderiv i p + b*pderiv j p

theorem pair_rules (a b : R) (i j : Fin 6) : Rules (pair a b i j) := by
  constructor
  · intro x y; simp only [pair,map_add]; ring
  · intro x y; simp only [pair,pderiv_mul]; ring
  · intro z; rw [← map_intCast (C : ℂ →+* R) z]; simp [pair]

def E := pair (X 1) (X 4) 1 4
def U := pair (X 2) (-X 5) 2 5
def V (k : ℂ) := pair (-2*C k*X 5) (2*(C k)^2*X 2) 2 5

def coordinates (k : ℂ) : Coord R :=
  ⟨X 2^2+(C k)^2*X 5^2, C k*X 2*X 5, X 0^3*X 3*X 1*X 4,
    X 1^6+X 4^6, (C k)^2*X 1^3*X 4⟩
def delta (k : ℂ) : R := X 2^2-(C k)^2*X 5^2
def common : R := X 0^3*X 3^3*X 1^2*X 4^2

theorem action_E (k : ℂ) (u : Table) :
    E (poly (coordinates k) u) = 2 * poly (coordinates k) u ab := by
  rw [← one_mul (E _)]
  apply Rules.action (pair_rules _ _ _ _) 1 2 _ 0 0 1 3 2
  · simp [coordinates, pair]
  · simp [coordinates, pair]
  · simp [coordinates, pair]; ring
  · simp [coordinates, pair]; ring
  · simp [coordinates, pair]; ring
  · intro n r; simp [ab]; ring

theorem action_U (k : ℂ) (u : Table) :
    (coordinates k).m * U (poly (coordinates k) u) = 2*delta k * poly (coordinates k) u cm := by
  apply Rules.action (pair_rules _ _ _ _) _ _ _ 1 0 0 0 0
  · simp [coordinates, pair,delta]; ring
  · simp [coordinates, pair]; right; ring
  · simp [coordinates, pair]
  · simp [coordinates, pair]
  · simp [coordinates, pair]
  · intro n r; simp [cm]

theorem action_V (k : ℂ) (h : (C k : R)^3 = 1) (u : Table) :
    (coordinates k).n * V k (poly (coordinates k) u) = 2*delta k * poly (coordinates k) u cn := by
  apply Rules.action (pair_rules _ _ _ _) _ _ _ 0 1 0 0 0
  · simp [coordinates, pair]; right
    linear_combination 4*C k*X 5*X 2*h
  · simp [coordinates, pair,delta]
    linear_combination 2*C k*X 2*X 5*X 2^2*h
  · simp [coordinates, pair]
  · simp [coordinates, pair]
  · simp [coordinates, pair]
  · intro n r; simp [cn]

def field (k z : ℂ) (a b u : R) : Fin 6 → R :=
  ![0, C z*common*delta k*a*X 1,
    C z*common*(b*X 2-2*C k*u*X 5),
    0, C z*common*delta k*a*X 4,
    C z*common*(-b*X 5+2*(C k)^2*u*X 2)]

theorem field_direction (k z : ℂ) (a b u P : R) :
    directional P (field k z a b u) =
    C z*common*(delta k*a*E P+b*U P+u*V k P) := by
  simp [directional,field,Fin.sum_univ_six,E,U,V,pair]
  ring

theorem field_div (k z : ℂ) (a b u : R) :
    divergence (field k z a b u) =
    C z*common*(6*delta k*a + delta k*E a + U b + V k u) := by
  simp [divergence,field,Fin.sum_univ_six,E,U,V,pair,common,delta]
  ring

open HodgeSubmission in
theorem action_F (k : ℂ) (h : (C k : R)^3 = 1) :
    E F = 2*((coordinates k).j+3*(coordinates k).l+2*(coordinates k).k*(coordinates k).n) ∧
    U F = 2*delta k*(3*(coordinates k).m^2 - 3*(coordinates k).n^2) ∧
    V k F = 2*delta k*((coordinates k).k - 6*(coordinates k).m*(coordinates k).n) := by
  refine ⟨?_,?_,?_⟩
  · simp [E,pair,F,coordinates]
    linear_combination -4*X 1^3*X 4*X 2*X 5*h
  · simp [U,pair,F,coordinates,delta]
    linear_combination 6*((C k)^3+1)*X 5^6*h
  · simp [V,pair,F,coordinates,delta]
    linear_combination (2*C k*X 5^2*X 4*X 1^3 -12*(C k)^2*X 2*X 5^5)*h

end Endpoint

import Proposal.SeedMatrix
import HodgeComputer.Constructions.PolynomialEncoding.PolyOps
import HodgeComputer.Constructions.ResidueCalculus.FiniteDifferentials
import HodgeComputer.Constructions.ResidueCalculus.PolynomialCalculus

/-!
# The weighted Weierstrass polynomial and its exact modular seed

A polynomial expression is evaluated in arbitrary rings and by the shared
dense coefficient backend. Partial derivatives commute with evaluation
in the sense of the chain rule below.
-/

noncomputable section
namespace CycleWeierstrass

open Polynomial
open PolynomialEncoding.PolyOps PolynomialEncoding.KroneckerCheck

inductive Term where
  | lit (n : ℕ)
  | coord (k : Fin 5)
  | param
  | deform
  | plus (a b : Term)
  | minus (a b : Term)
  | times (a b : Term)

namespace Term

instance (n : ℕ) : OfNat Term n := ⟨lit n⟩
instance : Add Term := ⟨plus⟩
instance : Sub Term := ⟨minus⟩
instance : Mul Term := ⟨times⟩

def power (a : Term) : ℕ → Term
  | 0 => 1
  | n + 1 => times (power a n) a

instance : Pow Term ℕ := ⟨power⟩

variable {R : Type*} [CommRing R]

def value (v h : R) (f : Fin 5 → R) : Term → R
  | lit n => (n : R)
  | coord k => f k
  | param => v
  | deform => h
  | plus a b => value v h f a + value v h f b
  | minus a b => value v h f a - value v h f b
  | times a b => value v h f a * value v h f b

def partialAt (j : Fin 5) : Term → Term
  | lit _ | param | deform => 0
  | coord k => if k = j then 1 else 0
  | plus a b => plus (partialAt j a) (partialAt j b)
  | minus a b => minus (partialAt j a) (partialAt j b)
  | times a b => plus (times (partialAt j a) b) (times a (partialAt j b))

theorem value_pow (v h : R) (f : Fin 5 → R) (a : Term) (n : ℕ) :
    value v h f (a^n) = value v h f a ^ n := by
  change value v h f (power a n) = _
  induction n with
  | zero => simp [power, show (1 : Term) = lit 1 from rfl, value]
  | succ n ih => rw [power, value, ih, pow_succ]

theorem value_map {S : Type*} [CommRing S] (g : R →+* S) (v h : R)
    (f : Fin 5 → R) (a : Term) :
    g (value v h f a) = value (g v) (g h) (fun k => g (f k)) a := by
  induction a <;> simp_all [value]

theorem value_deriv (D : Derivation ℤ R R) (v h : R) (f : Fin 5 → R)
    (j : Fin 5) (z : R) (hv : D v = 0) (hh : D h = 0)
    (hf : ∀ k, D (f k) = if k = j then z else 0) (a : Term) :
    D (value v h f a) = value v h f (partialAt j a) * z := by
  induction a with
  | lit n => simp [value, partialAt, show (0 : Term) = lit 0 from rfl]
  | param => simp [value, partialAt, show (0 : Term) = lit 0 from rfl, hv]
  | deform => simp [value, partialAt, show (0 : Term) = lit 0 from rfl, hh]
  | coord k =>
    by_cases hk : k = j <;> simp [partialAt, value, hk, hf,
      show (0 : Term) = lit 0 from rfl, show (1 : Term) = lit 1 from rfl]
  | plus a b ha hb => rw [value, map_add, ha, hb, partialAt, value, add_mul]
  | minus a b ha hb => rw [value, map_sub, ha, hb, partialAt, value, sub_mul]
  | times a b ha hb =>
    rw [value, Derivation.leibniz, ha, hb, partialAt, value, value, value,
      smul_eq_mul, smul_eq_mul]
    ring

def dense (v : K) (f : Fin 5 → List K) : Term → List K
  | lit n => [(n : K)]
  | coord k => f k
  | param => [v]
  | deform => [0]
  | plus a b => uAdd (ringOps K) (dense v f a) (dense v f b)
  | minus a b => uSub (ringOps K) (dense v f a) (dense v f b)
  | times a b => uMul (ringOps K) (dense v f a) (dense v f b)

theorem value_dense (v : K) (f : Fin 5 → List K) (a : Term) :
    value (C v) 0 (fun k => evalUPoly (f k)) a = evalUPoly (dense v f a) := by
  induction a <;> simp_all [value, dense, evalUPoly_uAdd, evalUPoly_uSub, evalUPoly_uMul,
    evalUPoly]

end Term

open Term

/-- 20736 times the physical equation in the order p, q, m, X, Y. -/
def model : Term :=
  let p := coord 0
  let q := coord 1
  let m := coord 2
  let x := coord 3
  let y := coord 4
  let v := param
  let a := p^6 + m^2
  let b := q^6 + m^2
  let c := 1 + v^6
  let d := m*p*q
  let e := q^3*v
  let h := p*v
  let p8 := m*(a*e^2*h + b*d*h^2 + c*d^2*e)
  let q8 := 4*a^2*c*e^3 + 4*a*b^2*h^3 + 6*a*b*c*d*e*h + 4*b*c^2*d^3
  let t := deform
  let w := 256*(x^3-y^2) + 32*p8*x - 1728*a^2*b^2*c^2 - 8*m*q8 + m^2*d^2*e^2*h^2
  81*w + t*(93312*a*b*c - 1296*m*d*e*h)*x - 432*x*t^4 +
    2592*t*m*(a*b*e*h^2 + a*c*d*e^2 + b*c*d^2*h) - 216*t^2*p8 +
    t^3*(12960*a*b*c + 108*m*d*e*h) + 24*t^6

def seedTable : Fin 5 → List K := ![
  [4,0,0],
  [2,4,3],
  [3,3,0,4,4,1,4],
  [3,4,4,3,1,2,1,3,2,4,4,0,4,3,3,3,2],
  [3,4,0,3,4,2,4,3,4,3,3,1,4,0,2,4,3,2,0,1,0,3,3,4,0]]

def seedCurve (k : Fin 5) : Polynomial K := evalUPoly (seedTable k)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem dense_seed : dense 1 seedTable model = List.replicate 49 0 := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
theorem dense_gradient : ∀ k, dense 1 seedTable (partialAt k model) = gradTable k ++
    List.replicate (49 - (gradTable k).length) 0 := by
  decide +kernel

theorem seed_incidence : value (C (1 : K)) 0 seedCurve model = 0 := by
  rw [show seedCurve = (fun k => evalUPoly (seedTable k)) from rfl, value_dense, dense_seed]
  have h (n : ℕ) : evalUPoly (List.replicate n (0 : K)) = 0 := by
    induction n <;> simp_all [List.replicate_succ, evalUPoly]
  exact h 49

theorem seed_gradient (k : Fin 5) :
    value (C (1 : K)) 0 seedCurve (partialAt k model) = evalUPoly (gradTable k) := by
  rw [show seedCurve = (fun k => evalUPoly (seedTable k)) from rfl, value_dense, dense_gradient]
  have h (l : List K) (n : ℕ) :
      evalUPoly (l ++ List.replicate n 0) = evalUPoly l := by
    induction l with
    | nil => induction n <;> simp_all [List.replicate_succ, evalUPoly]
    | cons hd tl ih => simp [evalUPoly, ih]
  exact h _ _

end CycleWeierstrass

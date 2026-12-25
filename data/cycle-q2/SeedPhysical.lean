import Proposal.SeedLift

/-!
# The moving short Weierstrass equation over the characteristic-zero field

The integral model differs from the physical equation by the factor 20736.
The finite-field test prime is 5.
-/
noncomputable section
namespace CycleWeierstrass

open Polynomial Term ReflectionCoupledFano

section RingFormula

variable {R : Type*} [CommRing R] (v t : R) (f : Fin 5 → R)

private theorem value_add (a b : Term) :
    value v t f (a+b) = value v t f a + value v t f b := rfl
private theorem value_sub (a b : Term) :
    value v t f (a-b) = value v t f a - value v t f b := rfl
def integral (p q m x y : R) : R :=
  let a := p^6 + m^2
  let b := q^6 + m^2
  let c := 1 + v^6
  let d := m*p*q
  let e := q^3*v
  let h := p*v
  let p8 := m*(a*e^2*h + b*d*h^2 + c*d^2*e)
  let q8 := 4*a^2*c*e^3 + 4*a*b^2*h^3 + 6*a*b*c*d*e*h + 4*b*c^2*d^3
  let w := 256*(x^3-y^2) + 32*p8*x - 1728*a^2*b^2*c^2 - 8*m*q8 + m^2*d^2*e^2*h^2
  81*w + t*(93312*a*b*c - 1296*m*d*e*h)*x - 432*x*t^4 +
    2592*t*m*(a*b*e*h^2 + a*c*d*e^2 + b*c*d^2*h) - 216*t^2*p8 +
    t^3*(12960*a*b*c + 108*m*d*e*h) + 24*t^6

theorem model_formula :
    value v t f model = integral v t (f 0) (f 1) (f 2) (f 3) (f 4) := by
  simp only [model, value_add, value_sub, value_pow,
    value, integral, Nat.cast_ofNat, Nat.cast_one]

end RingFormula

variable {L : Type*} [Field L] [CharZero L]

def physical (v t p q m x y : L) : L :=
  let a := p^6 + m^2
  let b := q^6 + m^2
  let c := 1 + v^6
  let d := m*p*q/2
  let e := q^3*v/2
  let f := p*v/2
  let s := m*(a*e^2*f + b*d*f^2 + c*d^2*e)
  let b6 := -(27*a^2*b^2*c^2 + m*(4*a^2*c*e^3 + 4*a*b^2*f^3 +
    6*a*b*c*d*e*f + 4*b*c^2*d^3) - m^2*d^2*e^2*f^2)/4
  let i4 := s + t*(9*a*b*c-m*d*e*f)/2 - t^4/48
  let i6 := b6 + t*m*(a*b*e*f^2 + a*c*d*e^2 + b*c*d^2*f) - t^2*s/12 +
    t^3*(5*a*b*c/8 + m*d*e*f/24) + t^6/864
  x^3 + i4*x + i6 - y^2

set_option maxHeartbeats 4000000 in
theorem integral_physical (v t p q m x y : L) :
    integral v t p q m x y = 20736 * physical v t p q m x y := by
  unfold integral physical
  ring

/-- Every evaluation of the generic path over a characteristic-zero field
lies on the required physical level. -/
theorem physical_level {R : Type*} [CommRing R] (g : System →+* R)
    (hg : ∀ i, g (equations i) = 0) (φ : Polynomial R →+* L) :
    physical (φ (C (g vParam))) (φ (C (g hParam)))
      (φ (family g 0)) (φ (family g 1)) (φ (family g 2)) (φ (family g 3))
      (φ (family g 4)) = φ (C (g level)) := by
  have h := congrArg φ (full_equation g hg)
  rw [value_map, model_formula, integral_physical, map_mul, map_mul,
    map_ofNat, map_ofNat] at h
  exact mul_left_cancel₀ (by norm_num : (20736 : L) ≠ 0) h

/-- The coefficient-level data retained after the arithmetic lift. -/
theorem family_endpoints {R : Type*} [CommRing R] (g : System →+* R) :
    (family g 0).coeff 0 = 4 + g (parameter 0) ∧
    (family g 1).coeff 0 = 2 + g (parameter 1) ∧
    (family g 2).coeff 0 = 3 ∧
    (family g 3).coeff 0 = 3 + g (parameter 2) ∧
    (family g 2).coeff 1 = g (MvPolynomial.X 4) := by
  have h (k : Fin 5) (hk : k ≠ 4) :
      (family g k).coeff 0 = (((seedTable k).getD 0 0).val : R) + g (displacement k) := by
    rw [family, coeff_map, path_start _ hk, map_add, map_natCast]
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]
  refine ⟨rfl, rfl, ?_, rfl, ?_⟩
  · rw [show displacement 2 = 0 from rfl, map_zero, add_zero]
    rfl
  · rw [family, coeff_map, path_slope]

end CycleWeierstrass

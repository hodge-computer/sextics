import Proposal.DelPezzo
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Lifting a simple jet at 5

Adapt the six-jet system of `cyclic-triple-fano` to the resolvent.
All six Taylor equations, including the prescribed linear perturbation,
admit a simple solution. There are no auxiliary coefficients.
Use the arithmetic lifting argument of `fqlx` in `reflection-coupled-fano`.
Prepared with OpenAI Codex assistance.
-/

noncomputable section
namespace TripleDeckDP
open ResidueCalculus Polynomial

namespace Jets

section Equations

variable {R L : Type} [CommRing R] [CommRing L]

def equations (k : Fin 5 → R) (y : R) (v : Fin 3 → R) (i : I) :
    MvPolynomial I R :=
  (path (fun j => MvPolynomial.C (k j)) (MvPolynomial.C y)
    (fun j => MvPolynomial.C (v j)) MvPolynomial.X).coeff (i.val+1)

theorem partial_equations (k : Fin 5 → R) (y : R) (v : Fin 3 → R) (i j : I) :
    MvPolynomial.pderiv j (equations k y v i) =
      J (fun l => MvPolynomial.C (k l)) (MvPolynomial.C y)
        (fun l => MvPolynomial.C (v l)) MvPolynomial.X i j := by
  have hc (a : R) : integerPartial j (MvPolynomial.C a) = 0 := integerPartial_C _ _
  have h := motion_row (integerPartial j) (fun l => MvPolynomial.C (k l))
    (MvPolynomial.C y) (fun l => MvPolynomial.C (v l)) MvPolynomial.X
    (fun _ => hc _) (hc _) i
  change MvPolynomial.pderiv j (equations k y v i) =
    (∑ l, J (fun m => MvPolynomial.C (k m)) (MvPolynomial.C y)
        (fun m => MvPolynomial.C (v m)) MvPolynomial.X i l *
        MvPolynomial.pderiv j (MvPolynomial.X l)) +
      _ * MvPolynomial.pderiv j (MvPolynomial.C (v 0)) +
      _ * MvPolynomial.pderiv j (MvPolynomial.C (v 1)) +
      _ * MvPolynomial.pderiv j (MvPolynomial.C (v 2)) at h
  simpa [Pi.single_apply] using h

theorem eval_equations (k : Fin 5 → R) (y : R) (v : Fin 3 → R)
    (f : R →+* L) (u : I → L) (i : I) :
    MvPolynomial.eval₂Hom f u (equations k y v i) =
      (path (fun j => f (k j)) (f y) (fun j => f (v j)) u).coeff (i.val+1) := by
  rw [equations, ← coeff_map]
  simp [path, form, ca, cs, cz]

theorem eval_jacobian (k : Fin 5 → R) (y : R) (v : Fin 3 → R)
    (f : R →+* L) (u : I → L) :
    (fun i j : I => MvPolynomial.eval₂Hom f u (MvPolynomial.pderiv i (equations k y v j))) =
      (J (fun l => f (k l)) (f y) (fun l => f (v l)) u).transpose := by
  funext i j
  rw [partial_equations, Matrix.transpose_apply]
  unfold J jac
  rw [← coeff_map]
  fin_cases i <;> simp [columns, ga, gs, gz, da, ds, dz, ca, cs, cz]

end Equations

abbrev SeedField := ZMod 5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

section Seed

def seed : I → SeedField := ![1,2,2,1,1,2]
def seedV : Fin 3 → SeedField := ![0,2,3]
def seedK : Fin 5 → SeedField := ![0,1,0,0,0]

private theorem five_zero : (5 : Polynomial SeedField) = 0 := by
  simpa only [map_ofNat, map_zero] using
    congrArg (C : SeedField →+* Polynomial SeedField) (by decide : (5 : SeedField) = 0)

private theorem seed_path : path seedK 0 seedV seed = 17 := by
  have h : path seedK 0 seedV seed - 17 =
      5 * (3*X^6 + 6*X^5 + 11*X^4 + 14*X^3 + 11*X^2 + 6*X) := by
    simp [path, form, ca, cs, cz, seedK, seedV, seed, Polynomial.C_ofNat]
    ring
  rw [five_zero, zero_mul] at h
  exact sub_eq_zero.mp h

private def seedMatrix : Matrix I I SeedField :=
  !![0,2,0,1,0,0;
     0,4,2,2,1,0;
     0,1,4,2,2,1;
     1,4,1,4,2,2;
     1,3,4,0,4,2;
     2,0,3,0,0,4]

private def seedInverse : Matrix I I SeedField :=
  !![0,2,3,0,3,4;
     2,1,0,4,4,1;
     1,4,0,4,2,2;
     2,3,0,2,2,3;
     1,3,0,2,1,1;
     3,1,1,2,2,3]

private theorem seed_inverse : seedMatrix * seedInverse = 1 := by decide +kernel

private theorem seed_J : J seedK 0 seedV seed = seedMatrix := by
  have ha : ga seedK 0 seedV seed = 12*X^5 + 6*X^4 + 6*X^3 := by
    simp [Polynomial.C_ofNat, ga, da, seedK, seedV, seed, ca, cs, cz]
    ring
  have hs : gs seedK 0 seedV seed = 13*X^4 + 24*X^3 + 36*X^2 + 24*X + 12 := by
    simp [Polynomial.C_ofNat, gs, ds, seedK, seedV, seed, ca, cs, cz]
    ring
  have hz : gz seedK 0 seedV seed = 4*X^3 + 2*X^2 + 2*X + 6 := by
    simp [Polynomial.C_ofNat, gz, dz, seedK, seedV, seed, ca, cs, cz]
    ring
  unfold J
  rw [ha, hs, hz]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [jac, columns, seedMatrix, coeff_mul_X_pow', coeff_mul_X, coeff_X_pow,
      coeff_add, coeff_X, coeff_ofNat_zero, coeff_ofNat_succ] <;> decide

theorem lift_nonempty {R : Type} [CommRing R] (k : Fin 5 → R) (y : R) (v : Fin 3 → R)
    (f : R →+* SeedField) (hk : (fun i => f (k i)) = seedK) (hy : f y = 0)
    (hv : (fun i => f (v i)) = seedV) :
    Nontrivial (SquareEtaleRing (equations k y v)) := by
  let : Algebra R SeedField := f.toAlgebra
  apply square_system_jacobian_nontrivial (equations k y v) seed
  · intro i
    change MvPolynomial.eval₂Hom f seed (equations k y v i) = 0
    rw [eval_equations, hk, hy, hv, seed_path]
    simp
  · change IsUnit (Matrix.det (fun i j : I =>
      MvPolynomial.eval₂Hom f seed (MvPolynomial.pderiv i (equations k y v j))))
    rw [eval_jacobian, hk, hy, hv, Matrix.det_transpose, seed_J]
    exact Matrix.isUnit_det_of_right_inverse seed_inverse

end Seed

/-- The two independent parameters are h and the labelled conic slope d. -/
def coefficients {K : Type} [Field K] (h d : K) : Fin 5 → K :=
  ![5/7, 1-(d+d⁻¹)*h^3, (5/7 : K)^2*d^2/(1-d^2)^2,
    -((5/7 : K)^2*d*(1+d^2)/(1-d^2)^2), (5/7 : K)^2*d^2/(1-d^2)^2]

def integralCoefficients {R : Type} [CommRing R] (h d s : R) : Fin 5 → R :=
  ![5*d*(1-d^2)*s, 1-7*(d^2+1)*(1-d^2)*s*h^3,
    25*d^4*s^2, -(25*d^3*(1+d^2)*s^2), 25*d^4*s^2]

def den {R : Type} [CommRing R] (d : R) := 7*d*(1-d^2)

private theorem coefficients_eq {K : Type} [Field K] (h d : K) (hd : den d ≠ 0) :
    integralCoefficients h d (den d)⁻¹ = coefficients h d := by
  unfold den at *
  have h7 := left_ne_zero_of_mul (left_ne_zero_of_mul hd)
  have hd' := right_ne_zero_of_mul (left_ne_zero_of_mul hd)
  have ha := right_ne_zero_of_mul hd
  funext i
  fin_cases i <;> simp [integralCoefficients, coefficients] <;> field_simp <;> ring_nf <;> simp

abbrev Params := MvPolynomial I ℤ
def denom : Params := den (MvPolynomial.X 5)
abbrev Base := Localization.Away denom
def coord (i : I) : Base := algebraMap Params Base (MvPolynomial.X i)

def coeffs : Fin 5 → Base :=
  integralCoefficients (coord 4) (coord 5) (IsLocalization.Away.invSelf (S := Base) denom)

def point : Fin 3 → Base := ![coord 0, coord 2, coord 3]

def system := equations coeffs (coord 1) point

section Maps

variable {K : Type} [Field K]

def baseMap (x : I → K) : Params →+* K := MvPolynomial.eval₂Hom (Int.castRingHom K) x

private theorem denom_eq (x : I → K) : baseMap x denom = den (x 5) := by
  simp [baseMap, denom, den]

def lift (x : I → K) (hd : den (x 5) ≠ 0) : Base →+* K :=
  IsLocalization.Away.lift denom (g := baseMap x)
    (isUnit_iff_ne_zero.mpr (by rw [denom_eq]; exact hd))

theorem lift_eq (x : I → K) (hd : den (x 5) ≠ 0) (a : Params) :
    lift x hd (algebraMap Params Base a) = baseMap x a :=
  IsLocalization.Away.lift_eq _ _ _

theorem lift_injective (x : I → K) (hd : den (x 5) ≠ 0)
    (hi : Function.Injective (baseMap x)) : Function.Injective (lift x hd) := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq
    (Submonoid.powers denom) (lift x hd)).mpr
  intro a b
  constructor
  · exact congrArg (lift x hd)
  · rw [lift_eq, lift_eq]
    exact fun h => congrArg _ (hi h)

theorem lift_coord (x : I → K) (hd : den (x 5) ≠ 0) (i : I) :
    lift x hd (coord i) = x i := by
  rw [coord, lift_eq]
  simp [baseMap]

theorem lift_point (x : I → K) (hd : den (x 5) ≠ 0) :
    (fun j => lift x hd (point j)) = ![x 0, x 2, x 3] := by
  funext i
  fin_cases i <;> simp [point, lift_coord]

theorem lift_coeffs (x : I → K) (hd : den (x 5) ≠ 0) :
    (fun j => lift x hd (coeffs j)) = coefficients (x 4) (x 5) := by
  have h := congrArg (lift x hd) (IsLocalization.Away.mul_invSelf (S := Base) denom)
  rw [map_mul, lift_eq, denom_eq, map_one] at h
  have hh : lift x hd (IsLocalization.Away.invSelf (S := Base) denom) = (den (x 5))⁻¹ := by
    exact (mul_left_cancel₀ hd) (h.trans (mul_inv_cancel₀ hd).symm)
  rw [← coefficients_eq _ _ hd]
  funext j
  fin_cases j <;> simp [coeffs, integralCoefficients, lift_coord, hh, _root_.map_ofNat]

end Maps

def origin : I → SeedField := ![0,0,2,3,0,2]

private theorem origin_good : den (origin 5) ≠ 0 := by decide

theorem nonempty_seed : Nontrivial (SquareEtaleRing system) := by
  apply lift_nonempty coeffs (coord 1) point (lift origin origin_good)
  · rw [lift_coeffs]
    funext i
    have h5 : (5 : SeedField) = 0 := by decide
    fin_cases i <;> simp [coefficients, origin, seedK, h5]
  · rw [lift_coord]
    rfl
  · rw [lift_point]
    rfl

end Jets

open Jets in
/-- A finite extension carrying all six deformation equations for the
resolvent at an independent endpoint (x,y,z,t,h,d). -/
theorem lifted {K : Type} [Field K] [CharZero K] (x : I → K)
    (hd : den (x 5) ≠ 0) (hi : Function.Injective (baseMap x)) {P : Prop}
    (solve : ∀ (L : Type) [Field L] [CharZero L] [Algebra K L]
      [Module.Finite K L] [Algebra.IsSeparable K L] (u : I → L),
      let f := algebraMap K L
      let k := fun i => f (coefficients (x 4) (x 5) i)
      let v := ![f (x 0), f (x 2), f (x 3)]
      (∀ i : I, (path k (f (x 1)) v u).coeff (i.val+1) = 0) →
        IsUnit (J k (f (x 1)) v u).det → P) : P := by
  let : Algebra Base K := (Jets.lift x hd).toAlgebra
  have hin : Function.Injective (algebraMap Base K) := lift_injective x hd hi
  let := nonempty_seed
  obtain ⟨M, hm, hfin, hsep, heq, hj⟩ := squareGeneric_exists_fieldFactor system hin
  let L := (SquareGenericAlgebra K system) ⧸ M
  let : Field L := Ideal.Quotient.field M
  let : CharZero L := charZero_of_injective_ringHom (f := algebraMap K L)
    (algebraMap K L).injective
  let u : I → L := squareGenericCoordinates system M
  let f := algebraMap K L
  have hg (p : Base) : algebraMap Base L p = f (Jets.lift x hd p) :=
    (IsScalarTower.algebraMap_apply Base K L p).symm
  have hk : (fun i => algebraMap Base L (coeffs i)) =
      (fun i => f (coefficients (x 4) (x 5) i)) := by
    funext i
    rw [hg, congrFun (lift_coeffs x hd) i]
  have hy : algebraMap Base L (coord 1) = f (x 1) := by rw [hg, lift_coord]
  have hv : (fun i => algebraMap Base L (point i)) =
      ![f (x 0), f (x 2), f (x 3)] := by
    funext i
    fin_cases i <;> simp [point, hg, lift_coord]
  refine solve L u ?_ ?_
  · intro i
    rw [← hk, ← hy, ← hv, ← eval_equations]
    exact heq i
  · rw [← hk, ← hy, ← hv, ← Matrix.det_transpose, ← eval_jacobian]
    exact hj

end TripleDeckDP

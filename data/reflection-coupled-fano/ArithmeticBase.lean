import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
The arithmetic coefficient ring for the fixed coefficient 5/7. Both the
complex target and the characteristic-eleven seed receive the same ring
`ℤ[1/7]`. The complex map is injective, which is essential to the flat
generic-fiber argument.
-/

noncomputable section

namespace ReflectionCoupledFano.Arithmetic

abbrev Base := Localization.Away (7 : ℤ)

def coupling : Base := 5 * IsLocalization.Away.invSelf (S := Base) (7 : ℤ)

def complexMap : Base →+* ℂ :=
  IsLocalization.Away.lift (7 : ℤ) (g := Int.castRingHom ℂ) (by norm_num)

@[simp] theorem complexMap_int (z : ℤ) :
    complexMap (algebraMap ℤ Base z) = z := by
  exact IsLocalization.Away.lift_eq _ _ _

theorem complexMap_injective : Function.Injective complexMap := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq
    (Submonoid.powers (7 : ℤ)) complexMap).mpr
  intro x y
  constructor
  · exact congrArg complexMap
  · intro h
    have hxy : x = y := Int.cast_injective (by simpa using h : (x : ℂ) = (y : ℂ))
    exact congrArg (algebraMap ℤ Base) hxy

@[simp] theorem complexMap_coupling : complexMap coupling = (5/7 : ℂ) := by
  have h := congrArg complexMap (IsLocalization.Away.mul_invSelf (S := Base) (7 : ℤ))
  simp only [map_mul, complexMap_int, map_one] at h
  unfold coupling
  rw [map_mul, map_ofNat]
  have hi : complexMap (IsLocalization.Away.invSelf (S := Base) (7 : ℤ)) = (7 : ℂ)⁻¹ := by
    apply (mul_left_cancel₀ (by norm_num : (7 : ℂ) ≠ 0))
    simpa using h
  rw [hi, div_eq_mul_inv]

section SpecialFiber

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem seven_ne_zero : (7 : ZMod 11) ≠ 0 := by decide

def specialMap : Base →+* ZMod 11 :=
  IsLocalization.Away.lift (7 : ℤ) (g := Int.castRingHom (ZMod 11))
    (by simpa using (isUnit_iff_ne_zero.mpr seven_ne_zero))

@[simp] theorem specialMap_int (z : ℤ) :
    specialMap (algebraMap ℤ Base z) = z := by
  exact IsLocalization.Away.lift_eq _ _ _

@[simp] theorem specialMap_coupling : specialMap coupling = (-4 : ZMod 11) := by
  have h := congrArg specialMap (IsLocalization.Away.mul_invSelf (S := Base) (7 : ℤ))
  simp only [map_mul, specialMap_int, map_one] at h
  unfold coupling
  rw [map_mul, map_ofNat]
  have hi : specialMap (IsLocalization.Away.invSelf (S := Base) (7 : ℤ)) = (8 : ZMod 11) := by
    apply (mul_left_cancel₀ seven_ne_zero)
    simpa [show (7 : ZMod 11) * 8 = 1 by decide] using h
  rw [hi]
  decide

end SpecialFiber

end ReflectionCoupledFano.Arithmetic

#print axioms ReflectionCoupledFano.Arithmetic.complexMap_injective
#print axioms ReflectionCoupledFano.Arithmetic.specialMap_coupling

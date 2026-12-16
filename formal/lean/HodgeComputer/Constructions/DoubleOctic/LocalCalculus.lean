import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-!
# Derivations on the two local rings

The polynomial chart admits the spatial derivatives and the logarithmic
parameter derivative. They extend uniquely to either localization and
intertwine the map between them. Prepared with OpenAI Codex.
-/

namespace DoubleOctic.LocalCalculus

open TrivSqZeroExt
noncomputable section

variable {P R S : Type*} [CommRing P] [CommRing R] [CommRing S]

/-- Encode the Leibniz rule in a ring homomorphism. -/
def tangent (i : P →+* S) (d : Derivation ℤ P P) : P →+* TrivSqZeroExt S S where
  toFun x := (i x, i (d x))
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' := by
    intro x y
    apply TrivSqZeroExt.ext
    · exact map_add i _ _
    · exact (congrArg i (map_add d x y)).trans (map_add i _ _)
  map_mul' := by
    intro x y
    apply TrivSqZeroExt.ext
    · exact map_mul i _ _
    · change i (d (x * y)) = i x * i (d y) + i (d x) * i y
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm y, map_add,
        map_mul, map_mul]

section
variable (M : Submonoid P) (S : Type*) [CommRing S] [Algebra P S] [IsLocalization M S]

/-- Extend a derivation to a localization via dual numbers. -/
def extend (d : Derivation ℤ P P) : Derivation ℤ S S := by
  have h (m : M) : IsUnit (tangent (algebraMap P S) d m.val) :=
    isUnit_iff_isUnit_fst.mpr (IsLocalization.map_units S m)
  let i : S →+* TrivSqZeroExt S S := IsLocalization.lift h
  have he : (fstHom S S S).toRingHom.comp i = RingHom.id S := by
    apply IsLocalization.ringHom_ext M
    ext x
    change (i (algebraMap P S x)).fst = algebraMap P S x
    unfold i
    rw [IsLocalization.lift_eq]
    rfl
  have hi (x : S) : (i x).fst = x := DFunLike.congr_fun he x
  refine Derivation.mk'
    ((sndHom S S).toAddMonoidHom.comp i.toAddMonoidHom).toIntLinearMap ?_
  intro x y
  change (i (x * y)).snd = x • (i y).snd + y • (i x).snd
  rw [map_mul, snd_mul, hi, hi]
  change _ + (i x).snd * y = _ + y * (i x).snd
  rw [mul_comm (i x).snd]

@[simp]
theorem extend_map (d : Derivation ℤ P P) (x : P) :
    extend M S d (algebraMap P S x) = algebraMap P S (d x) := by
  have h (m : M) : IsUnit (tangent (algebraMap P S) d m.val) :=
    isUnit_iff_isUnit_fst.mpr (IsLocalization.map_units S m)
  change (IsLocalization.lift (S := S) h (algebraMap P S x)).snd = _
  rw [IsLocalization.lift_eq]
  rfl

end

section
variable (M : Submonoid P) [Algebra P R] [IsLocalization M R]

include M in
/-- Intertwining is tested before localization. -/
theorem intertwine (i : R →+* S) (d : Derivation ℤ R R) (D : Derivation ℤ S S)
    (hd : ∀ x, D (i (algebraMap P R x)) = i (d (algebraMap P R x))) (y : R) :
    D (i y) = i (d y) := by
  have h : (tangent (RingHom.id S) D).comp i = tangent i d := by
    apply IsLocalization.ringHom_ext M
    apply RingHom.ext
    intro x
    exact TrivSqZeroExt.ext rfl (hd x)
  exact congrArg TrivSqZeroExt.snd (DFunLike.congr_fun h y)

variable (N : Submonoid P) [Algebra P S] [IsLocalization N S]
    [Algebra R S] [IsScalarTower P R S]

include M N in
/-- Both localizations give compatible extensions. -/
theorem tower (d : Derivation ℤ P P) (x : R) :
    extend N S d (algebraMap R S x) = algebraMap R S (extend M R d x) := by
  apply intertwine M
  intro y
  rw [extend_map, ← IsScalarTower.algebraMap_apply, extend_map,
    IsScalarTower.algebraMap_apply P R S]

end
end
end DoubleOctic.LocalCalculus

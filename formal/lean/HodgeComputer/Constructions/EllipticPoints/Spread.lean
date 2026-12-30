import HodgeComputer.Constructions.CechDeRham.Local
import Mathlib.Tactic.Abel

/-!
# Spreading exactness from a fraction field

For an integral affine scheme, an algebraic de Rham class dies in the
fraction field exactly when it dies on a nonempty principal open. This works
in every positive degree. The proof uses localization of exterior powers,
without a freeness or torsion-freeness assumption on differentials.

The exterior derivative is only linear over the ground ring. Clearing
a denominator therefore requires a quotient rule before clearing the
possible torsion of the resulting differential identity.
-/

noncomputable section
namespace EllipticPoints.Forms
open HodgeComputer.CechDeRham
open scoped nonZeroDivisors

variable {k A B : Type} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  {p : ℕ}

/-- The numerator of d(η/s) with common denominator s². -/
private def numerator (s : A) (η : deRhamModule k A p) : deRhamModule k A (p+1) :=
  s • deRhamDiff k A p η + s • deRhamDiff k A p η - deRhamDiff k A p (s • η)

private theorem numerator_mul (s : A) (η : deRhamModule k A p) :
    numerator s (s • η) = s^2 • deRhamDiff k A p η := by
  apply Subtype.ext
  simp only [numerator, Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul_of_tower,
    deRhamDiff_coe, Algebra.smul_def, deRhamTotalDiff_mul, AlgHom.commutes, map_pow]
  have hs := Algebra.commutes (R := A) (A := DeRhamAlg k A) s
    (deRhamTotalDiff k A (algebraMap A (DeRhamAlg k A) s))
  rw [mul_add, pow_two, ← mul_assoc _ _ η.val, ← mul_assoc _ _ η.val,
    ← mul_assoc _ _ (deRhamTotalDiff k A η.val), hs]
  abel

private theorem map_numerator (φ : A →ₐ[k] B) (s : A) (η : deRhamModule k A p) :
    deRhamMap φ (p+1) (numerator s η) = numerator (φ s) (deRhamMap φ p η) := by
  simp only [numerator, map_add, map_sub, deRhamMap_smul, deRhamMap_diff]

/-- Exactness of an (p+1)-form over a specified algebra. -/
def HasPrimitive (ω : deRhamModule k A (p+1)) : Prop :=
  ∃ η : deRhamModule k A p, deRhamDiff k A p η = ω

theorem HasPrimitive.map {ω : deRhamModule k A (p+1)} (h : HasPrimitive ω)
    (φ : A →ₐ[k] B) : HasPrimitive (deRhamMap φ _ ω) := by
  obtain ⟨η,rfl⟩ := h
  exact ⟨_, (deRhamMap_diff φ p η).symm⟩

private theorem primitive_of_numerator (s : A) (hs : IsUnit s)
    (ω : deRhamModule k A (p+1)) (η : deRhamModule k A p)
    (he : numerator s η = s^2 • ω) : HasPrimitive ω := by
  obtain ⟨u,hu⟩ := hs.exists_right_inv
  refine ⟨u • η, (hs.pow 2).smul_left_cancel.mp ?_⟩
  rw [← numerator_mul, smul_smul, hu, one_smul]
  exact he

/-- Send a form to a principal open. -/
def away (k : Type) [CommRing k] [Algebra k A] (s : A) : A →ₐ[k] Localization.Away s :=
  IsScalarTower.toAlgHom k A (Localization.Away s)

def awayLift (φ : A →ₐ[k] B) (s : A) (h : IsUnit (φ s)) :
    Localization.Away s →ₐ[k] B where
  toRingHom := IsLocalization.Away.lift s (g := φ.toRingHom) h
  commutes' a := by
    rw [IsScalarTower.algebraMap_apply k A]
    exact (IsLocalization.Away.lift_eq s (S := Localization.Away s) (g := φ.toRingHom) h _).trans
      (φ.commutes a)

theorem awayLift_comp (φ : A →ₐ[k] B) (s : A) (h : IsUnit (φ s)) :
    (awayLift φ s h).comp (away k s) = φ := by
  ext a
  exact IsLocalization.Away.lift_eq s (S := Localization.Away s) (g := φ.toRingHom) h a

section
variable [IsDomain A] (L : Type) [Field L] [Algebra k L] [Algebra A L] [IsScalarTower k A L]
  [IsFractionRing A L]

/-- The primitive and its differentiated identity spread to a single
principal open. The conclusion permits any further pullback there. -/
theorem spread (ω : deRhamModule k A (p+1))
    (h : HasPrimitive (deRhamMap (IsScalarTower.toAlgHom k A L) (p+1) ω)) :
    ∃ r : A, r ≠ 0 ∧ ∀ (B : Type) [CommRing B] [Algebra k B] (φ : A →ₐ[k] B),
      IsUnit (φ r) → HasPrimitive (deRhamMap φ (p+1) ω) := by
  let j := IsScalarTower.toAlgHom k A L
  have hp := isLocalizedModule_deRhamModule k A L A⁰ p
  have hq := isLocalizedModule_deRhamModule k A L A⁰ (p+1)
  obtain ⟨β,hβ⟩ := h
  obtain ⟨⟨η,s⟩,hs⟩ := IsLocalizedModule.surj A⁰ (deRhamMapA k A L p) β
  have hs' : deRhamMap j p η = j s • β := by
    rw [show j s = algebraMap A L s from rfl, algebraMap_smul]
    exact hs.symm
  have he : deRhamMapA k A L (p+1) (numerator (s : A) η - (s : A)^2 • ω) = 0 := by
    change deRhamMap j _ _ = _
    rw [map_sub, map_numerator, deRhamMap_smul, map_pow, hs', numerator_mul, hβ, sub_self]
  obtain ⟨t,ht⟩ := (IsLocalizedModule.eq_zero_iff A⁰ (deRhamMapA k A L (p+1))).mp he
  refine ⟨(s : A) * t, mul_ne_zero (nonZeroDivisors.ne_zero s.property)
    (nonZeroDivisors.ne_zero t.property), ?_⟩
  intro B _ _ φ hr
  rw [map_mul] at hr
  have e := congrArg (deRhamMap φ (p+1)) ht
  change deRhamMap φ _ ((t : A) • _) = _ at e
  rw [deRhamMap_smul, map_zero, map_sub, map_numerator, deRhamMap_smul, map_pow,
    (isUnit_of_mul_isUnit_right hr).smul_eq_zero, sub_eq_zero] at e
  exact primitive_of_numerator _ (isUnit_of_mul_isUnit_left hr) _ _ e

theorem generic_iff_away (ω : deRhamModule k A (p+1)) :
    HasPrimitive (deRhamMap (IsScalarTower.toAlgHom k A L) (p+1) ω) ↔
      ∃ r : A, r ≠ 0 ∧ HasPrimitive (deRhamMap (away k r) (p+1) ω) := by
  constructor
  · intro h
    obtain ⟨r,hr,e⟩ := spread L ω h
    exact ⟨r,hr,e _ (away k r) (IsLocalization.Away.algebraMap_isUnit r)⟩
  · rintro ⟨r,hr,h⟩
    let j := IsScalarTower.toAlgHom k A L
    have hu : IsUnit (j r) := isUnit_iff_ne_zero.mpr (fun hx =>
      hr (IsFractionRing.to_map_eq_zero_iff.mp hx))
    have eq := h.map (awayLift j r hu)
    rw [← LinearMap.comp_apply, ← deRhamMap_comp, awayLift_comp] at eq
    exact eq

end
end EllipticPoints.Forms

import Proposal.CurveRegularPrimitive
import HodgeComputer.Constructions.CechDeRham.Core

/-!
# Restriction of affine curve de Rham classes to the actual function field

The map is the original `deRhamComplexMap` of the structural algebra map.
Regular primitives lift its degree-zero boundaries, and localization of the
ordinary cotangent module gives injectivity in degree one. No cohomological
restriction injection is assumed. This is the affine step; a comparison on
the proper parameter curve still requires the actual Čech gluing argument.

Prepared with OpenAI ChatGPT assistance. Development elaboration and
independent kernel replay are recorded separately from certificate verification.
-/

set_option autoImplicit false

noncomputable section
namespace CycleQ2CurveAffineDeRhamRestriction

open Algebra KaehlerDifferential HodgeComputer.CechDeRham
open scoped KaehlerDifferential

section Coordinates
variable {k A B : Type} [CommRing k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B]

private abbrev zeroForm (a : A) : deRhamModule k A 0 :=
  (exteriorPower.zeroEquiv A Ω[A⁄k]).symm a

private abbrev oneForm (ω : Ω[A⁄k]) : deRhamModule k A 1 :=
  (exteriorPower.oneEquiv A Ω[A⁄k]).symm ω

private theorem zeroForm_coe (a : A) :
    (zeroForm (k := k) a).1 = algebraMap A (DeRhamAlg k A) a := by
  simp only [zeroForm, exteriorPower.zeroEquiv_symm_apply,
    exteriorPower.ιMulti_apply_coe, Submodule.coe_smul_of_tower,
    ExteriorAlgebra.ιMulti_apply, List.ofFn_zero, List.prod_nil,
    Algebra.smul_def, mul_one]

private theorem oneForm_coe (ω : Ω[A⁄k]) :
    (oneForm ω).1 = ExteriorAlgebra.ι A ω := by
  simp [oneForm, exteriorPower.oneEquiv_symm_apply,
    exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]

private theorem zeroForm_diff (a : A) :
    deRhamDiff k A 0 (zeroForm a) = oneForm (D k A a) := by
  apply Subtype.ext
  rw [deRhamDiff_coe, zeroForm_coe, oneForm_coe]
  exact deRhamTotalDiff_algebraMap k A a

private theorem zeroForm_map (f : A →ₐ[k] B) (a : A) :
    deRhamMap f 0 (zeroForm a) = zeroForm (f a) := by
  apply Subtype.ext
  rw [deRhamMap_coe, zeroForm_coe, zeroForm_coe]
  exact deRhamAlgMap_algebraMap f a

private theorem oneForm_map (f : A →ₐ[k] B) (ω : Ω[A⁄k]) :
    deRhamMap f 1 (oneForm ω) = oneForm (kaehlerMap f ω) := by
  apply Subtype.ext
  rw [deRhamMap_coe, oneForm_coe, oneForm_coe]
  exact deRhamAlgMap_ι f ω

end Coordinates

variable {k A F : Type} [Field k] [CharZero k]
  [CommRing A] [IsDedekindDomain A] [Algebra k A] [Algebra.FiniteType k A]
  [Field F] [Algebra k F] [Algebra A F] [IsScalarTower k A F] [IsFractionRing A F]

private abbrev fractionMap : A →ₐ[k] F := IsScalarTower.toAlgHom k A F

private theorem kaehlerMap_fraction (ω : Ω[A⁄k]) :
    kaehlerMap (fractionMap (k := k) (A := A) (F := F)) ω =
      KaehlerDifferential.map k k A F ω := by
  have hmem : ω ∈ Submodule.span A (Set.range (D k A)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨a, rfl⟩
    rw [kaehlerMap_D, KaehlerDifferential.map_D]
    rfl
  · rw [map_zero, map_zero]
  · intro x y _ _ hx hy
    rw [map_add, map_add, hx, hy]
  · intro a x _ hx
    rw [kaehlerMap_smul, map_smul, hx]
    exact algebraMap_smul F a _

/-- Ordinary one-forms on the same affine curve inject into its function field. -/
theorem oneFormRestriction_injective :
    Function.Injective (deRhamMap (fractionMap (k := k) (A := A) (F := F)) 1) := by
  letI : Algebra.Smooth k A := CycleQ2AffinePrimitiveSmooth.smooth_of_isDedekindDomain
  let g := KaehlerDifferential.map k k A F
  letI : IsLocalizedModule (nonZeroDivisors A) g :=
    KaehlerDifferential.isLocalizedModule_map k A F (nonZeroDivisors A)
  have hi : Function.Injective g :=
    (IsLocalizedModule.injective_iff_isRegular (nonZeroDivisors A) g).mpr fun r =>
      Module.Flat.isSMulRegular_of_isRegular
        (isRegular_iff_ne_zero.mpr (nonZeroDivisors.ne_zero r.property))
  intro x y h
  obtain ⟨α, rfl⟩ := (exteriorPower.oneEquiv A Ω[A⁄k]).symm.surjective x
  obtain ⟨β, rfl⟩ := (exteriorPower.oneEquiv A Ω[A⁄k]).symm.surjective y
  rw [oneForm_map, oneForm_map] at h
  rw [kaehlerMap_fraction, kaehlerMap_fraction] at h
  apply congrArg (oneForm (k := k) (A := A))
  apply hi
  exact (exteriorPower.oneEquiv F Ω[F⁄k]).symm.injective h

/-- Every actual rational primitive lifts, with its original function-field
value, to a primitive on the same affine curve. -/
theorem primitive_lifts (hA : ¬ IsField A)
    (hrank : Module.finrank F Ω[F⁄k] = 1) (ω : deRhamModule k A 1)
    (z : deRhamModule k F 0)
    (hz : deRhamDiff k F 0 z = deRhamMap (fractionMap (k := k) (A := A)) 1 ω) :
    ∃ a : deRhamModule k A 0,
      deRhamMap (fractionMap (k := k) (A := A)) 0 a = z ∧
        deRhamDiff k A 0 a = ω := by
  obtain ⟨η, rfl⟩ := (exteriorPower.oneEquiv A Ω[A⁄k]).symm.surjective ω
  obtain ⟨b, rfl⟩ := (exteriorPower.zeroEquiv F Ω[F⁄k]).symm.surjective z
  rw [zeroForm_diff, oneForm_map] at hz
  rw [kaehlerMap_fraction] at hz
  have hb : D k F b = KaehlerDifferential.map k k A F η :=
    (exteriorPower.oneEquiv F Ω[F⁄k]).symm.injective hz
  obtain ⟨a, ha⟩ := CycleQ2CurveRegularPrimitive.affine_regular_of_differential_regular
    hA hrank b ⟨η, hb⟩
  refine ⟨zeroForm a, ?_, ?_⟩
  · rw [zeroForm_map]
    exact congrArg (zeroForm (k := k)) ha.symm
  apply oneFormRestriction_injective (k := k) (A := A) (F := F)
  rw [deRhamMap_diff, zeroForm_map]
  rw [zeroForm_diff, oneForm_map, kaehlerMap_fraction]
  rw [ha] at hz
  exact hz

/-- Every rational boundary of the image of a regular one-form is already
a boundary on the same affine curve. -/
theorem boundary_lifts (hA : ¬ IsField A)
    (hrank : Module.finrank F Ω[F⁄k] = 1) (ω : deRhamModule k A 1)
    (z : deRhamModule k F 0)
    (hz : deRhamDiff k F 0 z = deRhamMap (fractionMap (k := k) (A := A)) 1 ω) :
    ∃ a : deRhamModule k A 0, deRhamDiff k A 0 a = ω := by
  obtain ⟨a, _, ha⟩ := primitive_lifts hA hrank ω z hz
  exact ⟨a, ha⟩

/-- The original affine algebraic de Rham complex injects in degree one
into the original de Rham complex of its actual fraction field. -/
theorem mapH_one_injective (hA : ¬ IsField A)
    (hrank : Module.finrank F Ω[F⁄k] = 1) :
    Function.Injective
      ((deRhamComplexMap (fractionMap (k := k) (A := A) (F := F))).mapH 1) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  obtain ⟨⟨ω, hω⟩, rfl⟩ := ((deRhamComplex k A).boundariesInCycles 1).mkQ_surjective x
  change (deRhamComplex k A).d 1 ω = 0 at hω
  change (deRhamComplexMap (fractionMap (k := k) (A := A) (F := F))).mapH 1
    ((deRhamComplex k A).mkH 1 ω hω) = 0 at hx
  rw [KChainMap.mapH_mkH, KComplex.mkH_eq_zero_iff] at hx
  obtain ⟨z, hz⟩ := ((deRhamComplex k F).mem_boundaries_succ_iff 0 _).mp hx
  have hz' : deRhamDiff k F 0 z =
      deRhamMap (fractionMap (k := k) (A := A)) 1 ω := hz
  obtain ⟨a, ha⟩ := boundary_lifts hA hrank ω z hz'
  apply ((deRhamComplex k A).mkH_eq_zero_iff 1 ω hω).mpr
  exact ((deRhamComplex k A).mem_boundaries_succ_iff 0 ω).mpr ⟨a, ha⟩

end CycleQ2CurveAffineDeRhamRestriction
end

#print axioms CycleQ2CurveAffineDeRhamRestriction.oneFormRestriction_injective
#print axioms CycleQ2CurveAffineDeRhamRestriction.primitive_lifts
#print axioms CycleQ2CurveAffineDeRhamRestriction.boundary_lifts
#print axioms CycleQ2CurveAffineDeRhamRestriction.mapH_one_injective

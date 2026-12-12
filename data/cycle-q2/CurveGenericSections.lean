import Proposal.CurveAffineDeRhamRestriction
import HodgeComputer.Constructions.CechDeRham.Local
import Mathlib.AlgebraicGeometry.FunctionField

/-!
# Actual section maps to the function field of the parameter curve

The coefficient map is the germ of the original structural coefficients.
Restriction compatibility uses the original sheaf germs, and regular
primitive lifting uses the actual affine section ring and fraction field.

Prepared with OpenAI ChatGPT assistance. Development elaboration and independent
kernel replay are recorded separately from full certificate verification.
-/

set_option autoImplicit false

noncomputable section
namespace CycleQ2CurveGenericSections

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open HodgeComputer.CechDeRham
open scoped KaehlerDifferential

variable {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
  (s : X ⟶ Spec (CommRingCat.of k))

theorem generic_mem (U : X.Opens) [Nonempty U] : genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr
    (by simpa using (inferInstance : Nonempty U))

local instance topNonempty : Nonempty (⊤ : X.Opens) :=
  ⟨⟨genericPoint X, trivial⟩⟩

theorem germ_restrict {U V : X.Opens} [Nonempty U] [Nonempty V]
    (h : V ≤ U) (a : Sec s U) :
    X.germToFunctionField V (secRes s h a) = X.germToFunctionField U a :=
  TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE h) (genericPoint X)
    (generic_mem V) a

/-- The same function field, retaining the original base morphism in its type. -/
def GenericField (_s : X ⟶ Spec (CommRingCat.of k)) : Type := X.functionField

instance genericField : Field (GenericField s) :=
  inferInstanceAs (Field X.functionField)

def coefficients : k →+* GenericField s :=
  (X.germToFunctionField ⊤).hom.comp (secStrHom s ⊤)

theorem coefficient_germ (U : X.Opens) [Nonempty U] (c : k) :
    X.germToFunctionField U (secStrHom s U c) = coefficients s c := by
  have h := (secRes s (show U ≤ ⊤ from le_top)).commutes c
  change secRes s le_top (secStrHom s ⊤ c) = secStrHom s U c at h
  rw [← h, germ_restrict]
  rfl

instance fieldAlgebra : Algebra k (GenericField s) := (coefficients s).toAlgebra

/-- The original structural-field algebra map, not a chosen field embedding. -/
def toField (U : X.Opens) [Nonempty U] : Sec s U →ₐ[k] GenericField s where
  toRingHom := (X.germToFunctionField U).hom
  commutes' := coefficient_germ s U

local instance sectionFieldAlgebra (U : X.Opens) [Nonempty U] :
    Algebra (Sec s U) (GenericField s) := (toField s U).toRingHom.toAlgebra

local instance sectionFieldTower (U : X.Opens) [Nonempty U] :
    IsScalarTower k (Sec s U) (GenericField s) :=
  IsScalarTower.of_algebraMap_eq fun c => ((toField s U).commutes c).symm

theorem toField_restrict {U V : X.Opens} [Nonempty U] [Nonempty V]
    (h : V ≤ U) :
    (toField s V).comp (secRes s h) = toField s U := by
  ext a
  exact germ_restrict s h a

theorem toField_injective (U : X.Opens) [Nonempty U] :
    Function.Injective (toField s U) := X.germToFunctionField_injective U

/-- All exterior degrees use the original ordinary de Rham pullback. -/
def formsToField (U : X.Opens) [Nonempty U] (p : ℕ) :
    deRhamSec s U p →ₗ[k] deRhamModule k (GenericField s) p :=
  deRhamMap (toField s U) p

theorem formsToField_restrict {U V : X.Opens} [Nonempty U] [Nonempty V]
    (h : V ≤ U) (p : ℕ) (ω : deRhamSec s U p) :
    formsToField s V p (deRhamSecRes s h p ω) = formsToField s U p ω := by
  change deRhamMap (toField s V) p (deRhamMap (secRes s h) p ω) = _
  rw [← LinearMap.comp_apply, ← deRhamMap_comp, toField_restrict]
  rfl

theorem formsToField_diff (U : X.Opens) [Nonempty U] (p : ℕ)
    (ω : deRhamSec s U p) :
    formsToField s U (p + 1) (deRhamDiff k (Sec s U) p ω) =
      deRhamDiff k (GenericField s) p (formsToField s U p ω) :=
  deRhamMap_diff (toField s U) p ω

private theorem zeroForm_map (U : X.Opens) [Nonempty U] (a : Sec s U) :
    formsToField s U 0 ((exteriorPower.zeroEquiv (Sec s U) Ω[Sec s U⁄k]).symm a) =
      (exteriorPower.zeroEquiv (GenericField s) Ω[GenericField s⁄k]).symm (toField s U a) := by
  simp only [exteriorPower.zeroEquiv_symm_apply]
  apply Subtype.ext
  change deRhamAlgMap (toField s U)
    (a • ExteriorAlgebra.ιMulti (Sec s U) 0 _) =
      toField s U a • ExteriorAlgebra.ιMulti (GenericField s) 0 _
  simp only [ExteriorAlgebra.ιMulti_apply, List.ofFn_zero, List.prod_nil,
    Algebra.smul_def, mul_one, deRhamAlgMap_algebraMap]

theorem zeroFormsToField_injective (U : X.Opens) [Nonempty U] :
    Function.Injective (formsToField s U 0) := by
  intro a b h
  obtain ⟨a, rfl⟩ := (exteriorPower.zeroEquiv (Sec s U) Ω[Sec s U⁄k]).symm.surjective a
  obtain ⟨b, rfl⟩ := (exteriorPower.zeroEquiv (Sec s U) Ω[Sec s U⁄k]).symm.surjective b
  rw [zeroForm_map, zeroForm_map] at h
  apply congrArg (exteriorPower.zeroEquiv (Sec s U) Ω[Sec s U⁄k]).symm
  exact toField_injective s U ((exteriorPower.zeroEquiv (GenericField s)
    Ω[GenericField s⁄k]).symm.injective h)

section Affine
variable [CharZero k] (U : X.Opens) [Nonempty U]
  [IsDedekindDomain (Sec s U)] [Algebra.FiniteType k (Sec s U)]

theorem oneFormsToField_injective (hU : IsAffineOpen U) :
    Function.Injective (formsToField s U 1) := by
  letI : IsFractionRing (Sec s U) (GenericField s) :=
    functionField_isFractionRing_of_isAffineOpen X U hU
  exact CycleQ2CurveAffineDeRhamRestriction.oneFormRestriction_injective
    (k := k) (A := Sec s U) (F := GenericField s)

/-- A primitive at the generic point extends to this very affine open,
with both its field value and its differential preserved. -/
theorem primitive_lifts (hU : IsAffineOpen U) (hA : ¬ IsField (Sec s U))
    (hrank : Module.finrank (GenericField s) Ω[GenericField s⁄k] = 1)
    (ω : deRhamSec s U 1) (z : deRhamModule k (GenericField s) 0)
    (hz : deRhamDiff k (GenericField s) 0 z = formsToField s U 1 ω) :
    ∃ a : deRhamSec s U 0,
      formsToField s U 0 a = z ∧ deRhamDiff k (Sec s U) 0 a = ω := by
  letI : IsFractionRing (Sec s U) (GenericField s) :=
    functionField_isFractionRing_of_isAffineOpen X U hU
  exact CycleQ2CurveAffineDeRhamRestriction.primitive_lifts hA hrank ω z hz

end Affine
end CycleQ2CurveGenericSections
end

#print axioms CycleQ2CurveGenericSections.formsToField_restrict
#print axioms CycleQ2CurveGenericSections.zeroFormsToField_injective
#print axioms CycleQ2CurveGenericSections.primitive_lifts

import Proposal.GeometricMarkedTestWeights
import Proposal.GeometricLiteralThreefoldResidueCoordinates

/-! The two chart homomorphisms for the fixed sextic on their weighted overlap. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2LiteralThreefoldResidueChartMaps
open CycleQ2LiteralThreefoldChartLift MvPolynomial CycleQ2LiteralAbelJacobiContraction CycleQ2LiteralAbelJacobiEquations
  CycleQ2LiteralThreefoldResidueCoordinates
variable {R : Type} [CommRing R] [Algebra ℂ R]
variable (S : Type) [CommRing S] [Algebra R S]

/-- Polynomial evaluation modulo the original sextic equation, followed by
restriction of coefficients to the overlap algebra. -/
def chartMap (i : Fin 4) (x : Option (Fin 3) → R)
    (hx : algebraMap R S (aeval x (seedF i)) = 0) : T i →+* S :=
  Ideal.Quotient.lift (fixedIdeal i) ((algebraMap R S).comp (aeval x).toRingHom)
    (fun _ hp => ((Ideal.span_singleton_le_iff_mem (RingHom.ker ((algebraMap R S).comp (aeval x).toRingHom))).mpr hx) hp)

@[simp] theorem chartMap_mk (i : Fin 4) (x : Option (Fin 3) → R)
    (hx : algebraMap R S (aeval x (seedF i)) = 0) (p : RelativeLift.P) :
    chartMap S i x hx (Ideal.Quotient.mk _ p) = algebraMap R S (aeval x p) := rfl

@[simp] theorem chartMap_coordinate (i : Fin 4) (x : Option (Fin 3) → R)
    (hx : algebraMap R S (aeval x (seedF i)) = 0) (a : Option (Fin 3)) :
    chartMap S i x hx (Ideal.Quotient.mk _ (X a)) = algebraMap R S (x a) := by
  rw [chartMap_mk, aeval_X]

/-- The same map with its compatibility with the complex coefficients. -/
def chartMapAlgHom [Algebra ℂ S] [IsScalarTower ℂ R S] (i : Fin 4) (x : Option (Fin 3) → R)
    (hx : algebraMap R S (aeval x (seedF i)) = 0) : T i →ₐ[ℂ] S where
  __ := chartMap S i x hx
  commutes' c := by
    change algebraMap R S ((aeval x) (algebraMap ℂ RelativeLift.P c)) = algebraMap ℂ S c
    rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply]

variable (i : Fin 4) (k : Fin 3) (B : Type) [CommRing B] [Algebra (AmbientOverlap k) B]

/-- Vanishing of the source equation gives vanishing of the target equation
in the very same algebra. -/
theorem targetEquation_zero (hf : algebraMap (AmbientOverlap k) B
    (aeval (overlapCoordinates k) (seedF i)) = 0) :
    algebraMap (AmbientOverlap k) B (aeval
      (changedCoordinate i (i.succAbove k) (overlapCoordinates k) (overlapInverse k))
      (seedF (i.succAbove k))) = 0 := by
  have he := seedF_change i (i.succAbove k) (overlapCoordinates k) (overlapInverse k)
    (by simpa only [Fin.insertNth_apply_succAbove] using overlapInverse_mul k)
  change aeval (changedCoordinate i (i.succAbove k) (overlapCoordinates k) (overlapInverse k))
      (seedF (i.succAbove k)) = (overlapInverse k)^6 * aeval (overlapCoordinates k) (seedF i) at he
  rw [he, map_mul, hf, mul_zero]

section FixedOverlap
attribute [local instance] CycleQ2LiteralThreefoldResidueCoordinates.fixedAmbientAlgebra

/-- The localized ambient map respects the original complex scalar actions
on both the projective-coordinate overlap and the hypersurface chart. -/
local instance fixedAmbientTower (i : Fin 4) (k : Fin 3) :
    IsScalarTower ℂ (AmbientOverlap k) (FixedOverlap i k) :=
  IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap ℂ (FixedOverlap i k) c = ambientToFixed i k (algebraMap ℂ (AmbientOverlap k) c)
    rw [IsScalarTower.algebraMap_apply ℂ RelativeLift.P (AmbientOverlap k), ambientToFixed, IsLocalization.Away.lift_eq]
    rfl

local instance sourceFixedAlgebra (i : Fin 4) (k : Fin 3) : Algebra (T i) (FixedOverlap i k) :=
  inferInstanceAs (Algebra (RelativeLift.P ⧸ Ideal.span {literalEquation i}) (FixedOverlap i k))

local instance sourceFixedTower (i : Fin 4) (k : Fin 3) : IsScalarTower ℂ (T i) (FixedOverlap i k) :=
  inferInstanceAs (IsScalarTower ℂ (RelativeLift.P ⧸ Ideal.span {literalEquation i}) (FixedOverlap i k))

/-- Map from the target hypersurface chart to the original fixed overlap,
using the weighted change of affine coordinates. -/
def fixedTargetMap (i : Fin 4) (k : Fin 3) : T (i.succAbove k) →ₐ[ℂ] FixedOverlap i k :=
  chartMapAlgHom _ (i.succAbove k)
    (changedCoordinate i (i.succAbove k) (overlapCoordinates k) (overlapInverse k))
    (targetEquation_zero i k _ (equation_zero i k))

/-- The source evaluation is exactly the canonical localization map. -/
theorem fixedSourceMap_eq (i : Fin 4) (k : Fin 3) :
    chartMapAlgHom (FixedOverlap i k) i (overlapCoordinates k) (equation_zero i k) =
      IsScalarTower.toAlgHom ℂ (T i) (FixedOverlap i k) := by
  ext z
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  have he : aeval (overlapCoordinates k) = IsScalarTower.toAlgHom ℂ RelativeLift.P (AmbientOverlap k) := by
    apply MvPolynomial.algHom_ext
    intro l
    rw [aeval_X]
    rfl
  change ambientToFixed i k (aeval (overlapCoordinates k) p) =
    algebraMap (T i) (FixedOverlap i k) (Ideal.Quotient.mk _ p)
  rw [he]
  change ambientToFixed i k (algebraMap RelativeLift.P (AmbientOverlap k) p) = _
  rw [ambientToFixed, IsLocalization.Away.lift_eq]
  rfl

end FixedOverlap

end CycleQ2LiteralThreefoldResidueChartMaps

namespace CycleQ2LiteralThreefoldLiftDifference
open CycleQ2LiteralThreefoldChartLift

/-- The second component of an algebra-valued jet is a derivation over its coefficient ring. -/
def jetDerivationOver {K A S : Type*} [CommRing K] [CommRing A] [CommRing S] [Algebra K A]
    [Algebra K S] [Algebra A S] (v : A →ₐ[K] Jet S) (hv : ∀ a, (v a).fst = algebraMap A S a) :
    Derivation K A S where
  toFun a := (v a).snd
  map_add' a b := by rw [map_add]; rfl
  map_smul' c a := by
    rw [Algebra.smul_def, map_mul, AlgHom.commutes]
    change algebraMap K S c * (v a).snd + 0 * (v a).fst = c • (v a).snd
    rw [zero_mul, add_zero, Algebra.smul_def]
  map_one_eq_zero' := by
    change (v 1).snd = 0
    rw [map_one]
    rfl
  leibniz' a b := by
    change (v (a*b)).snd = a • (v b).snd + b • (v a).snd
    rw [map_mul v]
    change (v a).fst * (v b).snd + (v a).snd * (v b).fst = a • (v b).snd + b • (v a).snd
    rw [hv, hv, Algebra.smul_def, Algebra.smul_def]
    ring

end CycleQ2LiteralThreefoldLiftDifference
end

import Mathlib.LinearAlgebra.ExteriorAlgebra.BaseChange
import Mathlib.RingTheory.Kaehler.TensorProduct
import Proposal.GeometricExteriorInterior
import Proposal.GeometricContractionAlong
import Proposal.GeometricUniversalWeightedDeRham

/-! The ambient coefficient of a two-form and its projection to the curve
differential. Prepared for fqlx with OpenAI ChatGPT assistance. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2MarkedGysinNumerator.ProjectiveEdge
open Module KaehlerDifferential
open CycleQ2LiteralThreefoldResidueContraction (interior interior_wedge)
open CycleQ2GeometricExteriorSheaf (exteriorMap exteriorMap_wedge)
open CycleQ2LiteralAbelJacobiContraction (contractRestrict contractRestrict_wedge)
open CycleQ2WeightedCoordinateExterior (Form)
open scoped TensorProduct

section Normal
variable {R C : Type} [CommRing R] [CommRing C] [Algebra ℂ R] [Algebra ℂ C]
    [Algebra R C] [IsScalarTower ℂ R C]

abbrev Ambient (R C : Type) [CommRing R] [CommRing C] [Algebra ℂ R] [Algebra R C] :=
  C ⊗[R] Ω[R⁄ℂ]

/-- Keep ambient covectors after restricting scalars to the curve. -/
def alongCurve : Ω[R⁄ℂ] →ₛₗ[algebraMap R C] Ambient R C where
  toFun x := 1 ⊗ₜ[R] x
  map_add' _ _ := TensorProduct.tmul_add _ _ _
  map_smul' r x := by
    change 1 ⊗ₜ[R] (r • x) = (algebraMap R C r) • (1 ⊗ₜ[R] x)
    rw [TensorProduct.tmul_smul]
    exact (IsScalarTower.algebraMap_smul C r _).symm

def ambientVelocity (v : Derivation ℂ R C) : Ambient R C →ₗ[C] C :=
  v.liftKaehlerDifferential.liftBaseChange C

def toCurveForm : Ambient R C →ₗ[C] Ω[C⁄ℂ] :=
  (KaehlerDifferential.map ℂ ℂ R C).liftBaseChange C

theorem velocity_d (v : Derivation ℂ R C) (f : R) :
    ambientVelocity v (alongCurve (C := C) (D ℂ R f)) = v f := by
  change v.liftKaehlerDifferential.liftBaseChange C (1 ⊗ₜ[R] D ℂ R f) = _
  rw [LinearMap.liftBaseChange_one_tmul, Derivation.liftKaehlerDifferential_comp_D]

def curveCoefficient (v : Derivation ℂ R C) (ω : Form ℂ R 2) : Ambient R C :=
  exteriorPower.oneEquiv C _ (interior 1 (ambientVelocity v)
    (exteriorMap (algebraMap R C) alongCurve 2 ω))

theorem coefficient_projects (v : Derivation ℂ R C) (ω : Form ℂ R 2) :
    toCurveForm (curveCoefficient v ω) = contractRestrict v ω := by
  have h : ω ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R 2)) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction h using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨a, rfl⟩ := hw
    rw [curveCoefficient,exteriorMap_wedge,interior_wedge,Fin.sum_univ_two]
    rw [show a = ![a 0, a 1] from (List.ofFn_inj.mp (by simp [List.ofFn_succ]))]
    rw [contractRestrict_wedge]
    simp [ambientVelocity,alongCurve,toCurveForm,exteriorPower.oneEquiv_ιMulti,
      Fin.removeNth_apply,Fin.tail,sub_eq_add_neg]
  | zero => simp [curveCoefficient]
  | add x y _ _ hx hy =>
    change toCurveForm _ = _ at hx hy ⊢
    simpa [curveCoefficient, map_add] using congrArg₂ (· + ·) hx hy
  | smul a x _ hx =>
    unfold curveCoefficient
    rw [map_smulₛₗ,map_smul,map_smul,map_smul,map_smul,IsScalarTower.algebraMap_smul]
    exact congrArg (a • ·) hx

end Normal
end CycleQ2MarkedGysinNumerator.ProjectiveEdge
end
#print axioms CycleQ2MarkedGysinNumerator.ProjectiveEdge.coefficient_projects

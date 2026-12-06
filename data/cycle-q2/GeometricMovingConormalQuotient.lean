import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Analysis.Complex.Basic

/-! A derivation annihilating a Cartier equation descends to ordinary
differentials on the quotient with values modulo the equation. -/

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace CycleQ2LiteralMovingResidueAdjunction

section Quotient

variable {R M : Type*} [CommRing R] [Algebra ℂ R] [AddCommGroup M] [Module R M]
    [Module ℂ M] [IsScalarTower ℂ R M] (e : R)

abbrev eqIdeal := Ideal.span {e}
abbrev eqModule := eqIdeal e • (⊤ : Submodule R M)
abbrev Numerators := M ⧸ (eqModule (M := M) e)

private instance : IsScalarTower ℂ (R ⧸ eqIdeal e) (Numerators (M := M) e) :=
  (Module.isTorsionBySet_quotient_ideal_smul M (eqIdeal e)).isScalarTower

variable (d : Derivation ℂ R M) (he : d e = 0)

include he in
private theorem equation_mem_kernel :
    (eqIdeal e).restrictScalars ℂ ≤ LinearMap.ker
      (((eqModule (M := M) e).mkQ.restrictScalars ℂ).comp d.toLinearMap) := by
  intro x hx
  change x ∈ Ideal.span {e} at hx
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hx
  change Submodule.Quotient.mk (p := eqModule (M := M) e) (d (e * a)) = 0
  rw [Derivation.leibniz, he, smul_zero, add_zero, Submodule.Quotient.mk_eq_zero]
  exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton e)) Submodule.mem_top

private def coefficientDer : (R ⧸ eqIdeal e) →ₗ[ℂ] Numerators (M := M) e :=
  ((eqIdeal e).restrictScalars ℂ).liftQ
    (((eqModule (M := M) e).mkQ.restrictScalars ℂ).comp d.toLinearMap)
    (equation_mem_kernel e d he) ∘ₗ
      (Submodule.Quotient.restrictScalarsEquiv ℂ (eqIdeal e)).symm.toLinearMap

private theorem coefficientDer_mk (x : R) :
    coefficientDer e d he (Ideal.Quotient.mk (eqIdeal e) x) =
      (eqModule (M := M) e).mkQ (d x) := rfl

/-- A derivation which vanishes on a Cartier equation induces a derivation
on its quotient, after reducing its values modulo the equation. -/
def quotientDerivative : Derivation ℂ (R ⧸ eqIdeal e) (Numerators (M := M) e) where
  toLinearMap := coefficientDer e d he
  map_one_eq_zero' := by
    change coefficientDer e d he (Ideal.Quotient.mk (eqIdeal e) 1) = 0
    rw [coefficientDer_mk, d.map_one_eq_zero, map_zero]
  leibniz' := by
    intro x y
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
    change coefficientDer e d he ((Ideal.Quotient.mk (eqIdeal e) a) * _) = _
    rw [← map_mul, coefficientDer_mk, Derivation.leibniz, map_add]
    rfl

/-- The resulting map on ordinary Kähler differentials of the curve ring. -/
def quotientDifferential :
    KaehlerDifferential ℂ (R ⧸ eqIdeal e) →ₗ[R ⧸ eqIdeal e] Numerators (M := M) e :=
  (quotientDerivative e d he).liftKaehlerDifferential

theorem quotientDifferential_D (x : R) :
    quotientDifferential e d he
      (KaehlerDifferential.D ℂ _ (Ideal.Quotient.mk (eqIdeal e) x)) =
      (eqModule (M := M) e).mkQ (d x) := by
  rw [quotientDifferential, Derivation.liftKaehlerDifferential_comp_D]
  exact coefficientDer_mk e d he x

end Quotient
end CycleQ2LiteralMovingResidueAdjunction
end
#print axioms CycleQ2LiteralMovingResidueAdjunction.quotientDifferential_D

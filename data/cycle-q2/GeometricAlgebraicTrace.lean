import HodgeComputer.Constructions.HoldoutCover.FiniteTrace
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Descent of top-degree exactness from an algebraic extension

In an exact coordinate frame, being a rational de Rham boundary in top degree
is equivalent to solving a divergence equation. Normalized trace descends
such an equation from any algebraic extension of the function field.
-/

noncomputable section

namespace CycleQ2AlgebraicTrace

open IntermediateField Differential

variable {K L : Type*} [Field K] [Field L] [CharZero K] [Algebra K L] [Algebra.IsIntegral K L]

/-- An element and its derivative are both contained in the finite extension it generates.
This makes the normalized trace commute with differentiation over an algebraic extension. -/
theorem derivation (D : Derivation ℤ K K) (E : Derivation ℤ L L)
    (h : ∀ a, E (algebraMap K L a) = algebraMap K L (D a)) (x : L) :
    Algebra.normalizedTrace K L (E x) = D (Algebra.normalizedTrace K L x) := by
  let : Differential K := ⟨D⟩
  let : Differential L := ⟨E⟩
  let : DifferentialAlgebra K L := ⟨h⟩
  let M := K⟮x⟯
  have : FiniteDimensional K M := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  let : Differential M := differentialFiniteDimensional K M
  let : DifferentialAlgebra K M := differentialAlgebraFiniteDimensional
  let z : M := ⟨x, mem_adjoin_simple_self K x⟩
  have hx : E x = M.val (Differential.deriv z) :=
    (Differential.algHom_deriv' M.val M.val.injective z).symm
  rw [hx, Algebra.normalizedTrace_map]
  change _ = D (Algebra.normalizedTrace K L (M.val z))
  rw [Algebra.normalizedTrace_map]
  exact HoldoutConstruction.finiteNormalizedTrace_derivation D Differential.deriv
    (fun a => deriv_algebraMap a) z

/-- Existence of a divergence primitive after an algebraic extension is equivalent to
existence over the original function field. -/
theorem divergence_iff {ι : Type*} [Fintype ι]
    (D : ι → Derivation ℤ K K) (E : ι → Derivation ℤ L L)
    (h : ∀ i a, E i (algebraMap K L a) = algebraMap K L (D i a)) (ρ : K) :
    (∃ u : ι → L, ∑ i, E i (u i) = algebraMap K L ρ) ↔
      ∃ v : ι → K, ∑ i, D i (v i) = ρ := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨fun i => Algebra.normalizedTrace K L (u i), ?_⟩
    calc
      _ = ∑ i, Algebra.normalizedTrace K L (E i (u i)) :=
        Finset.sum_congr rfl (fun i _ => (derivation _ _ (h i) _).symm)
      _ = Algebra.normalizedTrace K L (∑ i, E i (u i)) := (map_sum _ _ _).symm
      _ = ρ := by rw [hu, Algebra.normalizedTrace_algebraMap_apply_eq_self]
  · rintro ⟨v, hv⟩
    refine ⟨fun i => algebraMap K L (v i), ?_⟩
    simp only [h, ← map_sum, hv]

end CycleQ2AlgebraicTrace

namespace CycleQ2AlgebraicTrace

open KaehlerDifferential

attribute [local instance] Algebra.FormallyEtale.of_isSeparable

section ChangeConstants
variable (k C L : Type) [Field k] [CharZero k] [Field C] [Field L]
  [Algebra k C] [Algebra.IsIntegral k C] [Algebra k L] [Algebra C L] [IsScalarTower k C L]

/-- Enlarging the constant field algebraically preserves Kähler differentials. -/
def coefficientsEquiv : Ω[L⁄k] ≃ₗ[L] Ω[L⁄C] := by
  refine LinearEquiv.ofBijective (KaehlerDifferential.map k C L L) ⟨?_, map_surjective k C L⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨z, rfl⟩ := (exact_mapBaseChange_map k C L x).mp hx
  rw [Subsingleton.elim z 0, map_zero]

theorem coefficientsEquiv_D (x : L) : coefficientsEquiv k C L (D k L x) = D C L x := by
  change KaehlerDifferential.map k C L L (D k L x) = _
  rw [map_D]; rfl

end ChangeConstants

variable {k W : Type} (C L : Type) [Field k] [CharZero k] [Field W] [CharZero W]
  [Field C] [Field L] [Algebra k W] [Algebra k C] [Algebra k L]
  [Algebra W L] [Algebra C L] [IsScalarTower k W L] [IsScalarTower k C L]
  [Algebra.IsIntegral k C] [Algebra.IsIntegral W L]

/-- A frame of relative differentials after enlarging both constant and function fields. -/
def geometricFrame {ι : Type} (B : Module.Basis ι W Ω[W⁄k]) :
    Module.Basis ι L Ω[L⁄C] :=
  ((B.baseChange L).map (tensorKaehlerEquivOfFormallyEtale k W L)).map (coefficientsEquiv k C L)

theorem geometricFrame_apply {ι : Type} (B : Module.Basis ι W Ω[W⁄k]) (u : ι → W)
    (hu : ∀ i, B i = D k W (u i)) (i : ι) :
    geometricFrame C L B i = D C L (algebraMap W L (u i)) := by
  rw [geometricFrame, Module.Basis.map_apply, Module.Basis.map_apply, Module.Basis.baseChange_apply,
    hu, ← LinearEquiv.eq_symm_apply]
  rw [← coefficientsEquiv_D k C L, LinearEquiv.symm_apply_apply,
    ← LinearEquiv.eq_symm_apply, tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

theorem geometricFrame_repr_D {ι : Type} (B : Module.Basis ι W Ω[W⁄k]) (i : ι) (a : W) :
    (geometricFrame C L B).repr (D C L (algebraMap W L a)) i =
      algebraMap W L (B.repr (D k W a) i) := by
  change (B.baseChange L).repr ((tensorKaehlerEquivOfFormallyEtale k W L).symm
    ((coefficientsEquiv k C L).symm (D C L (algebraMap W L a)))) i = _
  rw [← coefficientsEquiv_D k C L, LinearEquiv.symm_apply_apply,
    tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, Module.Basis.baseChange_repr_tmul,
    Algebra.smul_def, mul_one]

end CycleQ2AlgebraicTrace

#print axioms CycleQ2AlgebraicTrace.divergence_iff

#print axioms CycleQ2AlgebraicTrace.geometricFrame_repr_D

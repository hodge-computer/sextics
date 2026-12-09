import Proposal.NativeFixedStructureColumn
import Proposal.NativeFixedTopColumn
import Proposal.NativeNegativeFixedBound
import Proposal.NativeFixedTwoColumnGeneric

/-! # The fixed H3 bound from the four actual geometric columns

The only input certificates are the original vertex unit, chart-gradient
unit ideals, and original character-one frame determinant. All four fixed
column bounds are supplied by the actual Čech, conormal, residue, and trace
maps. Prepared with OpenAI ChatGPT assistance.
-/
set_option autoImplicit false
noncomputable section
namespace CycleQ2NativeFixedWeightedH3

open AlgebraicGeometry CategoryTheory MvPolynomial Module
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase vertexCoefficient)
open CycleQ2GenericOrbitAction (model_over)
open CycleQ2NativeFixedDeRham (FixedColumn)

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)
    (h : IsUnit (φ vertexCoefficient))
    (hg : ∀ i : Fin 4, Ideal.span (Set.range (fun j : Fin 4 =>
      CycleQ2HodgeEuler.chartMap φ i (pderiv j (CycleQ2HodgeEuler.F φ i)))) = ⊤)
    (z : K) (hz : z ^ 3 = 1) (hz1 : z ≠ 1)
    (hd : IsUnit (φ (CycleQ2HiggsJacobianFrames.frameDet 6 1)))

local instance modelSeparated : (threefold φ).IsSeparated := by
  change (Proj _).IsSeparated
  infer_instance

include hz hz1 in
omit [CharZero K] in
private theorem square_ne_one : z ^ 2 ≠ 1 := by
  intro he
  have h3 : z ^ 3 = z := by rw [pow_succ, he, one_mul]
  exact hz1 (h3.symm.trans hz)

include h hg hz1 hd in
/-- The actual fixed de Rham third cohomology is finite with rank at most
66. No fixed-column estimate, comparison, or degeneration is assumed. -/
theorem finite_finrank_le (coverM : Nonempty (FinAffineCover (threefold φ))) :
    Module.Finite K
      (LinearMap.ker (H_dR_pullback (model_over φ z hz) coverM coverM 3 - LinearMap.id)) ∧
    finrank K
      (LinearMap.ker (H_dR_pullback (model_over φ z hz) coverM coverM 3 - LinearMap.id)) ≤ 66 := by
  have hg' (i : Fin 4) :
      Ideal.span (Set.range (CycleQ2HodgeEulerContractionCharts.gradientEntry
        (CycleQ2HodgeNormalFirstChart.polynomial φ i))) = ⊤ :=
    CycleQ2HodgeNormalFirstChart.gradient_span φ i (hg i)
  obtain ⟨h₀, b₀⟩ :=
    CycleQ2NativeFixedStructureColumn.fixed_finite_and_finrank_zero φ h z hz hz1
  obtain ⟨h₁, b₁⟩ :=
    CycleQ2NativeNegativeFixedBound.finite_finrank_le φ h z hz hg hz1 hd
  obtain ⟨h₂, b₂⟩ :=
    CycleQ2NativeFixedTwoColumnGeneric.finite_finrank_le φ hg h z hz hz1 hd
  obtain ⟨h₃, b₃⟩ :=
    CycleQ2NativeFixedTopColumn.fixed_finite_and_finrank_zero
      φ hg' h z hz (square_ne_one z hz hz1)
  let : Module.Finite K (FixedColumn φ h z hz 0 3) := h₀
  let : Module.Finite K (FixedColumn φ h z hz 1 2) := h₁
  let : Module.Finite K (FixedColumn φ h z hz 2 1) := h₂
  let : Module.Finite K (FixedColumn φ h z hz 3 0) := h₃
  exact CycleQ2NativeFixedDeRham.fixed_H_dR_three_le_sixty_six
    φ h z hz coverM b₀ b₁ b₂ b₃

end CycleQ2NativeFixedWeightedH3
end
#print axioms CycleQ2NativeFixedWeightedH3.finite_finrank_le

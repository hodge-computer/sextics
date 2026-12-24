import Proposal.PfChartSample
import Proposal.PfLocalSchur
import Proposal.PfCartOrigin

/-!
# The marked Schur coefficient is five at the centre
Prepared with OpenAI Codex assistance.
-/

set_option autoImplicit false

namespace PfaffianCurrent.Separation.Presentation
open Power.Place MvPolynomial DoubleOctic.Homotopy
noncomputable section

attribute [local instance 2000] Ring.toIntAlgebra
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

variable (L : Type) [Field L] [CharZero L] [Algebra (MvPolynomial Parameters ℚ) L]
  [IsFractionRing (MvPolynomial Parameters ℚ) L]

theorem sample_eq : Pivot.Sample.actual = MvPolynomial.map atCentre (seriesJac L) := by
  rw [Pivot.Sample.actual, ← localJac_sample L, ← localJac_series L]
  ext a
  rw [coeff_map, coeff_map, reduce_coeff]

theorem sample_value (hJ : Pivot.pivot Series ^ 24 ∣ seriesJac L) :
    π Parameters L ((localJac L).coeff Pivot.target) = 5 := by
  rw [← reduce_coeff L, localJac_series, ← coeff_map]
  apply Pivot.Sample.coefficient _ (sample_eq L)
  · exact (Pivot.schur_degree (seriesAt L) (seriesInv L) d₁ d₂).map _
  · obtain ⟨q,hq⟩ := hJ
    refine ⟨MvPolynomial.map atCentre q, ?_⟩
    rw [hq, map_mul, map_pow]
    simp [Pivot.pivot]

theorem origin_detected (hJ : Pivot.pivot Series ^ 24 ∣ seriesJac L) :
    π Parameters L ((localJac L).coeff Pivot.target) ≠ 0 := by
  rw [sample_value L hJ]
  decide

end
end PfaffianCurrent.Separation.Presentation

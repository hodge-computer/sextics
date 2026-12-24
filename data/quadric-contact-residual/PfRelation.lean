import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Proposal.PfMarked
import Proposal.PfCartClosure
import Proposal.PfGeneric

/-!
# A nonzero exact class over the field of the forty coefficients

The Schur coordinate is five at the marked point, and the trace
coordinate is 720 times this. Its constant term is therefore two.
-/

set_option autoImplicit false
namespace PfaffianCurrent.Separation.Presentation
open Power.Place Power.Hasse MvPolynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] series_char
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

variable (L : Type) [Field L] [CharZero L] [Algebra (MvPolynomial Parameters ℚ) L]
  [IsFractionRing (MvPolynomial Parameters ℚ) L]

private theorem specialize {K : Type} [CommRing K] [IsDomain K] [CharP K 7]
    (d e : Diff K) (w : Input K) (t : K) (ht : w 0*t = 1)
    (hf : pf (Y w t) + q w * Q w = ∑ i, C (Pivot.diagonal K i) * X i ^ 6)
    (J G : Poly K) (m : Fin 6 →₀ ℕ) (c : K)
    (j : J = Compare.jacobian d e (Y w t) t (q w) (Q w))
    (g : G = theta (PfaffianCurrent.eight d e) (Y w t) (padj (Y w t)) (q w) (Q w))
    (hm : m = Pivot.mark) (hc : c = 720) :
    Pivot.pivot K ^ 24 ∣ J ∧ G.coeff m = c * J.coeff Pivot.target := by
  subst J G m c
  have hb : Y w t 0 2 * C t = -Pivot.pivot K := by
    change -(C (w 0) * Pivot.pivot K) * C t = _
    rw [neg_mul, mul_right_comm, ← map_mul, ht, map_one, one_mul]
  have hy : skew (Y w t) = Y w t := skew_idem _
  exact Compare.schur_compare d e (Y w t) t (q w) (Q w) hy hb (w 0) ht hf

private theorem jac_eq :
    seriesJac L = Compare.jacobian d₁ d₂ (Y (seriesAt L) (seriesInv L)) (seriesInv L)
      (q (seriesAt L)) (Q (seriesAt L)) := by
  unfold seriesJac Compare.jacobian
  apply congrArg Matrix.det
  ext i j
  rfl

private theorem signal_eq :
    seriesSignal L = theta (PfaffianCurrent.eight d₁ d₂) (Y (seriesAt L) (seriesInv L))
      (padj (Y (seriesAt L) (seriesInv L))) (q (seriesAt L)) (Q (seriesAt L)) := by
  unfold seriesSignal density
  rw [show Power.Eight.eight d₁ d₂ = PfaffianCurrent.eight d₁ d₂ from rfl]

theorem matched :
    Pivot.pivot Series ^ 24 ∣ seriesJac L ∧
    (seriesSignal L).coeff mark = lift 720 * (seriesJac L).coeff Pivot.target :=
  specialize (K := Series) d₁ d₂ (seriesAt L) (seriesInv L) (seriesInv_eq L) (series_presentation L)
    (seriesJac L) (seriesSignal L) mark (lift 720) (jac_eq L) (signal_eq L) rfl (map_ofNat _ _)

theorem found : ∃ g : Poly Ground, Relation (generic Ground) g := by
  let P := FractionRing (MvPolynomial Parameters ℚ)
  obtain ⟨hJ, hp⟩ := matched P
  exact of_comparison P Ground hJ 720 (by decide +kernel) hp (origin_detected P hJ)

end
end PfaffianCurrent.Separation.Presentation

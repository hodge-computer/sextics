import Proposal.Ray
import Proposal.Certificate

/-! Clearing the particular trace solving the PDE by a prescribed
horizontal multiplier, up to a polynomial in the base coordinates. -/

noncomputable section
namespace SymmetricSexticResidual.Certificate
open K5Field CoverResidue SheetCalculus Slope PolynomialEncoding.SignedExpressions

theorem cleared_solution (p : MvPolynomial (Fin 5) ℤ)
    (hn : toK5 (conicValue p) ≠ 0)
    (hz : Vanishes CoverL p) :
    ∃ (w : Fin 4 → K5) (d : Poly3) (n : Fin 4 → Poly5),
      srcX + resDivW w = 0 ∧ toK5 (poly3ToPoly5 d * conicValue p) ≠ 0 ∧
      ∀ i, toK5 (n i) = toK5 (poly3ToPoly5 d * conicValue p) * w i := by
  obtain ⟨u,⟨a,b,V,h,hu⟩,hw⟩ := exists_sheet_solution
  have hr (i : Fin 4) : toK5 (conicValue p) * descended u i ∈ chartRing := by
    apply descend_mem (toK5 (conicValue p)) u i (conic_mem p)
    rw [hu]
    dsimp only
    rw [Finset.mul_sum]
    apply (conicRing CoverL).sum_mem
    intro r _
    obtain ⟨he,h0,h1,h2,h3,hj,hm⟩ := h r
    exact conic_sheet p (a r) (b r) r.1 (V r) he h0 h1 h2 h3 hj hm
      (hz _ _ _ _ he h0 h1 h3 hm) i
  obtain ⟨d,n,hd,he⟩ := base_clear _ _ hr
  refine ⟨descended u,d,n,hw,?_,he⟩
  rw [map_mul,baseMap_eq]
  exact mul_ne_zero (baseMap_ne hd) hn

/-- No hypothesis on the poles or on the scalar division. The only
additional multiplier d depends on the three base variables. -/
theorem horizontal_solution :
    ∃ (p : MvPolynomial (Fin 5) ℤ) (w : Fin 4 → K5) (d : Poly3) (n : Fin 4 → Poly5),
      ringEval chartVars circuit.1 =
        ringEval chartVars factors.1.2 * ringEval chartVars leading^52 * chartVars 5^34 * p ∧
      srcX + resDivW w = 0 ∧ toK5 (poly3ToPoly5 d * conicValue p) ≠ 0 ∧
      ∀ i, toK5 (n i) = toK5 (poly3ToPoly5 d * conicValue p) * w i := by
  obtain ⟨p,hp,hn,hz⟩ := reduced_clears CoverL
  obtain ⟨w,d,n,h⟩ := cleared_solution p hn hz
  exact ⟨p,w,d,n,hp,h⟩

end SymmetricSexticResidual.Certificate

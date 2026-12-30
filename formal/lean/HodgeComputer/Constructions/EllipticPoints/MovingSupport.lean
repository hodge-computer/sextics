import HodgeComputer.Constructions.EllipticPoints.AlgebraicCriterion
import HodgeComputer.Constructions.EllipticPoints.Skew

/-!
# The moving-point criterion for projective divisor support

These equivalences concern the algebraic de Rham cohomology of the corrected
projective sextic. They make no assertion that the equation is solvable.
-/

noncomputable section
namespace EllipticPoints.Skew
open Polynomial IntermediateField CyclicCover.Skew Change.Skew Ambient
open Projective (DivisorSupport residue algebraic_criterion)

/-- Equation (1) and support of the projective residue. -/
theorem equation_iff_support :
    (∃ u v : Base, 6/5 * G * (D u + T v) - D G * u - T G * v = z 2 ^ 3) ↔
      DivisorSupport residue :=
  algebraic_criterion

/-- Equation (2) for every choice of the reduction and of the marking. -/
theorem support_iff_moving (h q : Param[X]) (red : Pencil.Reduces P.toPoly h q)
    (r s α : K) (hr : aeval r (Pencil.Q P) = 0)
    (hs : s^2 = aeval r P.toPoly) (hα : α^3 = algebraMap Param K P.a) :
    DivisorSupport residue ↔
      OverMarking d (adjoin Param {r,s,α}) (aeval r (Pencil.R h q) / (α*s)) :=
  equation_iff_support.symm.trans (theoremA h q red r s α hr hs hα)

/-- The support criterion with existence of the marking and nonzero coefficient. -/
theorem support_criterion :
    ∃ (h q : Param[X]) (r s α : K),
      Pencil.Reduces P.toPoly h q ∧
      aeval r (Pencil.Q P) = 0 ∧ s^2 = aeval r P.toPoly ∧
      α^3 = algebraMap Param K P.a ∧
      MarkingDegree.adjoinDegree Param {r,s,α} = 24 ∧
      aeval r (Pencil.R h q) / (α*s) ≠ 0 ∧
      (DivisorSupport residue ↔
        OverMarking d (adjoin Param {r,s,α}) (aeval r (Pencil.R h q) / (α*s))) := by
  obtain ⟨h,q,r,s,α,red,hr,hs,hα,hd,hf,hc⟩ := skew_criterion
  exact ⟨h,q,r,s,α,red,hr,hs,hα,hd,hf,equation_iff_support.symm.trans hc⟩

end EllipticPoints.Skew

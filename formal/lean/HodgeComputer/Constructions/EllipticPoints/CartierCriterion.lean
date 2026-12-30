import HodgeComputer.Constructions.EllipticPoints.Cartier
import HodgeComputer.Constructions.EllipticPoints.ResidueExtraction
import HodgeComputer.Constructions.EllipticPoints.MovingSupport

/-!
# Divisor support in degree four

We state the criterion on the complement of an arbitrary effective
Cartier divisor and in the equivalent language of cohomology with support.
-/

noncomputable section
namespace EllipticPoints.Projective
open HodgeComputer.CechDeRham

def CartierSupport (r : Cohomology 4) : Prop :=
  ∃ D : EffectiveCartier, D.restriction 4 r = 0

theorem cartier_criterion : Solvable ↔ CartierSupport residue :=
  algebraic_criterion.trans (cartier_iff residue)

theorem cartier_lift : Solvable ↔
    ∃ D : EffectiveCartier, ∃ z : H_dR_support D.overBase covered D.covered 4,
      H_dR_support_to_H_dR D.overBase covered D.covered 4 z = residue :=
  cartier_criterion.trans (exists_congr fun D =>
    (Forms.supported_iff D.overBase D.covered residue).symm)

end EllipticPoints.Projective

namespace EllipticPoints.Skew
open Polynomial IntermediateField CyclicCover.Skew Change.Skew Ambient
open Projective (CartierSupport residue cartier_criterion)

theorem equation_iff_cartier :
    (∃ u v : Base, 6/5 * G * (D u + T v) - D G * u - T G * v = z 2 ^ 3) ↔
      CartierSupport residue :=
  cartier_criterion

theorem cartier_iff_moving (h q : Param[X]) (red : Pencil.Reduces P.toPoly h q)
    (r s α : K) (hr : aeval r (Pencil.Q P) = 0)
    (hs : s^2 = aeval r P.toPoly) (hα : α^3 = algebraMap Param K P.a) :
    CartierSupport residue ↔
      OverMarking d (adjoin Param {r,s,α}) (aeval r (Pencil.R h q) / (α*s)) :=
  equation_iff_cartier.symm.trans (theoremA h q red r s α hr hs hα)

end EllipticPoints.Skew

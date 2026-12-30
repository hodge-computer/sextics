import HodgeComputer.Constructions.EllipticPoints.RegularResidue
import HodgeComputer.Constructions.EllipticPoints.LocalClass

/-!
# Divisor support on the affine chart

Both exactness on one nonempty principal open and vanishing in the
cohomology of the fraction field are equivalent to equation (1).
-/

noncomputable section
namespace EllipticPoints
open CyclicCover.Skew Forms HodgeComputer.CechDeRham

/-- Solvability of equation (1) in the original four-variable field. -/
def Solvable : Prop := ∃ u v : Base, 6/5*G*(D u + T v) - D G*u - T G*v = z 2^3

namespace Affine

/-- The class of the regular form on the chart. -/
def regularClass (χ : ℂ) : (deRhamComplex ℂ U).H 4 := classOf (form χ) (closed_form χ)

theorem class_toField (χ : ℂ) :
    (deRhamComplexMap toField).mapH 4 (regularClass χ) = Skew.residueClass χ := by
  have h := map_classOf toField (form χ) (closed_form χ)
  have e {x y : deRhamModule ℂ Cover 4} (hx : deRhamDiff _ _ 4 x = 0)
      (hy : deRhamDiff _ _ 4 y = 0) (hxy : x = y) : classOf x hx = classOf y hy := by
    subst y; rfl
  exact h.trans (e _ (Skew.generic.closed _) (toField_form χ))

theorem principal_support (χ : ℂ) (hχ : χ^6 = -1) :
    Solvable ↔ ∃ r : U, r ≠ 0 ∧
      (deRhamComplexMap (away ℂ r)).mapH 4 (regularClass χ) = 0 := by
  refine (Skew.generic_support χ hχ).trans ?_
  rw [← class_toField]
  exact generic_class_iff_away (p := 3) Cover (regularClass χ)

theorem regular_primitive (χ : ℂ) (hχ : χ^6 = -1) :
    Solvable ↔ ∃ r : U, r ≠ 0 ∧
      ∃ η : deRhamModule ℂ (Localization.Away r) 3,
        deRhamDiff ℂ _ 3 η = deRhamMap (away ℂ r) 4 (form χ) :=
  (principal_support χ hχ).trans (exists_congr fun r => and_congr_right fun _ =>
    Forms.map_zero_iff (p := 3) (away ℂ r) (form χ) (closed_form χ))

end Affine
end EllipticPoints

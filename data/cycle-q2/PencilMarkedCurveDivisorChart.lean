import Proposal.PencilMarkedCurveAdjunction
import Mathlib.RingTheory.Localization.Ideal

/-! On the surface basic open determined by a matrix pivot and a three-row
minor, the actual marked curve is cut out by the chosen moving row. The
quotient is identified over the original curve ring with its minor chart. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2PencilMarkedCurveDivisorChart
open MvPolynomial CycleQ2GeometricSurfaceAdjunction CycleQ2PencilMarkedCurveMinorOpens
  CycleQ2PencilMarkedCurveWedge CycleQ2PencilMarkedCurveJacobianFrame
  CycleQ2RelativeCurveChart CycleQ2IncidenceDehomogenizedChart CycleQ2FirstOrderCurveChartFlat
  CycleQ2LiteralAbelJacobiSeedLift CycleQ2LiteralAbelJacobiSeedLiftChart
  CycleQ2IncidencePolynomialJacobianBinding CycleQ2SpecializedSectionIdeal CycleQ2UniversalCurveCartier
attribute [local instance] CycleQ2RelativeCurveChartFiber.seedCurveChartCommRing
private abbrev seed := seedPoint (57 : ℂ) Complex.I

private def quotientOpen {R : Type} [CommRing R] (I : Ideal R) (s : R)
    (T : Type) [CommRing T] [Algebra (R ⧸ I) T] [IsLocalization.Away (Ideal.Quotient.mk I s) T] :
    (Localization.Away s ⧸ I.map (algebraMap R (Localization.Away s))) ≃ₐ[R ⧸ I] T := by
  let P := Localization.Away s
  let Q := P ⧸ I.map (algebraMap R P)
  have : IsLocalization.Away (Ideal.Quotient.mk I s) Q := by
    change IsLocalization (Submonoid.powers (Ideal.Quotient.mk I s)) Q
    rw [←Submonoid.map_powers (Ideal.Quotient.mk I) s]
    exact inferInstanceAs (IsLocalization (Algebra.algebraMapSubmonoid (R ⧸ I) (Submonoid.powers s)) Q)
  exact IsLocalization.algEquiv (Submonoid.powers (Ideal.Quotient.mk I s)) Q T

variable (t : Fin 3 → ℂ) (i : Fin 4) (p : CycleQ2SegreCech.Chart) (q : Fin 3 ↪ Option (Fin 3))
abbrev base := DehomogenizedRing seed i
abbrev pivot := affineMatrixEntry seed i p
abbrev jac := dehomogenizedMap seed i (minorPolynomial (chartEquations seed t i p) q)
abbrev den := pivot i p * jac t i p q
abbrev P := Localization.Away (den t i p q)
abbrev equation := algebraMap (base i) (P t i p q) (affineSectionEquation seed t i p.1)
abbrev curveProjection := Ideal.Quotient.mk (affineSectionIdeal seed t i)

theorem den_image : curveProjection t i (den t i p q) = denominator t i p q := by
  unfold den denominator minor
  rw [map_mul,map_mul,threeRowPresentation_jacobian,toCurve_rowPivot,toCurve_mk]

theorem ideal_principal : (affineSectionIdeal seed t i).map (algebraMap (base i) (P t i p q)) =
    Ideal.span {equation t i p q} := by
  let f := (algebraMap (base i) (P t i p q)).comp (surfaceToDehomogenized seed i)
  have h : IsUnit (f (basePivot seed p)) := by
    change IsUnit (algebraMap (base i) (P t i p q) (pivot i p))
    exact IsLocalization.Away.isUnit_of_dvd (den t i p q) (dvd_mul_right (pivot i p) (jac t i p q))
  rw [affineSectionIdeal,Ideal.map_span,←Set.range_comp]
  exact image_rows_principal seed t seed_original_equations seed_leading_unit f p h

def curveIso :
    (P t i p q ⧸ Ideal.span {equation t i p q}) ≃+* Ring t i p q := by
  let z := den t i p q
  let I := affineSectionIdeal seed t i
  have : IsLocalization.Away (Ideal.Quotient.mk I z) (Ring t i p q) :=
    (den_image t i p q).symm ▸ (inferInstance : IsLocalization.Away (denominator t i p q) (Ring t i p q))
  exact (Ideal.quotEquivOfEq (ideal_principal t i p q).symm).trans
    (quotientOpen I z (Ring t i p q)).toRingEquiv

theorem curveIso_base (r : base i) :
    curveIso t i p q (Ideal.Quotient.mk _ (algebraMap (base i) (P t i p q) r)) =
      algebraMap (AffineCurveChart seed t i) (Ring t i p q) (curveProjection t i r) := by
  let z := den t i p q
  let I := affineSectionIdeal seed t i
  have : IsLocalization.Away (Ideal.Quotient.mk I z) (Ring t i p q) :=
    (den_image t i p q).symm ▸ (inferInstance : IsLocalization.Away (denominator t i p q) (Ring t i p q))
  exact (quotientOpen I z (Ring t i p q)).commutes (Ideal.Quotient.mk I r)

end CycleQ2PencilMarkedCurveDivisorChart
#print axioms CycleQ2PencilMarkedCurveDivisorChart.curveIso_base

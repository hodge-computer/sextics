import Proposal.GeometricRelativeCartierFamily
import Proposal.GeometricTwistedSheaf

/-! Projective change of generator for the original incidence divisor.
Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2ProjectiveCartierTransitions
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open CycleQ2IncidenceUniversalChart CycleQ2IncidenceImageLine CycleQ2GeometricIncidenceProj
  CycleQ2UniversalCurveCartier CycleQ2RelativeConstantSection CycleQ2RelativeConstantCurve
  CycleQ2IncidenceGenericPointSemantics CycleQ2IncidenceEtaleParameter CycleQ2IncidenceBasepointOpen
  CycleQ2EtaleIncidenceCurve
open CycleQ2SegreCech (Chart)
open CycleQ2GeometricProjectiveCurve.Twisted (res res_comp)

variable {S : Type} [CommRing S] [Algebra ℂ S] (y : ParameterIndex → S)
local instance : CommRing (PointSurface y) := inferInstance

def normalized (p : Chart) (z : PointSurface y) (hz : z ∈ surfaceGrade y 14)
    {W : (surface y).Opens} (hp : W ≤ relativePivotOpen y p) : Γ(surface y, W) :=
  res (surface y).sheaf hp (Proj.awayToSection (surfaceGrade y) (basePivot y p)
    (Away.mk _ (relativePivot_homogeneous y p) 1 z (by simpa only [one_smul] using hz)))

abbrev ratio (p q : Chart) {W : (surface y).Opens} (hp : W ≤ relativePivotOpen y p) :=
  normalized y p (basePivot y (p.1, q.2)) (relativePivot_homogeneous y _) hp

private abbrev den (p : Chart) {W : (surface y).Opens} (hp : W ≤ relativePivotOpen y p) (x : W) :
    x.val.asHomogeneousIdeal.toIdeal.primeCompl := ⟨basePivot y p, hp x.property⟩

private theorem value (p : Chart) (z : PointSurface y) (hz : z ∈ surfaceGrade y 14)
    {W : (surface y).Opens} (hp : W ≤ relativePivotOpen y p) (x : W) :
    ((normalized y p z hz hp).val x).val = Localization.mk z (den y p hp x ^ 1) := rfl

theorem ratio_self (p : Chart) {W : (surface y).Opens} (hp : W ≤ relativePivotOpen y p) :
    ratio y p p hp = 1 := by
  apply Subtype.ext
  funext x
  apply HomogeneousLocalization.val_injective
  change ((normalized y p _ _ hp).val x).val = (1 : HomogeneousLocalization _ _).val
  rw [value, pow_one, HomogeneousLocalization.val_one]
  exact Localization.mk_self (den y p hp x)

variable (hM : CycleQ2SegreLocal.cofactors (curveMatrix (pointMap y)) = 0)

include hM in
private theorem minor (i j k l : Fin 3) :
    basePivot y (i,j) * basePivot y (k,l) = basePivot y (i,l) * basePivot y (k,j) :=
  CycleQ2SegreLocal.minors_of_cofactors_zero _ hM i j k l

private theorem multiply (p q : Chart) (a b c : PointSurface y)
    (ha : a ∈ surfaceGrade y 14) (hb : b ∈ surfaceGrade y 14) (hc : c ∈ surfaceGrade y 14)
    (e : a * b = c * basePivot y q) {W : (surface y).Opens}
    (hp : W ≤ relativePivotOpen y p) (hq : W ≤ relativePivotOpen y q) :
    normalized y p a ha hp * normalized y q b hb hq = normalized y p c hc hp := by
  apply Subtype.ext
  funext x
  apply HomogeneousLocalization.val_injective
  change (((normalized y p a ha hp).val x) * ((normalized y q b hb hq).val x)).val =
    ((normalized y p c hc hp).val x).val
  rw [HomogeneousLocalization.val_mul, value, value, value, pow_one, pow_one,
    Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [Submonoid.coe_one, Submonoid.coe_mul, one_mul, den]
  rw [e]
  ring

include hM in
theorem ratio_comp (p q r : Chart) {W : (surface y).Opens}
    (hp : W ≤ relativePivotOpen y p) (hq : W ≤ relativePivotOpen y q) :
    ratio y p q hp * ratio y q r hq = ratio y p r hp :=
  multiply y p q _ _ _ _ _ _ (minor y hM p.1 q.2 q.1 r.2) hp hq

def unit (p q : Chart) {W : (surface y).Opens}
    (hp : W ≤ relativePivotOpen y p) (hq : W ≤ relativePivotOpen y q) : Γ(surface y,W)ˣ where
  val := ratio y p q hp
  inv := ratio y q p hq
  val_inv := (ratio_comp y hM p q p hp hq).trans (ratio_self y p hp)
  inv_val := (ratio_comp y hM q p q hq hp).trans (ratio_self y q hq)

theorem unit_comp (p q r : Chart) {W : (surface y).Opens}
    (hp : W ≤ relativePivotOpen y p) (hq : W ≤ relativePivotOpen y q) (hr : W ≤ relativePivotOpen y r) :
    unit y hM p q hp hq * unit y hM q r hq hr = unit y hM p r hp hr :=
  Units.ext (ratio_comp y hM p q r hp hq)

theorem unit_restrict (p q : Chart) {W V : (surface y).Opens}
    (hp : W ≤ relativePivotOpen y p) (hq : W ≤ relativePivotOpen y q) (h : V ≤ W) :
    Units.map (res (surface y).sheaf h).toMonoidHom (unit y hM p q hp hq) =
      unit y hM p q (h.trans hp) (h.trans hq) :=
  Units.ext (res_comp _ _ _ _)

def equationOn (t : Fin 3 → ℂ) (p : Chart) {W : (surface y).Opens}
    (hp : W ≤ relativePivotOpen y p) : Γ(surface y,W) :=
  res (surface y).sheaf hp (relativeEquationSection y t p)

theorem equation_change (t : Fin 3 → ℂ) (p q : Chart) {W : (surface y).Opens}
    (hp : W ≤ relativePivotOpen y p) (hq : W ≤ relativePivotOpen y q) :
    equationOn y t p hp = (unit y hM p q hp hq : Γ(surface y,W)) * equationOn y t q hq := by
  apply Eq.symm
  refine multiply y p q (basePivot y (p.1,q.2)) (relativeEquation y t q.1)
    (relativeEquation y t p.1) (relativePivot_homogeneous y _) (relativeEquation_homogeneous y t _)
    (relativeEquation_homogeneous y t _) ?_ hp hq
  simp only [relativeEquation_eq_sum, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  exact Finset.sum_congr rfl fun j _ => congrArg _ (minor y hM p.1 q.2 q.1 j)

theorem incidence_minors : CycleQ2SegreLocal.cofactors (curveMatrix (pointMap incidencePoint)) = 0 :=
  curveMatrix_cofactors incidencePoint original_incidence_equations leading_unit

theorem cover : (⨆ p : Chart, relativePivotOpen incidencePoint p) = ⊤ :=
  CycleQ2RelativeSectionIdeal.relativePivotOpen_cover incidencePoint basepoint_unit

end CycleQ2ProjectiveCartierTransitions
end

#print axioms CycleQ2ProjectiveCartierTransitions.unit_comp
#print axioms CycleQ2ProjectiveCartierTransitions.equation_change
#print axioms CycleQ2ProjectiveCartierTransitions.cover

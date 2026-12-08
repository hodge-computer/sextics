import Proposal.GeometricCechThreeForms

/-! Realization of ordinary two-forms in the complex exterior sheaf and
its compatibility with restriction. Prepared for fqlx with OpenAI ChatGPT assistance. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2RelativeColumn
open CategoryTheory Opposite AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2GeometricAffineChartSections CycleQ2GeometricDifferentialSheaf
  CycleQ2GeometricModuleLocalIso CycleQ2GeometricSheafLocalIso
  CycleQ2ExteriorSectionNaturality CycleQ2GeometricExteriorSheaf

variable {X : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of ℂ))

private theorem nativeScalar (W : X.Opens) (z : ℂ) :
    algebraMap ℂ (Sec s W) z = coefficientOn X.sheaf (schemeCoefficient s) W z := rfl

private abbrev twoForms := addSheaf (exteriorSheaf X.sheaf (differentialSheaf X.sheaf (schemeCoefficient s)).val 2)

/-- The native section ring maps its ordinary two-forms to the sheaf of two-forms. -/
def nativeTwoRealization (W : X.Opens) :
    deRhamSec s W 2 →+ (twoForms s).obj.obj (op W) :=
  (exteriorSectionLift X.sheaf (schemeCoefficient s) (differentialSheaf X.sheaf (schemeCoefficient s))
    (universalDifferential X.sheaf (schemeCoefficient s)) W (RingHom.id (Sec s W)) (nativeScalar s W) 2).toAddMonoidHom

theorem nativeTwoRealization_restrict {V W : X.Opens} (h : W ≤ V) (x : deRhamSec s V 2) :
    res (twoForms s) h (nativeTwoRealization s V x) =
      nativeTwoRealization s W (deRhamSecRes s h 2 x) := by
  change _ = nativeTwoRealization s W (deRhamMap (secRes s h) 2 x)
  rw [CycleQ2CechThreeForms.map_forms]
  exact exteriorSectionLift_restriction X.sheaf (schemeCoefficient s) _ (universalDifferential X.sheaf _)
    V (RingHom.id (Sec s V)) (nativeScalar s V) W h (RingHom.id (Sec s W)) (nativeScalar s W)
    (secRes s h) (fun _ => rfl) 2 x

end CycleQ2RelativeColumn
#print axioms CycleQ2RelativeColumn.nativeTwoRealization_restrict
end

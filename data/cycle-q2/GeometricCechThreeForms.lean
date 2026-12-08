import HodgeComputer.Constructions.CechDeRham.Local
import Proposal.GeometricSurfaceResidueOverlap
import Proposal.GeometricAffineChartSections
import Proposal.GeometricModuleLocalIso

/-! Realization of three-forms in the exterior sheaf on a complex scheme.
Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2CechThreeForms
open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham KaehlerDifferential
  CycleQ2GeometricAffineOverlap CycleQ2ExteriorSectionNaturality CycleQ2GeometricExteriorSheaf
  CycleQ2GeometricAffineChartSections CycleQ2GeometricDifferentialSheaf CycleQ2GeometricModuleLocalIso
  CycleQ2GeometricSheafLocalIso
variable {S U : Type} [CommRing S] [Algebra ℂ S] [CommRing U] [Algebra ℂ U]

/-- The native exterior algebra map is the sheaf construction's exterior
power of the Kähler map in every degree. -/
theorem map_forms (h : S →ₐ[ℂ] U) (p : ℕ) (ω : deRhamModule ℂ S p) :
    deRhamMap h p ω = exteriorDifferentialMap h p ω := by
  have hω : ω ∈ Submodule.span S (Set.range (exteriorPower.ιMulti S p)) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v,rfl⟩ := hx
    rw [exteriorDifferentialMap_wedge]
    apply Subtype.ext
    change deRhamAlgMap h (ExteriorAlgebra.ιMulti S p v) =
      ExteriorAlgebra.ιMulti U p (fun i => differentialMap h (v i))
    simp only [ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn, Function.comp_def, deRhamAlgMap_ι]
    rfl
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul a x _ hx => rw [deRhamMap_smul, map_smulₛₗ, hx]; rfl

private theorem scalar {X : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of ℂ)) (W : X.Opens) (z : ℂ) :
    algebraMap ℂ (Sec s W) z = coefficientOn X.sheaf (schemeCoefficient s) W z := rfl

def realize {X : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of ℂ)) (W : X.Opens) :
    deRhamSec s W 3 →+ (addSheaf (exteriorSheaf X.sheaf (differentialSheaf X.sheaf (schemeCoefficient s)).val 3)).obj.obj (Opposite.op W) :=
  (exteriorSectionLift X.sheaf (schemeCoefficient s) (differentialSheaf X.sheaf (schemeCoefficient s))
    (universalDifferential X.sheaf (schemeCoefficient s)) W (RingHom.id (Sec s W)) (scalar s W) 3).toAddMonoidHom

theorem realize_restrict {X : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of ℂ))
    {V W : X.Opens} (h : W ≤ V) (x : deRhamSec s V 3) :
    res (addSheaf (exteriorSheaf X.sheaf (differentialSheaf X.sheaf (schemeCoefficient s)).val 3)) h (realize s V x) =
      realize s W (deRhamSecRes s h 3 x) := by
  change _ = realize s W (deRhamMap (secRes s h) 3 x)
  rw [map_forms]
  exact exteriorSectionLift_restriction X.sheaf (schemeCoefficient s) _ (universalDifferential X.sheaf _)
    V (RingHom.id (Sec s V)) (scalar s V) W h (RingHom.id (Sec s W)) (scalar s W)
    (secRes s h) (fun _ => rfl) 3 x

end CycleQ2CechThreeForms
end
#print axioms CycleQ2CechThreeForms.realize_restrict

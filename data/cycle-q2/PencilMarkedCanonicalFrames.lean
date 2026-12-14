import Proposal.GeometricSurfaceCoordinateCubicFrames
import Proposal.PencilMarkedOrbitDivisorLine

/-! Removing the signs in the three residue frames identifies the actual
canonical two-form sheaf of the marked surface with the degree-three twist. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2PencilMarkedCanonicalFrames
open CategoryTheory Opposite AlgebraicGeometry CycleQ2SeedProjectiveImageCocycle
  CycleQ2PencilMarkedOrbitDivisorCharts CycleQ2PencilMarkedOrbitDivisorSequence
  CycleQ2PencilMarkedOrbitDivisorLine CycleQ2SeedSectionSheafLocal
  CycleQ2GeometricModuleLocalIso CycleQ2PencilMarkedOrbitOverlapNormal
open CycleQ2SurfaceCoordinateFrames (coordinateExteriorFrame CanonicalForms)
open CycleQ2SurfaceCoordinateCubicFrames (orientation orientation_mul_self coordinateExteriorFrame_transition)

abbrev sections (A : Chart) := Γ((show Surface.Modules from CanonicalForms),A.V)
local instance (A : Chart) : Module (scalar A) (sections A) := (CanonicalForms.val.obj (op A.V)).isModule

def signUnit (A : Chart) : (scalar A)ˣ :=
  ⟨orientation A.i,orientation A.i,orientation_mul_self A.i A.V,orientation_mul_self A.i A.V⟩

abbrev raw (A : Chart) : sections A ≃ₗ[scalar A] scalar A := (coordinateExteriorFrame A.i).app A.V A.within

def frame (A : Chart) : sections A ≃ₗ[scalar A] scalar A :=
  (raw A).trans (signUnit A • LinearEquiv.refl (scalar A) (scalar A))

theorem frame_res {A B : Chart} (h : B.V ≤ A.V) (s : sections A) :
    frame B (moduleRes CanonicalForms h s) = coefficient 3 h * resMap A.V h (frame A s) := by
  let eA := raw A
  let sB := moduleRes CanonicalForms h s
  have natural := (coordinateExteriorFrame A.i).naturality h A.within s
  have eq := coordinateExteriorFrame_transition B.i A.i B.V B.within (h.trans A.within) sB
  change (orientation B.i : scalar B) * raw B sB =
    coefficient 3 h * resMap A.V h ((orientation A.i : scalar A)* eA s)
  rw [map_mul,map_intCast]
  change (orientation B.i : scalar B) * _ = _ * (_ * resMap A.V h (eA s))
  have e : raw ⟨B.V,A.i,h.trans A.within⟩ sB = resMap A.V h (eA s) := natural.symm
  change raw B sB =
    ((orientation B.i : scalar B) * (orientation A.i : scalar B)) * coefficient 3 h *
      raw ⟨B.V,A.i,h.trans A.within⟩ sB at eq
  rw [eq,e]
  linear_combination ((orientation A.i : scalar B)*coefficient 3 h * resMap A.V h (eA s)) * orientation_mul_self B.i B.V

def model : Model (scalars 3) (addSheaf CanonicalForms) where
  coord A := (frame A).toAddEquiv
  natural h s := frame_res h s

def canonicalIso : addSheaf CanonicalForms ≅ CycleQ2PencilMarkedSurfaceLine.lineSheaf 3 :=
  (CycleQ2PencilMarkedOrbitDivisorLine.modelIso model).symm ≪≫ leftIso 3

end CycleQ2PencilMarkedCanonicalFrames
#print axioms CycleQ2PencilMarkedCanonicalFrames.canonicalIso

import Proposal.PencilMarkedSurfaceTwistDescent
import Proposal.GeometricSeedProjectiveImageCocycle
import Proposal.GeometricAtlasCoordinateFrames
import Proposal.GeometricModuleLocalIso

/-! Derived first cohomology of the actual marked hyperplane twists, constructed
from the native projective coordinate-ratio transition units. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2PencilMarkedSurfaceLine
open CategoryTheory AlgebraicGeometry MvPolynomial
open CycleQ2PencilMarkedSurfaceTwistDescent CycleQ2PencilMarkedSurfaceTwist
  CycleQ2HodgeAtlasLine CycleQ2SurfaceSectionCoefficients CycleQ2CartierSurfaceGrading
  CycleQ2CartierProjectiveCover CycleQ2GeometricSurfaceCoordinates
  CycleQ2SeedTrace CycleQ2SeedProjectiveImageCocycle CycleQ2GeometricSurfaceDehomogenizedCharts
  CycleQ2SurfaceCoordinateSections
open CycleQ2GeometricSheafLocalIso (PatchIso AddSheaf)
local instance : HasExt.{1} (AddSheaf S) := HasExt.standard _

private theorem toPatch (i : Fin 3) : U i ≤ Patch i :=
  intersection_le_chart 57 1 i (Finset.mem_singleton_self i)

/-- The coefficients of a degree-d section in frame i are multiplied by
(x_j/x_i)^d when moving from frame j to frame i. -/
def twist (d : ℕ) : Transition U where
  unit i j V hi hj := (transitionUnit j i V (hj.trans (toPatch j)) (hi.trans (toPatch i))) ^ d
  self i V hi := by rw [transitionUnit_self, one_pow]
  compose i j k V hi hj hk := transitionUnit_power_cocycle d k j i V _ _ _
  restrict i j V W hi hj hW := by
    exact (map_pow _ _ d).trans (congrArg (· ^ d)
      (transitionUnit_restrict j i V W hW (hj.trans (toPatch j)) (hi.trans (toPatch i))))

abbrev lineSheaf (d : ℕ) : AddSheaf S := CycleQ2GeometricModuleLocalIso.addSheaf (line (twist d))

def frames (d : ℕ) (i : Fin 3) : PatchIso (lineSheaf d) sheaf (U i) where
  app V hi := (frame (twist d) i V hi).toAddEquiv
  naturality hWV hi a := (coordinate_restrict (twist d) i hi hWV a).symm

private theorem ratio (s : Finset (Fin 3)) (i j : Fin 3) (hi : i ∈ s) (hj : j ∈ s) :
    sectionCoefficient 57 1 s ⟨i,hi⟩ (transitionUnit j i (O s)
      ((within j hj).trans (toPatch j)) ((within i hi).trans (toPatch i)) : Γ(S,O s)) *
      algebraMap _ (Cone s) (coordinateElement 57 1 i) =
        algebraMap _ (Cone s) (coordinateElement 57 1 j) := by
  have wt : (X (chartIndex j).castSucc : WeightedPoly).IsWeightedHomogeneous weight 1 := by
    simpa only [weight_castSucc] using isWeightedHomogeneous_X ℂ weight (chartIndex j).castSucc
  change sectionCoefficient 57 1 s ⟨i,hi⟩ (coordinatePolynomialSection 57 1 (chartIndex i) (O s)
    (intersection_le_chart 57 1 i hi) (X (chartIndex j).castSucc)) * _ = _
  rw [coordinateElement_eq 57 1 j]
  simpa only [pow_one] using
    sectionCoefficient_homogeneous 57 1 ⟨i,hi⟩ i hi 1 (X (chartIndex j).castSucc) wt

/-- All nonnegative hyperplane twists on the marked surface have zero H¹. -/
theorem hOne (d : ℕ) : Subsingleton ((lineSheaf d).H' 1 ⊤) := by
  apply CycleQ2PencilMarkedSurfaceTwistDescent.hOne (lineSheaf d) d (frames d)
  intro s i j hi hj a
  let g := transitionUnit j i (O s) ((within j hj).trans (toPatch j)) ((within i hi).trans (toPatch i))
  let h := coordinate_transition (twist d) i j (O s) (within i hi) (within j hj) a
  let x := coordinate (twist d) j (O s) (within j hj) a
  change coordinate (twist d) i (O s) (within i hi) a = (g : Γ(S,O s)) ^ d * x at h
  change algebraMap _ (Cone s) ((coordinateElement 57 1 i)^d) *
      sectionCoefficient 57 1 s ⟨i,hi⟩ (coordinate (twist d) i (O s) (within i hi) a) =
    algebraMap _ (Cone s) ((coordinateElement 57 1 j)^d) * sectionCoefficient 57 1 s ⟨i,hi⟩ x
  rw [h,map_mul,map_pow,map_pow,map_pow,← mul_assoc,← mul_pow,mul_comm _ (sectionCoefficient _ _ _ _ (g : Γ(S,O s))),ratio s i j hi hj]

end CycleQ2PencilMarkedSurfaceLine
#print axioms CycleQ2PencilMarkedSurfaceLine.hOne

import Proposal.GeometricGenericDoublePoleResidue

/-! # Double-pole classes on the native generic incidence fiber -/

noncomputable section
namespace CycleQ2NativeGenericDoublePoleResidue

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HodgeComputer.CechDeRham
open CycleQ2GenericDoublePoleResidue
open CycleQ2GenericDoublePoleAtlas (gradientCover transport)
open CycleQ2GenericHodgeModel (genericHodgeIso genericHodgeIso_inv_over genericHodgeIso_over)
open CycleQ2LiteralIncidenceGenericCorrespondence
open CycleQ2LiteralIncidenceRelativeCorrespondence
open CycleQ2MonicGenericAmbientChart (K)
open CycleQ2GeometricIncidenceProj (geometricWeight)

open CycleQ2NativeWeightedCover (ambientToField ambient_separated)

local instance nativeSeparated : genericAmbient.IsSeparated := ambient_separated

def hasCover : Nonempty (FinAffineCover genericAmbient) :=
  ⟨transport genericHodgeIso gradientCover⟩

/-- The homogeneous residue class on the ambient scheme used by the incidence correspondence. -/
def nativeResidue (p : poly) (hp : p.IsWeightedHomogeneous geometricWeight 6) :
    H_dR ambientToField hasCover 3 :=
  H_dR_pullback genericHodgeIso_inv_over hasCover ⟨gradientCover⟩ 3 (residueClass p hp)

/-- Its pullback along the identified model is the explicitly assembled residue cocycle. -/
theorem model_pullback (p : poly) (hp : p.IsWeightedHomogeneous geometricWeight 6) :
    H_dR_pullback genericHodgeIso_over ⟨gradientCover⟩ hasCover 3 (nativeResidue p hp) =
      residueClass p hp := by
  unfold nativeResidue
  rw [← LinearMap.comp_apply, ← H_dR_pullback_comp]
  simp only [Iso.hom_inv_id, H_dR_pullback_id, LinearMap.id_apply]

end CycleQ2NativeGenericDoublePoleResidue

#print axioms CycleQ2NativeGenericDoublePoleResidue.nativeResidue
#print axioms CycleQ2NativeGenericDoublePoleResidue.model_pullback

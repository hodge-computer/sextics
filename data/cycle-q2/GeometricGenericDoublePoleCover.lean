import HodgeComputer.Constructions.CechDeRham.Complex
import Proposal.GeometricGenericDoublePoleAtlas
noncomputable section
namespace CycleQ2GenericDoublePoleAtlas

open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham

open CycleQ2GeometricHodgeThreefold (threefold)
open CycleQ2MonicGenericSmooth (coeff)

def gradientCover : FinAffineCover (threefold coeff) :=
  ⟨16, gradientPatch, gradientPatch_affine, gradientPatch_cover⟩

/-- Transport a finite affine cover across a scheme isomorphism, keeping its original indices. -/
def transport {X Y : Scheme} (e : X ≅ Y) (U : FinAffineCover X) : FinAffineCover Y where
  m := U.m
  open_ a := e.hom ''ᵁ U.open_ a
  isAffine a := (U.isAffine a).image_of_isOpenImmersion e.hom
  covers := by
    rw [← e.hom.image_iSup U.open_, U.covers, Scheme.Hom.image_top_eq_opensRange,
      Scheme.Hom.opensRange_of_isIso]

theorem transport_preimage {X Y : Scheme} (e : X ≅ Y) (U : FinAffineCover X) (k : Fin U.m) :
    e.hom ⁻¹ᵁ (transport e U).open_ k = U.open_ k :=
  e.hom.preimage_image_eq _

open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient)
open CycleQ2GenericHodgeModel (genericHodgeIso)

/-- The same cover on the generic ambient fiber appearing in the comparison theorem. -/
def nativeGradientCover : FinAffineCover genericAmbient := transport genericHodgeIso gradientCover

theorem nativeGradientCover_preimage (k : Fin 16) :
    genericHodgeIso.hom ⁻¹ᵁ nativeGradientCover.open_ k = gradientPatch k :=
  transport_preimage genericHodgeIso gradientCover k

end CycleQ2GenericDoublePoleAtlas

#print axioms CycleQ2GenericDoublePoleAtlas.nativeGradientCover_preimage

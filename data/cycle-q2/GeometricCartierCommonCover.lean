import Proposal.GeometricCartierMarkedSurfaceFiber
import Proposal.GeometricProjectiveMarkedCartierCover
import Proposal.GeometricMarkedCartierFaceSign

/-! Simultaneous refinement on the marked closed surface and its first-order
thickening for the moving and fixed Cartier faces.
Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2CartierCommonCover
open AlgebraicGeometry CategoryTheory TopologicalSpace
open CycleQ2CartierMarkedSurfaceFiber CycleQ2ProjectiveCartierSpecialization
  CycleQ2ProjectiveMarkedCartierCover CycleQ2ProjectiveCartierSheaf CycleQ2ProjectiveColumnFaces
  CycleQ2FirstOrderSurface CycleQ2LiteralMovingDivisorChern CycleQ2FiniteCechRefinement
  CycleQ2MarkedCartierFaceSign CycleQ2LiteralNativeDifferentialSections
  CycleQ2OrderedFaceDescent CycleQ2SeedSectionAffineInjective CycleQ2CechThreeForms CycleQ2InjectiveCech
  CycleQ2LiteralMovingResidueExact

abbrev Index := Fin N × VertexIndex
local instance : LinearOrder Index := LinearOrder.lift' (Fintype.equivFin Index) (Fintype.equivFin Index).injective
local instance (X : Scheme.{0}) : HasExt.{1} (AbSheaf X) := HasExt.standard _

private def transport := (IsHomeomorph.homeomorph signedInclusion signed_homeomorph).opensCongr

def thickOpen (i : Index) : firstOrderSurface.Opens := markedAtlas i.1 ⊓ transport (pivotCover i.2)
def closedOpen (i : Index) : Surface.Opens := signedInclusion ⁻¹ᵁ markedAtlas i.1 ⊓ pivotCover i.2

theorem preimage (i : Index) : signedInclusion ⁻¹ᵁ thickOpen i = closedOpen i := by
  let e := IsHomeomorph.homeomorph signedInclusion signed_homeomorph
  ext x
  change (signedInclusion x ∈ markedAtlas i.1 ∧ e.symm (e x) ∈ pivotCover i.2) ↔
    (signedInclusion x ∈ markedAtlas i.1 ∧ x ∈ pivotCover i.2)
  rw [e.symm_apply_apply]

theorem thick_cover : iSup thickOpen = ⊤ := by
  apply commonRefinement_cover markedAtlas (fun i => transport (pivotCover i)) markedAtlas_cover
  rw [← OrderIso.map_iSup, pivotCover_covers, OrderIso.map_top]

theorem closed_cover : iSup closedOpen = ⊤ := by
  apply commonRefinement_cover (fun i => signedInclusion ⁻¹ᵁ markedAtlas i) pivotCover _ pivotCover_covers
  rw [← Scheme.Hom.preimage_iSup, markedAtlas_cover, Scheme.Hom.preimage_top]

abbrev movingRaw := CycleQ2CechTwoRealization.raw markedBase markedAtlas 3 _ (realize markedBase) markedFaces
private abbrev movingClosed := CycleQ2CechTwoRealization.raw_closed markedBase markedAtlas 3 _ (realize markedBase)
  (realize_restrict markedBase) markedFaces marked_closed

def movingFaces := restrictTwo markedAtlas thickOpen Prod.fst (fun _ => inf_le_left) movingRaw
private abbrev movingFaces_closed := restrictTwo_closed markedAtlas thickOpen Prod.fst
  (fun _ => inf_le_left) movingRaw movingClosed

theorem moving_refinement : sheafClass absoluteThreeForms thickOpen movingFaces movingFaces_closed thick_cover =
    markedSheafClass :=
  sheafClass_refinement _ markedAtlas movingRaw movingClosed thickOpen Prod.fst (fun _ => inf_le_left)
    markedAtlas_cover thick_cover

variable (t : Fin 3 → ℂ) (reg : ∀ i, ChartRegular t i)
def referenceFaces : CycleQ2FiniteInjectiveCech.Two (residueComplex t).X₁ closedOpen := restrictTwo pivotCover closedOpen Prod.snd (fun _ => inf_le_right) (CycleQ2MarkedCartierFaceSign.faces t reg)

theorem reference_closed : CycleQ2FiniteInjectiveCech.IsTwoCocycle (residueComplex t).X₁ closedOpen (referenceFaces t reg) :=
  restrictTwo_closed pivotCover closedOpen Prod.snd (fun _ => inf_le_right) _ (faces_closed t reg)

theorem marked_refinement :
    sheafClass _ closedOpen (referenceFaces t reg) (reference_closed t reg) closed_cover = positiveFaceClass t reg :=
  on_refinement t reg closedOpen Prod.snd (fun _ => inf_le_right) closed_cover

open CycleQ2FiniteInjectiveCech CycleQ2FiniteCechDescent CycleQ2FiniteCechHOne
  CycleQ2LiteralMovingResidueClass CycleQ2LiteralAbelJacobiMovingFaces
open CycleQ2CechTwoToDerived (app)

/-- A regular edge coboundary on the common closed cover cannot turn the
reference faces into a zero class. -/
theorem nonzero_of_regular_correction (c : Two (residueComplex t).X₁ closedOpen) (hc : IsTwoCocycle _ closedOpen c)
    (z : One (residueComplex t).X₁ closedOpen)
    (hz : ∀ i j k W hi hj hk, boundaryValue _ closedOpen z i j k W hi hj hk =
      faceValue (residueComplex t).X₁ closedOpen c i j k W hi hj hk -
      faceValue (residueComplex t).X₁ closedOpen (referenceFaces t reg) i j k W hi hj hk) :
    sheafClass _ closedOpen c hc closed_cover ≠ 0 := by
  rw [eq_of_boundary _ closedOpen c hc closed_cover (referenceFaces t reg) (reference_closed t reg) z hz, marked_refinement]
  exact positiveFaceClass_ne_zero t reg

/-- It suffices to recognize the pole residues on each edge. No global
primitive for the difference of the two canonical face cocycles is needed. -/
theorem class_eq_from_poles (c : Two (residueComplex t).X₁ closedOpen) (hc : IsTwoCocycle _ closedOpen c)
    (b : One (residueComplex t).X₂ closedOpen)
    (hb : ∀ i j k W hi hj hk, boundaryValue _ closedOpen b i j k W hi hj hk =
      app (residueComplex t).f W (faceValue _ closedOpen c i j k W hi hj hk))
    (hr : mapOne closedOpen (residueComplex t).g b =
      restrictOne pivotCover closedOpen Prod.snd (fun _ => inf_le_right) (residueOne t reg pivotOne)) :
    sheafClass _ closedOpen c hc closed_cover = positiveFaceClass t reg := by
  let z := residueOne t reg pivotOne
  let hz := residueOne_closed t reg pivotOne pivotOne_closed
  let resClosed := restrictOne_closed pivotCover closedOpen Prod.snd (fun _ => inf_le_right) z hz
  have edgeClass : cechOneClass closedOpen closed_cover (mapOne closedOpen (residueComplex t).g b)
      (primitive_image_closed closedOpen _ c b hb) = residueClass t reg pivotOne pivotOne_closed := by
    calc
      _ = cechOneClass closedOpen closed_cover _ resClosed := by congr 1
      _ = _ := cechOneClass_refinement pivotCover closedOpen Prod.snd (fun _ => inf_le_right)
        pivotCover_covers closed_cover z hz
  have hd := sheafClass_connecting closedOpen (residueShortExact t reg) closed_cover b c hc hb
  change residueConnecting t reg ⊤ _ = _ at hd
  rw [edgeClass, CycleQ2LiteralMovingResidueConnecting.residueConnecting_contracted,
    CycleQ2LiteralMovingChernTrace.movingClass_cubic_product] at hd
  exact hd.symm.trans (positiveFaceClass_eq t reg).symm

open Opposite CycleQ2SeedSectionDivisorTransitions CycleQ2LiteralMovingResiduePole
  CycleQ2LiteralMovingResidueFaces CycleQ2LiteralMovingResidueBoundary
  CycleQ2CanonicalResidueSheaf CycleQ2LiteralNativeChernCocycle

private abbrev edgeOpen (i j : Index) := closedOpen i ⊓ closedOpen j
private abbrev inLeft (i j : Index) : edgeOpen i j ≤ pivotCover i.2 := inf_le_left.trans inf_le_right
private abbrev inRight (i j : Index) : edgeOpen i j ≤ pivotCover j.2 := inf_le_right.trans inf_le_right

def edgeFrame (i j : Index) := frameAt j.2 (edgeOpen i j) (inRight i j)

def referenceNumerator (i j : Index) : CanonicalForms.val.obj (op (edgeOpen i j)) :=
  poleNumerator t (edgeFrame i j) (edgeValue differentialAddSheaf pivotCover pivotOne i.2 j.2
    (edgeOpen i j) (inLeft i j) (inRight i j))

local instance (W : CycleQ2CanonicalResidueSheaf.Surface.Opens) :
    Module Γ(CycleQ2CanonicalResidueSheaf.Surface,W) (CanonicalForms.val.obj (op W)) :=
  (CanonicalForms.val.obj (op W)).isModule

/-- Any regular correction to the reference numerator on a common edge gives
the same section in the actual residue quotient sheaf. -/
theorem reference_residue (i j : Index) (z : CanonicalForms.val.obj (op (edgeOpen i j))) :
    app (residueComplex t).g (edgeOpen i j)
      (poleMap t reg (edgeFrame i j) (referenceNumerator t i j + frameEquation t (edgeFrame i j) • z)) =
    restrictOne pivotCover closedOpen Prod.snd (fun _ => inf_le_right) (residueOne t reg pivotOne) i j := by
  let W := edgeOpen i j
  let f := edgeFrame i j
  have hr : poleMap t reg f (frameEquation t f • z) = app (residueComplex t).f W z :=
    (regular_eq_poleOfNumerator t reg f z).symm
  have he := edgeValue_mapOne pivotCover (residueComplex t).g (poleOne t reg pivotOne)
    i.2 j.2 W (inLeft i j) (inRight i j)
  change _ = edgeValue (residueComplex t).X₃ pivotCover (mapOne pivotCover (residueComplex t).g (poleOne t reg pivotOne))
    i.2 j.2 W (inLeft i j) (inRight i j)
  rw [he]
  change app (residueComplex t).g W (poleMap t reg f (referenceNumerator t i j + frameEquation t f • z)) =
    app (residueComplex t).g W (edgeValue (poleSheaf t) pivotCover (poleOne t reg pivotOne)
      i.2 j.2 W (inLeft i j) (inRight i j))
  rw [(poleMap t reg f).map_add, (app (residueComplex t).g W).map_add, hr,
    CycleQ2CechTwoToDerived.app_comp, (residueComplex t).zero, CycleQ2CechTwoToDerived.app_zero,
    add_zero, poleOne_common t reg]
  rfl

end CycleQ2CartierCommonCover
end
#print axioms CycleQ2CartierCommonCover.moving_refinement
#print axioms CycleQ2CartierCommonCover.marked_refinement
#print axioms CycleQ2CartierCommonCover.class_eq_from_poles
#print axioms CycleQ2CartierCommonCover.reference_residue

import Proposal.GeometricCartierMarkedSurfaceFiber
import Proposal.GeometricProjectiveMarkedCartierCover
import Proposal.GeometricMarkedCartierFaceSign
import Proposal.GeometricMarkedGysinNumerator
import Proposal.GeometricCartierEdgeDivisor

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

section SignedEdges
open CycleQ2GeometricSheafLocalIso CycleQ2LiteralNativeGaugeSections
  CycleQ2LiteralThreefoldCurveTestSections CycleQ2LiteralThreefoldCurveEvaluationRefinement
  CycleQ2LiteralThreefoldCurveVertexCochain CycleQ2LiteralThreefoldCurveClassRepresentative
  CycleQ2LiteralThreefoldCurveSignedEdges CycleQ2LiteralMovingResidueCurve
  CycleQ2LiteralMovingResidueAdjunction.AffineFrame CycleQ2SeedSectionSheafCurveBinding
  CycleQ2IncidenceEtaleParameter CycleQ2IncidenceSeedFiberCover
  CycleQ2LiteralMovingResidueGluing CycleQ2LiteralMovingResidueBasis
open CycleQ2CechTwoToDerived (app_res)
open CycleQ2LiteralThreefoldSurfaceTestLifts (chartIndex)

private abbrev S := CycleQ2LiteralNativeDifferentialSections.Surface
private abbrev original (i : Index) := i.2.1
private theorem withinNative (i : Index) : closedOpen i ≤ cover (original i) :=
  inf_le_right.trans inf_le_left

private theorem pivot_affine (a : VertexIndex) : IsAffineOpen (pivotCover a) := by
  let hc : IsAffineOpen (cover a.1) := Proj.isAffineOpen_basicOpen _ _
    (CycleQ2ProjectiveCartierIdeal.refinedDenominator_homogeneous 57 1 a.1.1 a.1.2) (by omega)
  let f := CycleQ2SeedProjectiveImageCocycle.sectionMatrix a.1.2
    (CycleQ2SeedProjectiveImageCocycle.Patch a.1.2) le_rfl a.2.1 a.2.2
  change IsAffineOpen (cover a.1 ⊓ S.basicOpen f)
  rw [← S.basicOpen_res f (homOfLE (cover_le_patch a.1)).op]
  exact hc.basicOpen _

private def vertexFrame (a : VertexIndex) : FramedAffine :=
  ⟨pivotCover a, pivot_affine a, frameAt a _ le_rfl⟩

variable (ht : AlgebraicIndependent ℚ t) (V : parameterScheme.Opens) (hV : seedBasePoint ∈ V)

private abbrev curveSub {U W : S.Opens} (h : W ≤ U) :
    (curveToSurface t) ⁻¹ᵁ W ≤ (curveToSurface t) ⁻¹ᵁ U := fun _ hx => h hx

private def diffCorrection (a : VertexIndex) : OneForms (pivotCover a) :=
  (pullbackForms_surjective t (vertexFrame a) (res (curveForms t) (curveSub t (pivot_le_native a))
    (corrections t ht a.1))).choose

private theorem diffCorrection_spec (a : VertexIndex) :
    app (pullbackForms t) (pivotCover a) (diffCorrection t ht a) =
      res (curveForms t) (curveSub t (pivot_le_native a)) (corrections t ht a.1) :=
  (pullbackForms_surjective t (vertexFrame a) _).choose_spec

private def poleCorrection (a : VertexIndex) :=
  lift t reg (frameAt a _ le_rfl) (diffCorrection t ht a)

private abbrev poleAt (i : Index) (W : S.Opens) (hi : W ≤ closedOpen i) :=
  res (poleSheaf t) (hi.trans inf_le_right) (poleCorrection t reg ht i.2)

private abbrev refPole := restrictOne pivotCover closedOpen Prod.snd (fun _ => inf_le_right)
  (poleOne t reg pivotOne)

/-- A pole lift of the native contracted curve edge. Lift the two vertex corrections
separately so their differences telescope at every triple. -/
def signedPole : One (residueComplex t).X₂ closedOpen := fun i j =>
  poleAt t reg ht i _ inf_le_left - poleAt t reg ht j _ inf_le_right - refPole t reg i j

private theorem signedPole_edge (i j : Index) (W : S.Opens) (hi : W ≤ closedOpen i) (hj : W ≤ closedOpen j) :
    edgeValue (residueComplex t).X₂ closedOpen (signedPole t reg ht) i j W hi hj =
      poleAt t reg ht i W hi - poleAt t reg ht j W hj -
        edgeValue (poleSheaf t) closedOpen (refPole t reg) i j W hi hj := by
  change res (poleSheaf t) _ (_ - _ - _) = _
  rw [map_sub, map_sub]
  simp only [poleAt, res_comp]
  rfl

/-- The pole lift of the evaluated native edge has precisely the signed marked
faces as its boundary in the original surface residue sequence. -/
theorem signedPole_boundary (i j k : Index) (W : S.Opens)
    (hi : W ≤ closedOpen i) (hj : W ≤ closedOpen j) (hk : W ≤ closedOpen k) :
    boundaryValue (residueComplex t).X₂ closedOpen (signedPole t reg ht) i j k W hi hj hk =
      -app (residueComplex t).f W (faceValue _ closedOpen (referenceFaces t reg) i j k W hi hj hk) := by
  have hb := CycleQ2LiteralAbelJacobiMovingFaces.pole_boundary t reg i.2 j.2 k.2 W
    (hi.trans inf_le_right) (hj.trans inf_le_right) (hk.trans inf_le_right)
  have h := boundaryValue_restrictOne pivotCover closedOpen Prod.snd (fun _ => inf_le_right)
    (poleOne t reg pivotOne) i j k W hi hj hk
  change boundaryValue _ closedOpen (refPole t reg) i j k W hi hj hk = _ at h
  rw [referenceFaces, faceValue_restrictTwo]
  rw [boundaryValue, signedPole_edge, signedPole_edge, signedPole_edge]
  unfold boundaryValue at h
  linear_combination (norm := abel) -(h.trans hb)

private abbrev sourceCurveEdge (i j : Index) (W : S.Opens) (hi : W ≤ closedOpen i) (hj : W ≤ closedOpen j) :=
  edgeValue (curveForms t) (vertexOpen t) (nativeTest t V hV ht) (original i) (original j) ((curveToSurface t) ⁻¹ᵁ W)
    (curveSub t (hi.trans (withinNative i))) (curveSub t (hj.trans (withinNative j)))

private theorem quotient_poleAt (i : Index) (W : S.Opens) (hi : W ≤ closedOpen i) :
    app (residueComplex t).g W (poleAt t reg ht i W hi) = app (curveResidue t reg) W
      (res (curveForms t) (curveSub t (hi.trans (withinNative i))) (corrections t ht (original i))) := by
  let hh : W ≤ pivotCover i.2 := hi.trans inf_le_right
  refine (app_res (residueComplex t).g hh (poleCorrection t reg ht i.2)).trans ?_
  have h := surfaceResidue_app t reg (frameAt i.2 _ le_rfl) (diffCorrection t ht i.2)
  change app (surfaceResidue t reg) _ _ = app (residueComplex t).g _ (poleCorrection t reg ht i.2) at h
  rw [← pullbackForms_curveResidue] at h
  change app (curveResidue t reg) _ (app (pullbackForms t) _ (diffCorrection t ht i.2)) = _ at h
  rw [diffCorrection_spec] at h
  rw [← h]
  refine (app_res (curveResidue t reg) hh _).symm.trans ?_
  exact congrArg (app (curveResidue t reg) W) (res_comp (curveForms t) _ _ _)

private theorem quotient_refPole (i j : Index) (W : S.Opens) (hi : W ≤ closedOpen i) (hj : W ≤ closedOpen j) :
    app (residueComplex t).g W (edgeValue (poleSheaf t) closedOpen (refPole t reg) i j W hi hj) =
    app (curveResidue t reg) W (edgeValue (curveForms t) (vertexOpen t) (beta t) (original i) (original j)
      ((curveToSurface t) ⁻¹ᵁ W) (curveSub t (hi.trans (withinNative i))) (curveSub t (hj.trans (withinNative j)))) := by
  rw [refPole, edgeValue_restrictOne, poleOne_common]
  rw [beta_edge t (original i) (original j) W (hi.trans (withinNative i)) (hj.trans (withinNative j))
    ((curveToSurface t) ⁻¹ᵁ W) le_rfl]
  rw [pivotOne_value]
  have h := surfaceResidue_app t reg (frameAt j.2 W (hj.trans inf_le_right))
    (CycleQ2LiteralAbelJacobiContractedCocycle.contractedValue (original i) (original j) W
      (hi.trans (withinNative i)) (hj.trans (withinNative j)))
  rw [← pullbackForms_curveResidue] at h
  refine h.symm.trans (congrArg (app (curveResidue t reg) W) ?_)
  exact (CycleQ2GeometricSheafLocalIso.res_self (curveForms t) _ _).symm

private theorem signed_forward {M : Type} [AddCommGroup M] (a b c n : M) (h : n + b = a - c) :
    a - b - c = n := by linear_combination (norm := abel) -h

private theorem signed_reverse {M : Type} [AddCommGroup M] (a b c n c' n' : M)
    (h : n' + a = b - c') (hn : 0 = n + n') (hc : 0 = c + c') : a - b - c = n := by
  linear_combination (norm := abel) h + hn + hc

/-- The quotient on every common subopen is the adjunction image of the native
time-contracted curve edge, including decreasing and repeated vertices. -/
theorem signedPole_residue (i j : Index) (W : S.Opens) (hi : W ≤ closedOpen i) (hj : W ≤ closedOpen j) :
    app (residueComplex t).g W (edgeValue (residueComplex t).X₂ closedOpen (signedPole t reg ht) i j W hi hj) =
      app (curveResidue t reg) W (sourceCurveEdge t ht V hV i j W hi hj) := by
  rw [signedPole_edge, map_sub, map_sub, quotient_poleAt, quotient_poleAt, quotient_refPole,
    ← (app (curveResidue t reg) W).map_sub, ← (app (curveResidue t reg) W).map_sub]
  apply congrArg
  let U := (curveToSurface t) ⁻¹ᵁ W
  let a := original i
  let b := original j
  let ha := curveSub t (hi.trans (withinNative i))
  let hb := curveSub t (hj.trans (withinNative j))
  change res (curveForms t) ha (corrections t ht a) - res (curveForms t) hb (corrections t ht b) -
    edgeValue (curveForms t) (vertexOpen t) (beta t) a b U ha hb =
    edgeValue (curveForms t) (vertexOpen t) (nativeTest t V hV ht) a b U ha hb
  rcases le_total (chartIndex a) (chartIndex b) with hab | hba
  · have h := signed_edges t ht V hV a b hab U ha hb
    exact signed_forward (M := Sections (curveForms t) U) _ _ _ _ h
  · have h := signed_edges t ht V hV b a hba U hb ha
    have hn := nativeTest_closed t V hV ht a b a U ha hb ha
    have hr := beta_closed t a b a U ha hb ha
    rw [oneCocycle_diagonal _ (nativeTest_closed t V hV ht) a U ha] at hn
    rw [oneCocycle_diagonal _ (beta_closed t) a U ha] at hr
    change 0 = edgeValue _ _ (nativeTest t V hV ht) a b U ha hb + edgeValue _ _ _ b a U hb ha at hn
    change 0 = edgeValue _ _ (beta t) a b U ha hb + edgeValue _ _ _ b a U hb ha at hr
    exact signed_reverse (M := Sections (curveForms t) U) _ _ _ _ _ _ h hn hr

open CycleQ2MarkedGysinNumerator.ProjectiveEdge (numeratorCochain numerator_cochain_eq)

/-- The coefficient obtained directly from the moving graph numerator, with adjunction
taken on the actual closed surface overlap. -/
private def graphOn (a b : CycleQ2LiteralProjectiveIntersections.Vertex) (W : S.Opens)
    (ha : W ≤ cover a) (hb : W ≤ cover b) : Sections (residueComplex t).X₃ W :=
  app (curveResidue t reg) W (edgeValue (curveForms t) (vertexOpen t) (numeratorCochain t V hV ht)
    a b ((curveToSurface t) ⁻¹ᵁ W) (curveSub t ha) (curveSub t hb))

private def refinedValue {L M N : Type} [SemilatticeInf L] (A : M → L) (B : N → L)
    {F : L → Type} (g : ∀ a b W, W ≤ B a → W ≤ B b → F W) (i j : M × N) (W : L)
    (hi : W ≤ A i.1 ⊓ B i.2) (hj : W ≤ A j.1 ⊓ B j.2) : F W :=
  g i.2 j.2 W (hi.trans inf_le_right) (hj.trans inf_le_right)

private def pivotGraph (a b : VertexIndex) (W : S.Opens) (ha : W ≤ pivotCover a) (hb : W ≤ pivotCover b) :
    Sections (residueComplex t).X₃ W := graphOn t reg ht V hV a.1 b.1 W (ha.trans inf_le_left) (hb.trans inf_le_left)

private abbrev closedAtlas (i : Fin N) := signedInclusion ⁻¹ᵁ markedAtlas i

/-- Adjunction of the computed native graph numerator on the common cover. -/
def graphResidue (i j : Index) (W : S.Opens) (hi : W ≤ closedOpen i) (hj : W ≤ closedOpen j) :
    Sections (residueComplex t).X₃ W :=
  refinedValue closedAtlas pivotCover (pivotGraph t reg ht V hV) i j W hi hj

theorem signedPole_graphResidue (i j : Index) (W : S.Opens) (hi : W ≤ closedOpen i) (hj : W ≤ closedOpen j) :
    app (residueComplex t).g W (edgeValue (residueComplex t).X₂ closedOpen (signedPole t reg ht) i j W hi hj) =
      graphResidue t reg ht V hV i j W hi hj := by
  unfold graphResidue refinedValue pivotGraph graphOn
  rw [numerator_cochain_eq]
  exact signedPole_residue t reg ht V hV i j W hi hj

include reg in
private theorem frame_kernel {W : S.Opens} (j : CycleQ2SeedSectionDivisorTransitions.FrameData W) :
    RingHom.ker ((curveToSurface t).app W).hom = Ideal.span {frameEquation t j} := by
  let E := CycleQ2GeometricIntrinsicNormal.kernelIdealSectionEquiv (curveToSurface t) W
  let F := CycleQ2LiteralMovingResiduePole.frame t reg j
  have coord (r : Γ(S,W)) : (E (F r) : Γ(S,W)) = r * frameEquation t j :=
    CycleQ2SeedSectionDivisorFrames.curveIdealFrame_coordinate t reg j.chart W j.within j.pivot j.pivotUnit j.pivot_eq r
  apply le_antisymm
  · intro x hx
    obtain ⟨a,ha⟩ := (F.trans E).surjective ⟨x,hx⟩
    apply Ideal.mem_span_singleton.mpr
    exact ⟨a, (congrArg Subtype.val ha).symm.trans ((coord a).trans (mul_comm _ _))⟩
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    have h := (E (F 1)).property
    rwa [coord, one_mul] at h

private theorem unique_unit_of_span {R : Type} [CommRing R] (a b : R)
    (hb : IsSMulRegular R b) (hs : Ideal.span {a} = Ideal.span {b}) :
    ∃! u : Rˣ, a = (u : R) * b := by
  obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp (hs.le (Ideal.subset_span (Set.mem_singleton a)))
  obtain ⟨s,hs'⟩ := Ideal.mem_span_singleton.mp (hs.ge (Ideal.subset_span (Set.mem_singleton b)))
  have h1 : r * s = 1 := by
    apply hb
    change b * (r * s) = b * 1
    rw [← mul_assoc, ← hr, ← hs', mul_one]
  let u : Rˣ := ⟨r,s,h1,(mul_comm s r).trans h1⟩
  refine ⟨u, hr.trans (mul_comm _ _), ?_⟩
  intro v hv
  apply Units.ext
  apply hb
  change b * (v : R) = b * r
  rw [mul_comm b (v : R), ← hv, hr]

include reg in
/-- The actual specialized moving equation and the original marked frame differ
by a unique unit on every affine common subopen. -/
theorem moving_equation_unit {W : S.Opens} (hW : IsAffineOpen W)
    (j : CycleQ2SeedSectionDivisorTransitions.FrameData W) (p : CycleQ2SegreCech.Chart)
    (hp : W ≤ CycleQ2CartierEdgeDivisor.toIncidence ⁻¹ᵁ
      CycleQ2RelativeConstantCurve.relativePivotOpen CycleQ2IncidenceEtaleParameter.incidencePoint p) :
    ∃! u : Γ(S,W)ˣ, CycleQ2CartierEdgeDivisor.toIncidence.appLE _ W hp
      (CycleQ2RelativeConstantCurve.relativeEquationSection CycleQ2IncidenceEtaleParameter.incidencePoint t p) =
      (u : Γ(S,W)) * frameEquation t j := by
  apply unique_unit_of_span
  · exact CycleQ2SeedSectionDivisorFrames.curveEquation_regular_on_pivot t reg j.chart W j.within
      j.pivot j.pivotUnit j.pivot_eq
  · exact (CycleQ2CartierEdgeDivisor.marked_kernel t p hW hp).symm.trans (frame_kernel t reg j)

section MovingFrame
open CycleQ2SeedSectionDivisorTransitions (FrameData)
open CycleQ2CartierEdgeDivisor (toIncidence)
open CycleQ2RelativeConstantCurve (relativePivotOpen relativeEquationSection)
open CycleQ2IncidenceEtaleParameter (incidencePoint)

variable {W : S.Opens} (hW : IsAffineOpen W) (j : FrameData W) (p : CycleQ2SegreCech.Chart)
    (hp : W ≤ toIncidence ⁻¹ᵁ relativePivotOpen incidencePoint p)

/-- The unique scalar converting the moving generator into the native ideal frame. -/
def movingUnit : Γ(S,W)ˣ := (moving_equation_unit t reg hW j p hp).exists.choose

theorem movingUnit_eq : toIncidence.appLE _ W hp (relativeEquationSection incidencePoint t p) =
    (movingUnit t reg hW j p hp : Γ(S,W)) * frameEquation t j :=
  (moving_equation_unit t reg hW j p hp).exists.choose_spec

/-- Interpret a canonical numerator written with the actual moving denominator
as a pole of the original marked curve. -/
def movingPoleMap : CanonicalForms.val.obj (op W) →+ (residueComplex t).X₂.obj.obj (op W) :=
  (poleMap t reg j).comp
    (DistribSMul.toAddMonoidHom _ ((movingUnit t reg hW j p hp)⁻¹ : Γ(S,W)ˣ).val)

/-- Division by the pulled moving equation sends a multiple of that equation
to precisely the original regular inclusion. -/
theorem movingPoleMap_regular (z : CanonicalForms.val.obj (op W)) :
    movingPoleMap t reg hW j p hp (toIncidence.appLE _ W hp (relativeEquationSection incidencePoint t p) • z) =
      app (residueComplex t).f W z := by
  change poleMap t reg j (((movingUnit t reg hW j p hp)⁻¹ : Γ(S,W)ˣ).val •
    (toIncidence.appLE _ W hp (relativeEquationSection incidencePoint t p) • z)) = _
  rw [movingUnit_eq t reg hW j p hp, smul_smul, ← mul_assoc, Units.inv_mul, one_mul]
  exact (regular_eq_poleOfNumerator t reg j z).symm

end MovingFrame

private abbrev signedFaces := -(referenceFaces t reg)
private abbrev signedClosed := CycleQ2OrderedFaceDescent.neg_closed _ _ _ (reference_closed t reg)

theorem signedPole_connecting :
    let b := signedPole t reg ht
    ∃ hz : IsOneCocycle (residueComplex t).X₃ closedOpen (mapOne closedOpen (residueComplex t).g b),
      residueConnecting t reg ⊤ (cechOneClass closedOpen closed_cover _ hz) = -positiveFaceClass t reg := by
  have hb (i j k : Index) (W : S.Opens) (hi : W ≤ closedOpen i) (hj : W ≤ closedOpen j) (hk : W ≤ closedOpen k) :
      boundaryValue (residueComplex t).X₂ closedOpen (signedPole t reg ht) i j k W hi hj hk =
        app (residueComplex t).f W (faceValue _ closedOpen (signedFaces t reg) i j k W hi hj hk) := by
    rw [signedPole_boundary]
    simp only [signedFaces, faceValue, Pi.neg_apply, map_neg]
  refine ⟨primitive_image_closed closedOpen _ _ _ hb, ?_⟩
  have h := sheafClass_connecting closedOpen (residueShortExact t reg) closed_cover (signedPole t reg ht)
    (signedFaces t reg) (signedClosed t reg) hb
  exact h.trans ((sheafClass_neg _ _ _ (reference_closed t reg) closed_cover).trans
    (congrArg Neg.neg (marked_refinement t reg)))

open CycleQ2LiteralAbelJacobiEvaluationDerived (testCover evaluatedTest evaluatedTest_closed)
private abbrev curveWithin (i : Index) (W : S.Opens) (hi : W ≤ closedOpen i) :=
  (curveSub t (hi.trans (withinNative i))).trans (vertex_le_test t V hV (original i))

/-- The vertex correction for a change of test charts. On a common overlap
the signed pole residue is the new edge plus the first endpoint correction
minus the second one. -/
theorem signedPole_change_charts (i j : Index) (W : S.Opens) (hi : W ≤ closedOpen i) (hj : W ≤ closedOpen j)
    (p q : Fin 4) (hp : (curveToSurface t) ⁻¹ᵁ W ≤ testCover t V hV p)
    (hq : (curveToSurface t) ⁻¹ᵁ W ≤ testCover t V hV q) :
    let e := edgeValue (curveForms t) (testCover t V hV) (evaluatedTest t ht V hV)
    let U := (curveToSurface t) ⁻¹ᵁ W
    app (residueComplex t).g W (edgeValue (residueComplex t).X₂ closedOpen (signedPole t reg ht) i j W hi hj) =
      app (curveResidue t reg) W (e p q U hp hq +
        e (chartIndex (original i)) p U (curveWithin t V hV i W hi) hp -
        e (chartIndex (original j)) q U (curveWithin t V hV j W hj) hq) := by
  rw [signedPole_residue t reg ht V hV]
  apply congrArg
  unfold sourceCurveEdge
  rw [nativeTest_edge]
  let U := (curveToSurface t) ⁻¹ᵁ W
  let ha := curveWithin t V hV i W hi
  let hb := curveWithin t V hV j W hj
  have h₁ := evaluatedTest_closed t ht V hV (chartIndex (original i)) (chartIndex (original j)) q U ha hb hq
  have h₂ := evaluatedTest_closed t ht V hV (chartIndex (original i)) p q U ha hp hq
  dsimp only [edgeValue]
  linear_combination (norm := abel) h₂ - h₁

local instance (X : TopCat.{0}) : HasExt.{1} (AbSheaf X) := HasExt.standard _

private theorem nonzero_of_image {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    {x : A} {y : B} (h : f x = y) (hy : y ≠ 0) : x ≠ 0 :=
  fun he => hy (h.symm.trans ((congrArg f he).trans (map_zero f)))

private theorem exists_value_of_class {X : TopCat.{0}} {ι : Type} [Fintype ι]
    {P F : AbSheaf X} (U : ι → TopologicalSpace.Opens X) (hU : iSup U = ⊤) (q : P ⟶ F)
    (b : One P U) (hc : IsOneCocycle F U (mapOne U q b))
    (hn : cechOneClass U hU (mapOne U q b) hc ≠ 0)
    (G : ∀ i j W, W ≤ U i → W ≤ U j → Sections F W)
    (hg : ∀ i j W hi hj, app q W (edgeValue P U b i j W hi hj) = G i j W hi hj) :
    ∃ i j W hi hj, G i j W hi hj ≠ 0 := by
  classical
  by_contra h
  apply hn
  apply cechOneClass_eq_zero_of_primitive U hU _ hc (fun _ => 0)
  intro i j W hi hj
  have z : G i j W hi hj = 0 := by
    by_contra hnz
    exact h ⟨i,j,W,hi,hj,hnz⟩
  rw [map_zero, map_zero, sub_zero, edgeValue_mapOne, hg, z]

private theorem exists_value_of_connecting {X : TopCat.{0}} {ι : Type} [Fintype ι]
    {P F : AbSheaf X} (U : ι → TopologicalSpace.Opens X) (hU : iSup U = ⊤) (q : P ⟶ F)
    (b : One P U) {A : Type*} [AddCommGroup A] (d : F.H' 1 ⊤ →+ A) (y : A)
    (hy : y ≠ 0) (hc : ∃ hz : IsOneCocycle F U (mapOne U q b), d (cechOneClass U hU _ hz) = y)
    (G : ∀ i j W, W ≤ U i → W ≤ U j → Sections F W)
    (hg : ∀ i j W hi hj, app q W (edgeValue P U b i j W hi hj) = G i j W hi hj) :
    ∃ i j W hi hj, G i j W hi hj ≠ 0 := by
  obtain ⟨hz,h⟩ := hc
  exact exists_value_of_class U hU q b hz (nonzero_of_image d h hy) G hg

private theorem graph_nonzero :
    ∃ i j W hi hj, graphResidue t reg ht V hV i j W hi hj ≠ 0 :=
  exists_value_of_connecting closedOpen closed_cover (residueComplex t).g (signedPole t reg ht)
    (residueConnecting t reg ⊤) (-positiveFaceClass t reg) (neg_ne_zero.mpr (positiveFaceClass_ne_zero t reg))
    (signedPole_connecting t reg ht) (graphResidue t reg ht V hV) (signedPole_graphResidue t reg ht V hV)

private theorem nonzero_same_left {L M N : Type} [SemilatticeInf L] (A : M → L) (B : N → L)
    {F : L → Type} [∀ W, Zero (F W)] (g : ∀ a b W, W ≤ B a → W ≤ B b → F W)
    (h : ∃ i j W hi hj, refinedValue A B g i j W hi hj ≠ 0) :
    ∃ (i j : M × N) (W : L) (hi : W ≤ A i.1 ⊓ B i.2) (hj : W ≤ A j.1 ⊓ B j.2),
      i.1 = j.1 ∧ refinedValue A B g i j W hi hj ≠ 0 := by
  obtain ⟨i,j,W,hi,hj,hz⟩ := h
  exact ⟨i,(i.1,j.2),W,hi,le_inf (hi.trans inf_le_left) (hj.trans inf_le_right),rfl,hz⟩

/-- The two projections of the common cover are independent. Some graph residue
is already nonzero between vertices with identical moving chart. -/
theorem same_moving_chart_nonzero :
    ∃ (i j : Index) (W : S.Opens) (hi : W ≤ closedOpen i) (hj : W ≤ closedOpen j),
      i.1 = j.1 ∧ graphResidue t reg ht V hV i j W hi hj ≠ 0 :=
  nonzero_same_left closedAtlas pivotCover (pivotGraph t reg ht V hV) (graph_nonzero t reg ht V hV)

/-- On this common refinement an uncorrected raw projective edge cannot have
the graph residues on every overlap. All additive specializations and
contractions of the displayed zero numerator still vanish. -/
theorem raw_edge_mismatch :
    (∀ (a : Fin N) (U : T.Opens) (ha : U ≤ atlas a), pole t a a ha ha = 0) ∧
    ∃ (i j : Index) (W : S.Opens) (hi : W ≤ closedOpen i) (hj : W ≤ closedOpen j),
      i.1 = j.1 ∧ graphResidue t reg ht V hV i j W hi hj ≠ 0 := by
  refine ⟨?_, same_moving_chart_nonzero t reg ht V hV⟩
  intro a U ha
  unfold pole
  rw [CycleQ2CartierCechCup.edge_diagonal base atlas column column_closed, map_zero]

end SignedEdges

end CycleQ2CartierCommonCover
end
#print axioms CycleQ2CartierCommonCover.moving_refinement
#print axioms CycleQ2CartierCommonCover.marked_refinement
#print axioms CycleQ2CartierCommonCover.class_eq_from_poles
#print axioms CycleQ2CartierCommonCover.reference_residue
#print axioms CycleQ2CartierCommonCover.moving_equation_unit
#print axioms CycleQ2CartierCommonCover.movingPoleMap_regular
#print axioms CycleQ2CartierCommonCover.signedPole_boundary
#print axioms CycleQ2CartierCommonCover.signedPole_graphResidue
#print axioms CycleQ2CartierCommonCover.signedPole_connecting
#print axioms CycleQ2CartierCommonCover.raw_edge_mismatch
#print axioms CycleQ2CartierCommonCover.signedPole_change_charts

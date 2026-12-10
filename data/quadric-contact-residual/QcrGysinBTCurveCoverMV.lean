import Proposal.QcrGysinBTCoherentDescent
import Proposal.QcrGysinBTCurveMVSign
import Proposal.QcrGysinBTMVSourceGlue

/-!
# Affine restrictions of the incidence cover on the projection square

The union vertex uses the affine refinement `Xᵢ ∩ curveCoverⱼ`. Intersecting
an arbitrary affine with a union of two affines would not preserve affineness.
All four vertices retain the same indices, including empty and repeated opens.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open HodgeComputer.CechDeRham
open QcrSymbols QcrPfaffianFamily QcrCurveIncidence QcrTraceForm QcrTraceFormInstance
open QcrGysinClass QcrGysinClassClosing QcrGysinClassFinal
open QcrGysinBT QcrGysinBTFinal QcrGysinBTCoherentDescent
open QcrGysinBTGlobalCurveGysin QcrGysinBTGlobalCurveGysinClose
open QcrGysinBTCurveMVSign QcrGysinBTRegularNumerator
open QcrGysinBTFourNormal QcrGysinBTFourNormalClose
open QcrGysinBTRegularNumeratorSeal QcrGysinBTMVSourceGlue

attribute [local implicit_reducible] FinAffineCover.ofIsAffineOpen FinAffineCover.ofOpensFamily

namespace QcrGysinBTCurveCoverMV

/-- The projective projection opens, before imposing the hypersurface equation. -/
abbrev V (i : Fin 2) : ambientP5L.Opens := projectionAmbientOpen i

/-- The corresponding actual affine opens of the hypersurface product. -/
abbrev X (i : Fin 2) : ambientXL.Opens := ambientProjectionOpen i

abbrev V₀ : ambientP5L.Opens := V 0
abbrev V₁ : ambientP5L.Opens := V 1

abbrev X₀ : ambientXL.Opens := X 0
abbrev X₁ : ambientXL.Opens := X 1
abbrev N_X : ambientXL.Opens := X₀ ⊔ X₁
abbrev X₀₁ : ambientXL.Opens := X₀ ⊓ X₁

theorem X_isAffine (i : Fin 2) : IsAffineOpen (X i) :=
  ambientProjectionOpen_isAffineOpen i

theorem X₀₁_isAffine : IsAffineOpen X₀₁ := (X_isAffine 0).inf (X_isAffine 1)

theorem X_eq_preimage (i : Fin 2) : X i = ambientToProjective ⁻¹ᵁ V i :=
  (Scheme.Hom.comp_preimage prX QcrHypersurfaceBridge.iX (projectionOpen i)).symm.trans
    (productDivisorChart_preimage (projectionOpen i))

/-- Exact pullback of the overlap, with the original ordering of the two opens. -/
theorem overlap_preimage : iC ⁻¹ᵁ X₀₁ = curveOpen0 ⊓ curveOpen1 := by
  rw [Scheme.Hom.preimage_inf, iC_preimage_ambientProjectionOpen,
    iC_preimage_ambientProjectionOpen]

/-- The complete regular-data proposition on an affine open. -/
def RegularData (W : ambientXL.Opens) (hW : IsAffineOpen W) : Prop :=
  W ≤ U_C ∨ ∃ t : Fin 3 → Sec sAmbientXL W,
    IsPermRegular (Sec sAmbientXL W) t ∧
    iC.ker.ideal ⟨W, hW⟩ = Ideal.span (Set.range t) ∧
    (U_C ⊓ W = ⨆ i, ambientXL.basicOpen (secToΓ sAmbientXL W (t i))) ∧
    ∃ b : Module.Basis (Fin 3 ⊕ Fin 3) (Sec sAmbientXL W)
        (KaehlerDifferential GenericField (Sec sAmbientXL W)),
      ∀ i, b (Sum.inl i) = KaehlerDifferential.D GenericField (Sec sAmbientXL W) (t i)

/-- Restrict the frozen regular-data theorem along any affine subopen. -/
theorem regularData_restrict {q : ℕ} (α : Fin (q + 1) → Fin curveCover.m)
    {W : ambientXL.Opens} (hW : IsAffineOpen W) (h : W ≤ curveCover.inter α) :
    RegularData W hW := by
  obtain hα | ⟨t, _, ht, _, b, hb⟩ := curveCover_inter_regular_data α
  · exact Or.inl (h.trans hα)
  · let c : CurveDifferentialChart (curveCover.inter α) :=
      ⟨curveCover.inter_isAffine α, t, ht, ⟨b, hb⟩⟩
    let d := curveChart_restrict c hW h
    exact Or.inr ⟨d.generators, curveChart_generators_regular d, d.ideal_eq,
      curveComplement_eq_basicOpenSup_of_span W hW d.generators d.ideal_eq, d.coordinates⟩

/-- In particular the original fixed-index family restricts on either affine vertex. -/
theorem X_inter_regular_data (i : Fin 2) {q : ℕ}
    (α : Fin (q + 1) → Fin curveCover.m) :
    RegularData (X i ⊓ curveCover.inter α)
      ((X_isAffine i).inf (curveCover.inter_isAffine α)) :=
  regularData_restrict α _ inf_le_right

theorem overlap_inter_regular_data {q : ℕ} (α : Fin (q + 1) → Fin curveCover.m) :
    RegularData (X₀₁ ⊓ curveCover.inter α)
      (X₀₁_isAffine.inf (curveCover.inter_isAffine α)) :=
  regularData_restrict α _ inf_le_right

/-- One index set for all four vertices of the square. -/
abbrev coverSize : ℕ := 2 * curveCover.m

def affineFamily (k : Fin coverSize) : ambientXL.Opens :=
  X (finProdFinEquiv.symm k).1 ⊓ curveCover.open_ (finProdFinEquiv.symm k).2

theorem affineFamily_isAffine (k : Fin coverSize) : IsAffineOpen (affineFamily k) :=
  (X_isAffine _).inf (curveCover.isAffine _)

theorem affineFamily_le (k : Fin coverSize) : affineFamily k ≤ N_X :=
  inf_le_left.trans (by
    have hi : (finProdFinEquiv.symm k).1 = 0 ∨ (finProdFinEquiv.symm k).1 = 1 := by omega
    rcases hi with hi | hi
    · rw [hi]; exact le_sup_left
    · rw [hi]; exact le_sup_right)

theorem affineFamily_covers : ⨆ k, affineFamily k = N_X := by
  apply le_antisymm (iSup_le affineFamily_le)
  intro x hx
  have hc : x ∈ ⨆ j, curveCover.open_ j := by rw [curveCover.covers]; trivial
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hc
  rcases hx with hx | hx
  · exact Opens.mem_iSup.mpr ⟨finProdFinEquiv (0, j), by
      change x ∈ affineFamily (finProdFinEquiv (_, j))
      simpa only [affineFamily, Equiv.symm_apply_apply] using
        (show x ∈ X _ ⊓ curveCover.open_ j from ⟨hx, hj⟩)⟩
  · exact Opens.mem_iSup.mpr ⟨finProdFinEquiv (1, j), by
      change x ∈ affineFamily (finProdFinEquiv (_, j))
      simpa only [affineFamily, Equiv.symm_apply_apply] using
        (show x ∈ X _ ⊓ curveCover.open_ j from ⟨hx, hj⟩)⟩

/-- The four Mayer–Vietoris vertices. -/
inductive Vertex | union | left | right | overlap

def vertexOpen : Vertex → ambientXL.Opens
  | .union => N_X
  | .left => X₀
  | .right => X₁
  | .overlap => X₀₁

theorem vertexOpen_le (v : Vertex) : vertexOpen v ≤ N_X := by
  cases v
  · exact le_rfl
  · exact le_sup_left
  · exact le_sup_right
  · exact inf_le_left.trans le_sup_left

/-- Fixed-index ambient families for use as outer Čech families. -/
def restrictedFamily (v : Vertex) (k : Fin coverSize) : ambientXL.Opens :=
  vertexOpen v ⊓ affineFamily k

theorem restrictedFamily_isAffine (v : Vertex) (k : Fin coverSize) :
    IsAffineOpen (restrictedFamily v k) := by
  cases v with
  | union =>
    change IsAffineOpen (N_X ⊓ affineFamily k)
    rw [inf_eq_right.mpr (affineFamily_le k)]
    exact affineFamily_isAffine k
  | left => exact (X_isAffine 0).inf (affineFamily_isAffine k)
  | right => exact (X_isAffine 1).inf (affineFamily_isAffine k)
  | overlap => exact X₀₁_isAffine.inf (affineFamily_isAffine k)

theorem restrictedFamily_covers (v : Vertex) : ⨆ k, restrictedFamily v k = vertexOpen v := by
  change (⨆ k, vertexOpen v ⊓ affineFamily k) = vertexOpen v
  rw [← inf_iSup_eq, affineFamily_covers,
    inf_eq_left.mpr (vertexOpen_le v)]

def restrictedCover (v : Vertex) : FinAffineCover (vertexOpen v).toScheme :=
  FinAffineCover.ofOpensFamily (restrictedFamily v) (fun _ ↦ inf_le_left)
    (restrictedFamily_isAffine v) (restrictedFamily_covers v)

theorem restrictedInter_isAffine (v : Vertex) {q : ℕ}
    (α : Fin (q + 1) → Fin coverSize) :
    IsAffineOpen (opensInter (restrictedFamily v) α) :=
  IsAffineOpen.iInf (fun k ↦ restrictedFamily_isAffine v (α k))

theorem restrictedInter_le_curveInter (v : Vertex) {q : ℕ}
    (α : Fin (q + 1) → Fin coverSize) :
    opensInter (restrictedFamily v) α ≤
      curveCover.inter (fun k ↦ (finProdFinEquiv.symm (α k)).2) := by
  intro x hx
  exact (mem_opensInter _ _ _).mpr fun k ↦
    (opensInter_le (restrictedFamily v) α k hx).2.2

/-- Every tuple at every vertex has the full regular-sequence and basis data. -/
theorem restrictedInter_regular_data (v : Vertex) {q : ℕ}
    (α : Fin (q + 1) → Fin coverSize) :
    RegularData (opensInter (restrictedFamily v) α) (restrictedInter_isAffine v α) :=
  regularData_restrict _ _ (restrictedInter_le_curveInter v α)

/-- Every restriction uses the identity function on the fixed index set. -/
theorem restrictedFamily_refinement {v w : Vertex} (h : vertexOpen w ≤ vertexOpen v)
    (k : Fin coverSize) : restrictedFamily w k ≤ restrictedFamily v (id k) :=
  inf_le_inf_right _ h

theorem restriction_cube (k : Fin coverSize) :
    restrictedFamily .left k ≤ restrictedFamily .union k ∧
    restrictedFamily .right k ≤ restrictedFamily .union k ∧
    restrictedFamily .overlap k ≤ restrictedFamily .left k ∧
    restrictedFamily .overlap k ≤ restrictedFamily .right k :=
  ⟨restrictedFamily_refinement le_sup_left k,
    restrictedFamily_refinement le_sup_right k,
    restrictedFamily_refinement inf_le_left k,
    restrictedFamily_refinement inf_le_right k⟩

/-- Intersecting a larger vertex family with a smaller vertex is exact equality. -/
theorem restrictedFamily_restrict {v w : Vertex} (h : vertexOpen w ≤ vertexOpen v) :
    (fun k ↦ vertexOpen w ⊓ restrictedFamily v k) = restrictedFamily w := by
  funext k
  change vertexOpen w ⊓ (vertexOpen v ⊓ affineFamily k) = vertexOpen w ⊓ affineFamily k
  rw [← inf_assoc, inf_eq_left.mpr h]

/-- The tuple intersections are exactly the intersections used by outer restrictions. -/
theorem restrictedInter_eq (v : Vertex) {q : ℕ} (α : Fin (q + 1) → Fin coverSize) :
    opensInter (restrictedFamily v) α = vertexOpen v ⊓ opensInter affineFamily α :=
  opensInter_inf_left_fam _ _ _

/-- The two paths through the restriction square are literally the same index map. -/
theorem restriction_cube_indices :
    (id : Fin coverSize → Fin coverSize) ∘ id = id := rfl

/-- Pullback of every retained overlap member, in the original curve scheme. -/
def sourceOverlapFamily (k : Fin coverSize) : genericCurveScheme.Opens :=
  iC ⁻¹ᵁ restrictedFamily .overlap k

theorem sourceOverlapFamily_le (k : Fin coverSize) :
    sourceOverlapFamily k ≤ curveOpen0 ⊓ curveOpen1 :=
  (iC.preimage_mono inf_le_left).trans overlap_preimage.le

theorem sourceOverlapFamily_isAffine (k : Fin coverSize) :
    IsAffineOpen (sourceOverlapFamily k) :=
  (restrictedFamily_isAffine .overlap k).preimage iC

theorem sourceOverlapFamily_covers :
    ⨆ k, sourceOverlapFamily k = curveOpen0 ⊓ curveOpen1 := by
  change (⨆ k, iC ⁻¹ᵁ restrictedFamily .overlap k) = _
  rw [← Scheme.Hom.preimage_iSup, restrictedFamily_covers]
  exact overlap_preimage

/-- The actual pulled-back affine cover of the single affine curve overlap. -/
def sourceOverlapCover : FinAffineCover (curveOpen0 ⊓ curveOpen1).toScheme :=
  FinAffineCover.ofOpensFamily sourceOverlapFamily sourceOverlapFamily_le
    sourceOverlapFamily_isAffine sourceOverlapFamily_covers

/-- Strict comparison with the single affine open uses the constant index `0`. -/
abbrev overlapSingleCover : FinAffineCover (curveOpen0 ⊓ curveOpen1).toScheme :=
  FinAffineCover.ofIsAffineOpen (curveOpen0_isAffine.inf curveOpen1_isAffine)

theorem sourceOverlap_refines_single (k : Fin coverSize) :
    sourceOverlapCover.open_ k ≤ overlapSingleCover.open_ ⟨0, by change 0 < 1; decide⟩ := by
  intro x _
  exact x.property

/-- The strict chain comparison from the single affine overlap to its pulled-back cover. -/
def sourceOverlapComparison :
    KChainMap (cechDeRhamComplex ((curveOpen0 ⊓ curveOpen1).ι ≫ curveToK) overlapSingleCover)
      (cechDeRhamComplex ((curveOpen0 ⊓ curveOpen1).ι ≫ curveToK) sourceOverlapCover) :=
  refinementMap _ overlapSingleCover sourceOverlapCover
    (fun _ ↦ ⟨0, by change 0 < 1; decide⟩) sourceOverlap_refines_single

/-- Restriction of any three-form is a closed `(3,0)` Čech cochain. -/
def overlapThreeCocycle
    (θ : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3) :
    ClosedCech ((curveOpen0 ⊓ curveOpen1).ι ≫ curveToK) sourceOverlapCover 3 0 :=
  curveOverlapThreeCocycle sourceOverlapCover θ

/-- The component is direct restriction of the original overlap form. -/
theorem overlapThreeCocycle_apply
    (θ : deRhamSec curveToK (curveOpen0 ⊓ curveOpen1) 3)
    (α : Fin 1 → Fin coverSize) :
    (overlapThreeCocycle θ).val α =
      deRhamSecRes ((curveOpen0 ⊓ curveOpen1).ι ≫ curveToK) le_top 3
        (deRhamMap (secPullback (f := (curveOpen0 ⊓ curveOpen1).ι) rfl
          (show (⊤ : (curveOpen0 ⊓ curveOpen1).toScheme.Opens) ≤
            (curveOpen0 ⊓ curveOpen1).ι ⁻¹ᵁ (curveOpen0 ⊓ curveOpen1)
            from fun x _ ↦ x.property)) 3 θ) := rfl

/-- The normalization-chart open immersion into the hypersurface product. -/
abbrev normalizationMap : ambientProjectionChart 0 ⟶ ambientXL :=
  CategoryTheory.Limits.pullback.fst (prX ≫ QcrHypersurfaceBridge.iX) (projectionChartι 0)

private theorem normalizationMap_range : normalizationMap.opensRange = X₀ := by
  rw [Scheme.Hom.opensRange_pullbackFst, Proj.opensRange_awayι]
  rfl

/-- The second projection form, as a section on normalization chart zero. -/
def overlapParameterSection : Γ(ambientProjectionChart 0, ⊤) :=
  ambientPolynomialMap 0 (projectionForms 1)

private theorem overlapParameterSection_basicOpen :
    (ambientProjectionChart 0).basicOpen overlapParameterSection =
      normalizationMap ⁻¹ᵁ X₁ := by
  have he : overlapParameterSection = projectiveToAmbientSections 0
      (projectivePolynomialMap 0 (projectionForms (R := GenericField) 1)) := by
    change relativeToAmbientSections 0 (normalizedPolynomialMap 0 (projectionForms 1)) = _
    rw [← projectionForms_map 1, normalizedPolynomialMap_map]
    exact RingHom.congr_fun (relativeToAmbientSections_includeRight 0) _
  rw [he]
  change (ambientProjectionChart 0).basicOpen
    ((ambientChartToProjectiveSpec 0).appTop
      ((Scheme.ΓSpecIso _).inv (projectivePolynomialMap 0 (projectionForms 1)))) = _
  rw [← Scheme.preimage_basicOpen_top, basicOpen_eq_of_affine]
  have hp : projectionChartι 0 ⁻¹ᵁ projectionOpen 1 =
      PrimeSpectrum.basicOpen (projectivePolynomialMap 0 (projectionForms 1)) := by
    rw [projectionOpen, Proj.awayι_preimage_basicOpen projectiveGrading
      (projectionForms_mem_grading 0) Nat.zero_lt_one (projectionForms_mem_grading 1)
      Nat.zero_lt_one]
    congr 1
    apply HomogeneousLocalization.val_injective
    rw [projectivePolynomialMap_homogeneousFraction 0 1 _ (projectionForms_mem_grading 1)]
    simp only [HomogeneousLocalization.Away.isLocalizationElem,
      HomogeneousLocalization.Away.val_mk, pow_one]
  calc
    _ = ambientChartToProjectiveSpec 0 ⁻¹ᵁ (projectionChartι 0 ⁻¹ᵁ projectionOpen 1) :=
      congrArg (fun U ↦ ambientChartToProjectiveSpec 0 ⁻¹ᵁ U) hp.symm
    _ = (ambientChartToProjectiveSpec 0 ≫ projectionChartι 0) ⁻¹ᵁ projectionOpen 1 :=
      (Scheme.Hom.comp_preimage _ _ _).symm
    _ = _ := congrArg (fun f ↦ f ⁻¹ᵁ projectionOpen 1)
      (CategoryTheory.Limits.pullback.condition).symm

/-- The affine overlap inside normalization chart zero. -/
abbrev normalizationOverlap : (ambientProjectionChart 0).Opens :=
  (ambientProjectionChart 0).basicOpen overlapParameterSection

private theorem normalizationOverlap_image : normalizationMap ''ᵁ normalizationOverlap = X₀₁ := by
  change normalizationMap ''ᵁ ((ambientProjectionChart 0).basicOpen overlapParameterSection) = _
  rw [overlapParameterSection_basicOpen, Scheme.Hom.image_preimage_eq_opensRange_inf,
    normalizationMap_range]

private theorem normalizationOverlap_isAffine : IsAffineOpen normalizationOverlap :=
  (isAffineOpen_top _).basicOpen _

/-- Evaluation of the original six coordinates on the overlap. -/
def overlapPolynomialSections : SpatialPolynomial →+* Γ(ambientProjectionChart 0, normalizationOverlap) :=
  ((ambientProjectionChart 0).presheaf.map (homOfLE (le_top : normalizationOverlap ≤ ⊤)).op).hom.comp
    (ambientPolynomialMap 0)

private theorem overlapPolynomialSections_normalization :
    overlapPolynomialSections (projectionForms 0) = 1 := by
  unfold overlapPolynomialSections
  rw [RingHom.comp_apply]
  have h : ambientPolynomialMap 0 (projectionForms 0) = 1 := by
    change relativeToAmbientSections 0 (normalizedPolynomialMap 0 (projectionForms 0)) = 1
    rw [normalizedPolynomialMap_normalization, map_one]
  rw [h, map_one]

private def overlapParameterPolynomialMap : Polynomial PfaffianField →+*
    Γ(ambientProjectionChart 0, normalizationOverlap) :=
  Polynomial.eval₂RingHom (overlapPolynomialSections.comp MvPolynomial.C)
    (overlapPolynomialSections (projectionForms 1))

private def overlapLaurentMap : R →+* Γ(ambientProjectionChart 0, normalizationOverlap) :=
  IsLocalization.Away.lift (Polynomial.X : Polynomial PfaffianField)
    (g := overlapParameterPolynomialMap) (by
    rw [overlapParameterPolynomialMap, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    exact (ambientProjectionChart 0).toRingedSpace.isUnit_res_basicOpen overlapParameterSection)

/-- The Laurent overlap algebra evaluated on the actual hypersurface overlap. -/
def overlapChartSections : S →+* Γ(ambientProjectionChart 0, normalizationOverlap) :=
  MvPolynomial.eval₂Hom overlapLaurentMap
    (fun k ↦ overlapPolynomialSections (MvPolynomial.X (Fin.natAdd 2 k)))

private theorem overlapChartSections_C_algebraMap (p : Polynomial PfaffianField) :
    overlapChartSections (MvPolynomial.C (algebraMap (Polynomial PfaffianField) R p)) =
      overlapParameterPolynomialMap p := by
  simp only [overlapChartSections, MvPolynomial.eval₂Hom_C, overlapLaurentMap,
    IsLocalization.Away.lift_eq]

private theorem overlapChartSections_C_field (c : PfaffianField) :
    overlapChartSections (MvPolynomial.C (algebraMap PfaffianField R c)) =
      overlapPolynomialSections (MvPolynomial.C c) := by
  rw [IsScalarTower.algebraMap_apply PfaffianField (Polynomial PfaffianField) R]
  change overlapChartSections (MvPolynomial.C
    (algebraMap (Polynomial PfaffianField) R (Polynomial.C c))) = _
  rw [overlapChartSections_C_algebraMap]
  exact Polynomial.eval₂_C _ _

private theorem overlapChartSections_C_parameter :
    overlapChartSections (MvPolynomial.C overlapParameter) =
      overlapPolynomialSections (projectionForms 1) := by
  rw [overlapParameter, overlapChartSections_C_algebraMap]
  exact Polynomial.eval₂_X _ _

private theorem overlapChartSections_X (k : Fin 4) :
    overlapChartSections (MvPolynomial.X k) =
      overlapPolynomialSections (MvPolynomial.X (Fin.natAdd 2 k)) :=
  MvPolynomial.eval₂_X _ _ _

attribute [local irreducible] overlapPolynomialSections overlapChartSections

/-- The split coordinates evaluate to the original normalized coordinates. -/
theorem overlapChartSections_polynomial (p : SpatialPolynomial) :
    overlapChartSections (overlapPolynomialMap p) = overlapPolynomialSections p := by
  apply RingHom.congr_fun (f := overlapChartSections.comp overlapPolynomialMap)
    (g := overlapPolynomialSections) _ p
  apply MvPolynomial.ringHom_ext
  · intro c
    simpa only [RingHom.comp_apply, overlapPolynomialMap, splitProjectionPolynomialMap,
      MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C] using overlapChartSections_C_field c
  · intro k
    have hn := overlapPolynomialSections_normalization
    change overlapPolynomialSections
      (MvPolynomial.X 0 + MvPolynomial.X 2 + MvPolynomial.X 4) = 1 at hn
    rw [map_add, map_add] at hn
    simp only [RingHom.comp_apply, overlapPolynomialMap, splitProjectionPolynomialMap,
      MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
    fin_cases k
    · change overlapChartSections (1 - MvPolynomial.X 0 - MvPolynomial.X 2) =
        overlapPolynomialSections (MvPolynomial.X 0)
      rw [map_sub, map_sub, map_one, overlapChartSections_X, overlapChartSections_X]
      change 1 - overlapPolynomialSections (MvPolynomial.X 2) -
        overlapPolynomialSections (MvPolynomial.X 4) = overlapPolynomialSections (MvPolynomial.X 0)
      linear_combination -hn
    · change overlapChartSections
        (MvPolynomial.C overlapParameter - MvPolynomial.X 1 - MvPolynomial.X 3) =
          overlapPolynomialSections (MvPolynomial.X 1)
      rw [map_sub, map_sub, overlapChartSections_C_parameter,
        overlapChartSections_X, overlapChartSections_X]
      change overlapPolynomialSections
        (MvPolynomial.X 1 + MvPolynomial.X 3 + MvPolynomial.X 5) - _ - _ = _
      rw [map_add, map_add]
      change overlapPolynomialSections (MvPolynomial.X 1) +
        overlapPolynomialSections (MvPolynomial.X 3) + overlapPolynomialSections (MvPolynomial.X 5) -
        overlapPolynomialSections (MvPolynomial.X 3) - overlapPolynomialSections (MvPolynomial.X 5) =
          overlapPolynomialSections (MvPolynomial.X 1)
      abel
    · exact overlapChartSections_X 0
    · exact overlapChartSections_X 1
    · exact overlapChartSections_X 2
    · exact overlapChartSections_X 3

/-- Sections on the actual overlap, without changing its geometric open. -/
def overlapSections : S →+* Γ(ambientXL, normalizationMap ''ᵁ normalizationOverlap) :=
  ((normalizationMap.appIso normalizationOverlap).inv.hom).comp overlapChartSections

/-- Principal localization of the hypersurface overlap at an overlap polynomial. -/
def W (g : S) : ambientXL.Opens := ambientXL.basicOpen (overlapSections g)

theorem W_le_overlap (g : S) : W g ≤ X₀₁ :=
  (ambientXL.basicOpen_le _).trans normalizationOverlap_image.le

theorem W_isAffine (g : S) : IsAffineOpen (W g) :=
  (normalizationOverlap_isAffine.image_of_isOpenImmersion normalizationMap).basicOpen _

private theorem normalization_curveIdeal :
    (curveAffineIdeal 0).map (ambientPolynomialMap 0) =
      (iC.ker.comap normalizationMap).ideal ⟨⊤, isAffineOpen_top _⟩ := by
  rw [curveIdeal_comap_normalization, curveIntoAmbientChart_ker_eq_span,
    ← ambientCurveSectionEval_ker_eq_span, ambientCurveSectionEval_ker_eq_map_incidenceIdeal]
  rw [curveAffineIdeal, Ideal.map_sup, Ideal.map_span, Set.image_singleton]
  have hn : ambientPolynomialMap 0 (projectionForms 0) = 1 := by
    change relativeToAmbientSections 0 (normalizedPolynomialMap 0 (projectionForms 0)) = 1
    rw [normalizedPolynomialMap_normalization, map_one]
  rw [map_sub, hn, map_one, sub_self, Ideal.span_singleton_zero, sup_bot_eq]

/-- The Laurent overlap ideal is the actual scheme-theoretic incidence ideal. -/
theorem overlapChartSections_ideal :
    overlapCurveIdeal.map overlapChartSections =
      (iC.ker.comap normalizationMap).ideal
        ⟨normalizationOverlap, normalizationOverlap_isAffine⟩ := by
  rw [overlapCurveIdeal, Ideal.map_map]
  have he : overlapChartSections.comp overlapPolynomialMap = overlapPolynomialSections :=
    RingHom.ext overlapChartSections_polynomial
  rw [he, overlapPolynomialSections, ← Ideal.map_map, normalization_curveIdeal]
  exact (iC.ker.comap normalizationMap).map_ideal
    (U := ⟨normalizationOverlap, normalizationOverlap_isAffine⟩)
    (V := ⟨⊤, isAffineOpen_top _⟩) (show normalizationOverlap ≤ ⊤ from le_top)

/-- Transport through the open-chart isomorphism preserves the exact ideal. -/
theorem overlapSections_ideal :
    overlapCurveIdeal.map overlapSections =
      iC.ker.ideal ⟨normalizationMap ''ᵁ normalizationOverlap,
        normalizationOverlap_isAffine.image_of_isOpenImmersion normalizationMap⟩ := by
  rw [overlapSections, ← Ideal.map_map, overlapChartSections_ideal,
    Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  exact Ideal.map_comap_of_surjective _
    (ConcreteCategory.bijective_of_isIso (normalizationMap.appIso normalizationOverlap).inv).2 _

/-- Inverting any member of the curve ideal removes the curve. -/
theorem W_le_complement (g : S) (hg : g ∈ overlapCurveIdeal) : W g ≤ U_C := by
  have hm : overlapSections g ∈ iC.ker.ideal
      ⟨normalizationMap ''ᵁ normalizationOverlap,
        normalizationOverlap_isAffine.image_of_isOpenImmersion normalizationMap⟩ :=
    overlapSections_ideal ▸ Ideal.mem_map_of_mem overlapSections hg
  intro x hx
  apply (mem_U_C_iff x).mpr
  intro hC
  have hz := (Scheme.IdealSheafData.mem_support_iff_of_mem (I := iC.ker)
    (U := ⟨normalizationMap ''ᵁ normalizationOverlap,
      normalizationOverlap_isAffine.image_of_isOpenImmersion normalizationMap⟩)
    (ambientXL.basicOpen_le (overlapSections g) hx)).mp hC
  exact (ambientXL.mem_zeroLocus_iff _ x).mp hz (overlapSections g) hm hx

/-- Coherent support sections vanish on every one of those principal opens. -/
theorem W_coherentTwo_eq_zero (g : S) (hg : g ∈ overlapCurveIdeal) (p : ℕ)
    (x : coherentTwo sAmbientXL CW.toAmbient p (W g)) : x = 0 :=
  ambientCoherentTwo_eq_zero_of_le p (W_isAffine g) (W_le_complement g hg) x

attribute [local implicit_reducible] Sec Sec.commRing Sec.algebra W

/-- The overlap presentation restricted to a smaller geometric open. -/
def overlapOn {T : ambientXL.Opens} (hT : T ≤ X₀₁) : S →+* Sec sAmbientXL T :=
  (secRes sAmbientXL (hT.trans normalizationOverlap_image.ge)).toRingHom.comp overlapSections

/-- This is precisely the principal open of the evaluated section on `X₀ ∩ X₁`. -/
theorem W_eq_basicOpen (g : S) :
    W g = ambientXL.basicOpen (secToΓ sAmbientXL X₀₁ (overlapOn le_rfl g)) := by
  change W g = ambientXL.basicOpen
    ((ambientXL.presheaf.map (homOfLE normalizationOverlap_image.ge).op).hom (overlapSections g))
  rw [Scheme.basicOpen_res]
  exact (inf_eq_right.mpr (W_le_overlap g)).symm

theorem overlapOn_ideal {T : ambientXL.Opens} (hT : T ≤ X₀₁) (hA : IsAffineOpen T) :
    overlapCurveIdeal.map (overlapOn hT) = iC.ker.ideal ⟨T, hA⟩ := by
  erw [overlapOn, ← Ideal.map_map, overlapSections_ideal]
  exact iC.ker.map_ideal (U := ⟨T, hA⟩)
    (V := ⟨normalizationMap ''ᵁ normalizationOverlap,
      normalizationOverlap_isAffine.image_of_isOpenImmersion normalizationMap⟩)
    (hT.trans normalizationOverlap_image.ge)

private theorem overlapOn_unit (g : S) {T : ambientXL.Opens} (hT : T ≤ W g) :
    IsUnit (overlapOn (hT.trans (W_le_overlap g)) g) := by
  have hu : IsUnit (secRes sAmbientXL (ambientXL.basicOpen_le (overlapSections g))
      (overlapSections g)) := ambientXL.toRingedSpace.isUnit_res_basicOpen (overlapSections g)
  have h := hu.map (secRes sAmbientXL hT).toRingHom
  change IsUnit (secRes sAmbientXL hT (secRes sAmbientXL _ (overlapSections g))) at h
  rw [← AlgHom.comp_apply, secRes_comp] at h
  exact h

/-- The ambient smooth-chart algebra evaluated on any smaller principal open. -/
def chartToSections (a : SmoothIncidenceChart) {T : ambientXL.Opens}
    (hT : T ≤ W (chartDenominator a)) : SmoothIncidenceRing a →+* Sec sAmbientXL T :=
  IsLocalization.Away.lift (chartDenominator a)
    (g := overlapOn (hT.trans (W_le_overlap _))) (overlapOn_unit _ hT)

theorem chartToSections_algebraMap (a : SmoothIncidenceChart) {T : ambientXL.Opens}
    (hT : T ≤ W (chartDenominator a)) (g : S) :
    chartToSections a hT (algebraMap S (SmoothIncidenceRing a) g) =
      overlapOn (hT.trans (W_le_overlap _)) g :=
  IsLocalization.Away.lift_eq _ _ _

/-- Localized chart evaluation commutes strictly with section restriction. -/
theorem chartToSections_restrict (a : SmoothIncidenceChart) {T U : ambientXL.Opens}
    (hU : U ≤ W (chartDenominator a)) (h : T ≤ U) :
    (secRes sAmbientXL h).toRingHom.comp (chartToSections a hU) =
      chartToSections a (h.trans hU) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (chartDenominator a))
  apply RingHom.ext
  intro g
  change secRes sAmbientXL h (chartToSections a hU (algebraMap S _ g)) =
    chartToSections a (h.trans hU) (algebraMap S _ g)
  rw [chartToSections_algebraMap, chartToSections_algebraMap]
  change secRes sAmbientXL h (secRes sAmbientXL _ (overlapSections g)) =
    secRes sAmbientXL _ (overlapSections g)
  rw [← AlgHom.comp_apply, secRes_comp]

/-- The four ambient equations restrict to the exact hypersurface incidence ideal. -/
theorem chartToSections_ideal (a : SmoothIncidenceChart) {T : ambientXL.Opens}
    (hT : T ≤ W (chartDenominator a)) (hA : IsAffineOpen T) :
    Ideal.span (Set.range (chartToSections a hT ∘ chartNormals a)) =
      iC.ker.ideal ⟨T, hA⟩ := by
  rw [Set.range_comp, ← Ideal.map_span, ← chartNormals_curveIdeal, Ideal.map_map]
  have he : (chartToSections a hT).comp (algebraMap S (SmoothIncidenceRing a)) =
      overlapOn (hT.trans (W_le_overlap _)) := RingHom.ext (chartToSections_algebraMap a hT)
  rw [he, overlapOn_ideal]

private theorem overlapChartSections_hypersurface (a : SmoothIncidenceChart) :
    overlapChartSections (chartNormalPolynomial a 0) = 0 := by
  change overlapChartSections (overlapPolynomialMap pfaffianGenericF) = 0
  rw [overlapChartSections_polynomial, overlapPolynomialSections, RingHom.comp_apply,
    ambientPolynomialMap_sextic_eq_zero, map_zero]

/-- The first retained ambient normal is exactly the hypersurface equation. -/
theorem chartToSections_hypersurface (a : SmoothIncidenceChart) {T : ambientXL.Opens}
    (hT : T ≤ W (chartDenominator a)) : chartToSections a hT (chartNormals a 0) = 0 := by
  rw [chartNormals, chartToSections_algebraMap]
  change secRes sAmbientXL _
    ((normalizationMap.appIso normalizationOverlap).inv.hom
      (overlapChartSections (chartNormalPolynomial a 0))) = 0
  rw [overlapChartSections_hypersurface, map_zero, map_zero]

/-- The ordered three incidence equations after imposing the first ambient equation. -/
def chartThree (a : SmoothIncidenceChart) {T : ambientXL.Opens}
    (hT : T ≤ W (chartDenominator a)) : Fin 3 → Sec sAmbientXL T :=
  fun k ↦ chartToSections a hT (chartNormals a k.succ)

/-- The ordered four normals become `(0,t₀,t₁,t₂)` on the hypersurface. -/
theorem chartToSections_normals (a : SmoothIncidenceChart) {T : ambientXL.Opens}
    (hT : T ≤ W (chartDenominator a)) :
    chartToSections a hT ∘ chartNormals a = Fin.cons 0 (chartThree a hT) := by
  funext i
  exact Fin.cases (chartToSections_hypersurface a hT) (fun _ ↦ rfl) i

theorem chartThree_ideal (a : SmoothIncidenceChart) {T : ambientXL.Opens}
    (hT : T ≤ W (chartDenominator a)) (hA : IsAffineOpen T) :
    Ideal.span (Set.range (chartThree a hT)) = iC.ker.ideal ⟨T, hA⟩ := by
  rw [← chartToSections_ideal a hT hA, chartToSections_normals]
  apply le_antisymm
  · exact Ideal.span_mono (fun _ ⟨k, hk⟩ ↦ ⟨k.succ, hk⟩)
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Fin.cases (Ideal.zero_mem _) (fun k ↦ Ideal.subset_span ⟨k, rfl⟩) i

/-- Each smooth-chart intersection retains the fixed cover index. -/
def smoothChartFamily (a : SmoothIncidenceChart) (k : Fin coverSize) : ambientXL.Opens :=
  W (chartDenominator a) ⊓ restrictedFamily .overlap k

theorem smoothChartFamily_covers (a : SmoothIncidenceChart) :
    ⨆ k, smoothChartFamily a k = W (chartDenominator a) := by
  change (⨆ k, W (chartDenominator a) ⊓ restrictedFamily .overlap k) = _
  rw [← inf_iSup_eq, restrictedFamily_covers]
  exact inf_eq_left.mpr (W_le_overlap _)

def smoothChartCover (a : SmoothIncidenceChart) :
    FinAffineCover (W (chartDenominator a)).toScheme :=
  FinAffineCover.ofOpensFamily (smoothChartFamily a) (fun _ ↦ inf_le_left)
    (fun k ↦ (W_isAffine _).inf (restrictedFamily_isAffine .overlap k))
    (smoothChartFamily_covers a)

/-- Every tuple on every smooth chart inherits the complete regular data. -/
theorem smoothChartInter_regular_data (a : SmoothIncidenceChart) {q : ℕ}
    (α : Fin (q + 1) → Fin coverSize) :
    RegularData (opensInter (smoothChartFamily a) α)
      (IsAffineOpen.iInf (fun k ↦ (W_isAffine _).inf (restrictedFamily_isAffine .overlap (α k)))) :=
  regularData_restrict (fun k ↦ (finProdFinEquiv.symm (α k)).2) _ (by
    intro x hx
    exact (mem_opensInter _ _ _).mpr fun k ↦
      (opensInter_le (smoothChartFamily a) α k hx).2.2.2)

/-- Exact comparison with any of the three regular curve equations selected by
restriction of the frozen incidence charts. -/
theorem smoothChart_equations_compatibility (a : SmoothIncidenceChart)
    {T : ambientXL.Opens} (hT : T ≤ W (chartDenominator a)) (c : CurveDifferentialChart T) :
    chartToSections a hT ∘ chartNormals a = Fin.cons 0 (chartThree a hT) ∧
    Ideal.span (Set.range (chartThree a hT)) = Ideal.span (Set.range c.generators) ∧
    IsPermRegular (Sec sAmbientXL T) c.generators :=
  ⟨chartToSections_normals a hT, (chartThree_ideal a hT c.isAffine).trans c.ideal_eq,
    curveChart_generators_regular c⟩

/-- Smooth-chart tuples lie in their denominator principal open. -/
theorem smoothChartInter_le (a : SmoothIncidenceChart) {q : ℕ}
    (α : Fin (q + 1) → Fin coverSize) :
    opensInter (smoothChartFamily a) α ≤ W (chartDenominator a) :=
  (opensInter_le _ α 0).trans inf_le_left

/-- Concrete compatibility for every tuple, with no chart data assumed from the caller. -/
theorem smoothChartInter_compatibility (a : SmoothIncidenceChart) {q : ℕ}
    (α : Fin (q + 1) → Fin coverSize) :
    opensInter (smoothChartFamily a) α ≤ U_C ∨
      ∃ c : CurveDifferentialChart (opensInter (smoothChartFamily a) α),
        IsPermRegular (Sec sAmbientXL _) c.generators ∧
        chartToSections a (smoothChartInter_le a α) ∘ chartNormals a =
          Fin.cons 0 (chartThree a (smoothChartInter_le a α)) ∧
        Ideal.span (Set.range (chartThree a (smoothChartInter_le a α))) =
          Ideal.span (Set.range c.generators) := by
  obtain h | ⟨t, ht, hI, _, hb⟩ := smoothChartInter_regular_data a α
  · exact Or.inl h
  · let c : CurveDifferentialChart (opensInter (smoothChartFamily a) α) :=
      ⟨IsAffineOpen.iInf (fun k ↦ (W_isAffine _).inf (restrictedFamily_isAffine .overlap (α k))),
        t, hI, hb⟩
    exact Or.inr ⟨c, ht, chartToSections_normals a _,
      (chartThree_ideal a _ c.isAffine).trans c.ideal_eq⟩

private theorem matrix_of_span_le {A : Type} [CommRing A] (t u : Fin 3 → A)
    (h : Ideal.span (Set.range u) ≤ Ideal.span (Set.range t)) :
    ∃ P : Matrix (Fin 3) (Fin 3) A, P.mulVec t = u := by
  have hu (i : Fin 3) : u i ∈ Ideal.span (Set.range t) := h (Ideal.subset_span ⟨i, rfl⟩)
  choose P hP using fun i ↦ Ideal.mem_span_range_iff_exists_fun.mp (hu i)
  exact ⟨P, funext hP⟩

/-- The two three-equation presentations have actual transition matrices in both directions. -/
theorem smoothChart_transitionMatrices (a : SmoothIncidenceChart)
    {T : ambientXL.Opens} (hT : T ≤ W (chartDenominator a)) (c : CurveDifferentialChart T) :
    ∃ P Q : Matrix (Fin 3) (Fin 3) (Sec sAmbientXL T),
      P.mulVec c.generators = chartThree a hT ∧ Q.mulVec (chartThree a hT) = c.generators := by
  have h := ((chartThree_ideal a hT c.isAffine).trans c.ideal_eq)
  obtain ⟨P, hP⟩ := matrix_of_span_le c.generators (chartThree a hT) h.le
  obtain ⟨Q, hQ⟩ := matrix_of_span_le (chartThree a hT) c.generators h.ge
  exact ⟨P, Q, hP, hQ⟩

/-- Complement compatibility also holds after any smooth-chart localization. -/
theorem smoothChart_complement (a : SmoothIncidenceChart) (g : S)
    (hg : g ∈ overlapCurveIdeal) (p : ℕ)
    (x : coherentTwo sAmbientXL CW.toAmbient p (W (chartDenominator a) ⊓ W g)) :
    W (chartDenominator a) ⊓ W g ≤ U_C ∧ x = 0 :=
  ⟨inf_le_right.trans (W_le_complement g hg),
    ambientCoherentTwo_eq_zero_of_le p ((W_isAffine _).inf (W_isAffine _))
      (inf_le_right.trans (W_le_complement g hg)) x⟩

end QcrGysinBTCurveCoverMV

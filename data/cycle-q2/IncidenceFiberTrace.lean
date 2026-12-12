import Proposal.IncidenceSplitTrace
import Proposal.IncidenceCutLocal
import Proposal.IncidenceFiberComparison

/-!
# The hyperplane cup on a split fiber

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-!
## Pullback of the incidence hyperplane cup

The incidence two-forms need only agree up to a Čech coboundary after
base change. Pull the logarithmic hyperplane edge through the spatial
map, then cup the discrepancy of the atlas rows with this closed edge
to get the required boundary of four-forms.
-/

noncomputable section
namespace CycleQ2IncidenceSupported

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2MarkedFilteredPullback (pullRow)
open CycleQ2RelativeHodgePullback (inter_le)
open CycleQ2IncidencePointSupport
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold)
open CycleQ2HodgeBoundaryPencil (linearOpen)

variable {K : Type} [Field K] {X Y : Scheme.{0}}
  {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
  {U : FinAffineCover X} {V : FinAffineCover Y}

section Cup

variable {f : Y ⟶ X} (hf : f ≫ sX = sY)
    (a : Fin V.m → Fin U.m) (ha : ∀ i, V.open_ i ≤ f ⁻¹ᵁ U.open_ (a i))

/-- Pullback respects a single bidegree of the ordered cup product. -/
theorem pull_term {p q r s : ℕ} (x : cechObj sX U.open_ p q) (y : cechObj sX U.open_ r s) :
    pullRow hf V U a ha (p + r) (q + s) (cechCupTerm sX U p q r s x y) =
      cechCupTerm sY V p q r s (pullRow hf V U a ha p q x) (pullRow hf V U a ha r s y) := by
  funext α
  let h := fun {n : ℕ} (β : Fin (n + 1) → Fin V.m) => inter_le V.open_ U.open_ a ha β
  change deRhamMap (secPullback hf (h α)) (p + r)
    ((-1 : ℤ) ^ (q * r) • deRhamWedge K _ p r _ _) = _
  rw [map_zsmul, deRhamMap_wedge]
  exact congrArg ((-1 : ℤ) ^ (q * r) • ·)
    (congrArg₂ (fun u v => deRhamWedge K (Sec sY (V.inter α)) p r u v)
      (deRhamSecRes_secPullback hf (opensInter_le_awFront U.open_ (a ∘ α))
        (opensInter_le_awFront V.open_ α) (h α) (h (α ∘ awFront q s)) p
        (x (a ∘ α ∘ awFront q s))).symm
      (deRhamSecRes_secPullback hf (opensInter_le_awBack U.open_ (a ∘ α))
        (opensInter_le_awBack V.open_ α) (h α) (h (α ∘ awBack q s)) r
        (y (a ∘ α ∘ awBack q s))).symm)

variable {O : X.Opens} (i j k l : Label U.open_ O)

private theorem value_pair (x y : cechObj sX U.open_ 2 1) :
    value (cechCupTerm sX U 2 1 2 1 x y) ![i,j,k] =
      deRhamWedge K (Sec sX O) 2 2 (value x ![i,j]) (value y ![j,k]) := by
  unfold value cechCupTerm
  rw [show (-1 : ℤ) ^ (1 * 2) = 1 by decide, one_zsmul, deRhamMap_wedge,
    deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]
  apply congrArg₂ (fun a b => deRhamWedge K (Sec sX O) 2 2 a b)
  · apply deRhamSecRes_cech_congr sX _ x
    funext n; fin_cases n <;> rfl
  · apply deRhamSecRes_cech_congr sX _ y
    funext n; fin_cases n <;> rfl

private theorem value_term (x : cechObj sX U.open_ 2 2) (y : cechObj sX U.open_ 2 1) :
    value (cechCupTerm sX U 2 2 2 1 x y) ![i,j,k,l] =
      deRhamWedge K (Sec sX O) 2 2 (value x ![i,j,k]) (value y ![k,l]) := by
  unfold value cechCupTerm
  rw [show (-1 : ℤ) ^ (2 * 2) = 1 by decide, one_zsmul, deRhamMap_wedge,
    deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]
  apply congrArg₂ (fun a b => deRhamWedge K (Sec sX O) 2 2 a b)
  · apply deRhamSecRes_cech_congr sX _ x
    funext n; fin_cases n <;> rfl
  · apply deRhamSecRes_cech_congr sX _ y
    funext n; fin_cases n <;> rfl

/-- A boundary in the incidence factor cups to a boundary against
a fixed closed edge. -/
theorem left_term_boundary (x x' : cechObj sX U.open_ 2 2) (y b : cechObj sX U.open_ 2 1)
    (hy : cechDiff sX U.open_ 2 1 y = 0) (hb : x - x' = cechDiff sX U.open_ 2 1 b) :
    cechCupTerm sX U 2 2 2 1 x y - cechCupTerm sX U 2 2 2 1 x' y =
      cechDiff sX U.open_ 4 2 (cechCupTerm sX U 2 1 2 1 b y) := by
  apply value_ext3
  intro O i j k l
  have h : value x ![i,j,k] - value x' ![i,j,k] =
      value b ![j,k] - value b ![i,k] + value b ![i,j] := by
    rw [← value_sub, hb, value_diff1]
  have e : value y ![k,l] = value y ![j,l] - value y ![j,k] := by
    have hz := value_diff1 y j k l
    rw [hy, value_zero] at hz
    linear_combination (norm := abel) -hz
  have h' := congrArg (deRhamWedge K (Sec sX O) 2 2) h
  rw [map_sub, map_add, map_sub] at h'
  rw [value_sub, value_term, value_term, ← LinearMap.sub_apply, h',
    value_diff2, value_pair, value_pair, value_pair, value_pair,
    LinearMap.add_apply, LinearMap.sub_apply, e]
  simp only [map_sub]
  abel

end Cup

namespace Hyperplane

variable [CharZero K] {φ : CoeffRing →+* K} {f : Y ⟶ X} (hf : f ≫ sX = sY)
  (a : Fin V.m → Fin U.m) (ha : ∀ i, V.open_ i ≤ f ⁻¹ᵁ U.open_ (a i))
  (q : X ⟶ threefold φ) (q' : Y ⟶ threefold φ) (hq : f ≫ q = q')
  (ω : deRhamSec sX ⊤ 1) (ω' : deRhamSec sY ⊤ 1)
  (hω : deRhamMap (secPullback hf (le_preimage_top f ⊤)) 1 ω = ω')
  (A : Fin U.m → Fin 4 → K) (hA : ∀ i, U.open_ i ≤ q ⁻¹ᵁ linearOpen φ (A i))
  (hA' : ∀ i, V.open_ i ≤ q' ⁻¹ᵁ linearOpen φ (A (a i)))

include hq hω in
/-- The logarithmic edge pulls back on every subordinate cover. -/
theorem linearEdge_subordinate :
    pullRow hf V U a ha 2 1 (linearEdge q ω U A hA) =
      linearEdge q' ω' V (A ∘ a) hA' := by
  subst q' ω'
  funext α
  exact weighted_pull q hf (CycleQ2RelativeHodgePullback.inter_le V.open_ U.open_ a ha α)
    ((opensInter_le U.open_ (a ∘ α) 0).trans (hA _))
    ((opensInter_le U.open_ (a ∘ α) 1).trans (hA _)) ω

variable [Y.IsSeparated] [IsLocallyNoetherian Y]
  (F : Atlas sY) (ν : Refinement F.V V) (b : Fin 4 → K)

local notation "H" => ofLinear q' ω' V (A ∘ a) hA' b
local notation "y" => linearEdge q ω U A hA

include hq hω in
/-- The pulled hyperplane cup is the ambient class of the supported
cocycle as soon as the two incidence rows agree in coherent cohomology. -/
theorem pull_hyperplane_class
    (x : cechObj sX U.open_ 2 2) (hx : cechDiff sX U.open_ 2 2 x = 0)
    (hd : ∃ d, pullRow hf V U a ha 2 2 x - F.refinedTwo ν = cechDiff sY V.open_ 2 1 d) :
    pullThree hf U V a ha 4 (rowProduct x 1 (y))
      (rowProduct_closed x hx _ (linearEdge_closed q ω U A hA)) =
      ((H).cupCocycle F ν).ambientClass := by
  obtain ⟨d, hd⟩ := hd
  have he : pullRow hf V U a ha 2 1 (y) = (H).z :=
    linearEdge_subordinate hf a ha q q' hq ω ω' hω A hA hA'
  let C := cechFormComplex sY V 4
  apply (C.mkH_eq_mkH_iff 3 _ _ _ _).mpr
  apply (C.mem_boundaries_succ_iff 2 _).mpr
  refine ⟨cechCupTerm sY V 2 1 2 1 d (H).z, ?_⟩
  change cechDiff sY V.open_ 4 2 _ =
    pullRow hf V U a ha 4 3 (cechCupTerm sX U 2 2 2 1 x (y)) -
      cechCupTerm sY V 2 2 2 1 (F.refinedTwo ν) (H).z
  erw [pull_term hf a ha x (y), he]
  exact (left_term_boundary _ _ _ d (H).hz hd).symm

end Hyperplane

end CycleQ2IncidenceSupported
end

/-!
## The monic threefold as the product over the splitting field

Identify the two projections on the extended monic model and transport
the affine rectangle calculation to them. This allows the coherent
trace on the extended product to use the same threefold as the closed
fiber degree calculation.
-/

noncomputable section
namespace CycleQ2IncidenceCupGlobal

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComputer.CechDeRham
open TopologicalSpace KunnethPullbackAux
open CycleQ2GenericHodgeModel (morphism_overBase coordinate_awaySquare genericHodgeIso
  genericHodgeIso_over)
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold
open CycleQ2HodgeTwistCoefficientChange (morphism)
open CycleQ2AffineResidueEvaluation (specBase)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient genericField)
open CycleQ2NativeWeightedCover (ambientToField)
open CycleQ2MonicGenericSmooth (coeff)

section Product

variable {k : Type} [Field k] {X Y P : Scheme.{0}}
  {sX : X ⟶ Spec (CommRingCat.of k)} {sY : Y ⟶ Spec (CommRingCat.of k)}
  {p : P ⟶ X} {q : P ⟶ Y} (h : IsPullback p q sX sY)

private theorem image_rect (U : X.Opens) (V : Y.Opens) :
    h.isoPullback.hom ''ᵁ prodRect p q U V =
      prodRect (pullback.fst sX sY) (pullback.snd sX sY) U V := by
  have e : prodRect p q U V = h.isoPullback.hom ⁻¹ᵁ
      prodRect (pullback.fst sX sY) (pullback.snd sX sY) U V := by
    rw [prodRect, prodRect, Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage,
      ← Scheme.Hom.comp_preimage, h.isoPullback_hom_fst, h.isoPullback_hom_snd]
  rw [e, Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Hom.opensRange_of_isIso, top_inf_eq]

private theorem section_comp {Z : Scheme.{0}} (s : Z ⟶ Spec (CommRingCat.of k))
    (f : P ⟶ Z) (g : pullback sX sY ⟶ Z) (e : h.isoPullback.hom ≫ g = f)
    (hf : f ≫ s = p ≫ sX) (hg : g ≫ s = pullback.fst sX sY ≫ sX)
    (hp : h.isoPullback.hom ≫ pullback.fst sX sY ≫ sX = p ≫ sX)
    (A : Z.Opens) (U : P.Opens) (V : (pullback sX sY).Opens)
    (hu : U ≤ f ⁻¹ᵁ A) (hv : V ≤ g ⁻¹ᵁ A) (he : U ≤ h.isoPullback.hom ⁻¹ᵁ V) (x : Sec s A) :
    secPullback hf hu x = secPullback hp he (secPullback hg hv x) := by
  change (f.appLE A U hu).hom x =
    (h.isoPullback.hom.appLE V U he).hom ((g.appLE A V hv).hom x)
  erw [appLE_appLE_apply h.isoPullback.hom g A V U hv he x, appLE_eq_of_eq e]

/-- The affine rectangle condition follows from the Cartesian square. -/
def asProduct : KProdData sX sY (p ≫ sX) where
  π₁ := p
  π₂ := q
  h₁ := rfl
  h₂ := h.w.symm
  rect_affine {U V} hU hV := by
    rw [← h.isoPullback.hom.isAffineOpen_iff_of_isOpenImmersion, image_rect]
    exact (KProdData.ofPullback sX sY).rect_affine hU hV
  rect_bij {U V} hU hV := by
    have hp : h.isoPullback.hom ≫ pullback.fst sX sY ≫ sX = p ≫ sX := by
      rw [← Category.assoc, h.isoPullback_hom_fst]
    have he := (image_rect h U V) ▸ (h.isoPullback.hom.preimage_image_eq (prodRect p q U V)).ge
    refine tensor_lift_bijective_transfer _ _ AlgEquiv.refl AlgEquiv.refl
      (secPullback hp he) (bijective_appLE_of_eq _ (image_rect h U V) _)
      ?_ (ofPullback_rect_bij sX sY hU hV)
    intro a b
    rw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul, map_mul]
    exact congrArg₂ (· * ·)
      (section_comp h sX p _ h.isoPullback_hom_fst rfl rfl hp _ _ _ _ _ he a)
      (section_comp h sY q _ h.isoPullback_hom_snd h.w.symm pullback.condition.symm hp _ _ _ _ _ he b)

end Product

section Extension

variable {k : Type} [Field k] (E : Type) [Field E] [Algebra k E]

/-- The four weight-one charts give a Cartesian square over any field extension. -/
theorem monic_cartesian (φ : CoeffRing →+* k) (hm : φ vertexCoefficient = 1) :
    IsPullback (toBase ((algebraMap k E).comp φ)) (morphism φ (algebraMap k E))
      (specBase k E) (toBase φ) := by
  apply CycleQ2LiteralAmbientProjFiberGluing.isPullback_of_away
    (CycleQ2HodgeTwistCoefficientChange.gradedMap φ (algebraMap k E))
    (CycleQ2HodgeTwistCoefficientChange.gradedMap_irrelevant φ (algebraMap k E))
    (specBase k E) (toBase φ) (toBase ((algebraMap k E).comp φ))
    (morphism_overBase (S := E) φ).symm
    (fun i : Fin 4 => coord φ i.castSucc) (fun _ => 1)
    (weightOne_mem_grade φ) (fun _ => by decide)
  · apply top_unique
    intro z _
    have hz : pullback.snd (specBase k E) (toBase φ) z ∈ ⨆ i, coordinateOpen φ i := by
      rw [coordinateOpens_cover φ (hm.symm ▸ isUnit_one)]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hz
    exact Opens.mem_iSup.mpr ⟨i, hi⟩
  · exact coordinate_awaySquare (S := E) φ

end Extension

variable (E : Type) [Field E] [Algebra genericField E]

open CycleQ2MonicGenericAmbientChart (genericCoeff_vertex)

abbrev extendedCoeff := (algebraMap genericField E).comp coeff

abbrev spatialProjection : threefold (extendedCoeff E) ⟶ genericAmbient :=
  morphism coeff (algebraMap genericField E) ≫ genericHodgeIso.hom

theorem extended_cartesian : IsPullback (toBase (extendedCoeff E)) (spatialProjection E)
    (specBase genericField E) ambientToField := by
  refine (monic_cartesian E coeff genericCoeff_vertex).of_iso
    (Iso.refl _) (Iso.refl _) genericHodgeIso (Iso.refl _) ?_ ?_ ?_ ?_
  · simp
  · rw [Iso.refl_hom, Category.id_comp]
  · simp
  · rw [Iso.refl_hom, Category.comp_id]; exact genericHodgeIso_over.symm

/-- On the splitting field the monic model is a product with the generic ambient. -/
def monicProduct : KProdData (specBase genericField E) ambientToField
    (toBase (extendedCoeff E) ≫ specBase genericField E) :=
  asProduct (extended_cartesian E)

theorem extended_monic : extendedCoeff E vertexCoefficient = 1 := by
  rw [extendedCoeff, RingHom.comp_apply, show coeff vertexCoefficient = 1 from genericCoeff_vertex,
    map_one]

theorem extended_gradient (i : Fin 4) :
    Ideal.span (Set.range (CycleQ2HodgeEulerContractionCharts.gradientEntry
      (CycleQ2HodgeNormalFirstChart.polynomial (extendedCoeff E) i))) = ⊤ :=
  CycleQ2HodgeNormalFirstChart.gradient_span _ _
    (chartGradient_span _ (CycleQ2MonicGenericSmooth.gradientOpen_unit.map
      (algebraMap genericField E)) i)

theorem extended_smooth : SmoothOfRelativeDimension 3 (toBase (extendedCoeff E)) := by
  have h := monic_cartesian E coeff genericCoeff_vertex
  let := CycleQ2MonicGenericSmooth.explicit_projective_smooth
  have h' := smoothOfRelativeDimension_comp 0 3 h.isoPullback.hom
    (pullback.fst (specBase genericField E) (toBase coeff))
  rwa [h.isoPullback_hom_fst] at h'

end CycleQ2IncidenceCupGlobal
end

/-!
## Comparing the product time wedge with the monic model

Transport the logarithmic generator to the generic ambient threefold.
On the splitting field the time wedge over the product cover then agrees
with the prefixed spatial cochain over the monic coordinate cover.
-/

noncomputable section
namespace CycleQ2IncidenceCupGlobal

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2GenericHodgeModel (morphism_overBase genericHodgeIso genericHodgeIso_over
  genericHodgeIso_inv_over)
open CycleQ2GeometricHodgeThreefold (threefold toBase)
open CycleQ2HodgeTwistCoefficientChange (morphism morphism_preimage_coordinate)
open CycleQ2AffineResidueEvaluation (specBase)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient genericField)
open CycleQ2NativeWeightedCover (ambientToField)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2MonicGenericAmbientChart (genericCoeff_vertex)
open CycleQ2GenericHodgeCanonicalTrace (normalGradient_span)
open CycleQ2GenericDoublePoleAtlas (transport_preimage)
open CycleQ2GenericTraceCorner (genericCover genericCorner modelCover modelCorner)
open CycleQ2RelativeHodgePullback (pull differential inter_le)
open CycleQ2MarkedFilteredPullback (pullRow)
open CycleQ2IncidenceSupported (timeWedge timeWedge_closed)
open CycleQ2IncidenceSupported.Triple.Labels (prefixForm)
open CycleQ2IncidenceSupported.TimeKernel (timeForm changeRow)
open CycleQ2SharedNativeTraceLinear (V I orderedSectionTrace)

section Rows

variable {k : Type} [Field k] {X Y Z : Scheme.{0}}
  {s : X ⟶ Spec (CommRingCat.of k)} {t : Y ⟶ Spec (CommRingCat.of k)}
  {r : Z ⟶ Spec (CommRingCat.of k)} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
  (hf : f ≫ t = s) (hg : g ≫ r = t) (hh : h ≫ r = s)
  (A : FinAffineCover X) (B : FinAffineCover Y) (C : FinAffineCover Z)
  (a : Fin A.m → Fin B.m) (b : Fin B.m → Fin C.m)
  (ha : Subordinate f A B a) (hb : Subordinate g B C b)
  (c : Fin A.m → Fin C.m) (hc : Subordinate h A C c)

theorem pullRow_composite (e : f ≫ g = h) (he : b ∘ a = c)
    (p q : ℕ) (z : cechObj r C.open_ p q) :
    pullRow hf A B a ha p q (pullRow hg B C b hb p q z) = pullRow hh A C c hc p q z := by
  subst h c
  funext α
  let i := inter_le A.open_ B.open_ a ha α
  let j := inter_le B.open_ C.open_ b hb (a ∘ α)
  let l := inter_le A.open_ C.open_ (b ∘ a) hc α
  have eq : (secPullback hf i).comp (secPullback hg j) = secPullback hh l := by
    ext x
    exact KunnethPullbackAux.appLE_appLE_apply f g _ _ _ j i x
  exact (congrArg (fun m => m (z (b ∘ a ∘ α))) (deRhamMap_comp (secPullback hf i)
    (secPullback hg j) p).symm).trans (congrArg (fun m => deRhamMap m p (z (b ∘ a ∘ α))) eq)

theorem pullRow_indices (d : Fin A.m → Fin B.m) (hd : Subordinate f A B d)
    (e : a = d) (p q : ℕ) (z : cechObj t B.open_ p q) :
    pullRow hf A B a ha p q z = pullRow hf A B d hd p q z := by
  subst d
  rfl

end Rows

section Transport

private theorem inverse_open (i : Fin genericCover.m) :
    genericCover.open_ i ≤ genericHodgeIso.inv ⁻¹ᵁ modelCover.open_ i := by
  rw [← transport_preimage genericHodgeIso modelCover i, ← Scheme.Hom.comp_preimage,
    Iso.inv_hom_id]
  exact le_rfl

local notation "pb" => pullRow (t := ambientToField) genericHodgeIso_over modelCover
  genericCover id (fun i => Eq.ge (transport_preimage genericHodgeIso modelCover i))

/-- Every closed model cochain can be used as a cochain on the ambient threefold. -/
theorem transport_row (z : cechObj (toBase coeff) modelCover.open_ 3 3)
    (hz : cechDiff (toBase coeff) modelCover.open_ 3 3 z = 0) :
    ∃ w : cechObj ambientToField genericCover.open_ 3 3,
      cechDiff ambientToField genericCover.open_ 3 3 w = 0 ∧ (pb) 3 3 w = z := by
  refine ⟨pullRow (s := ambientToField) genericHodgeIso_inv_over genericCover modelCover id
    inverse_open 3 3 z, ?_, ?_⟩
  · refine (differential (s := ambientToField) genericHodgeIso_inv_over genericCover.open_
      modelCover.open_ id inverse_open 3 3 z).trans ?_
    rw [hz, map_zero]
  · refine (pullRow_composite (t := ambientToField) genericHodgeIso_over
      genericHodgeIso_inv_over (Category.id_comp (toBase coeff)) modelCover genericCover
      modelCover id id (fun i => (transport_preimage genericHodgeIso modelCover i).ge) inverse_open
      (Refinement.id modelCover).index (Refinement.id modelCover).le_open
      genericHodgeIso.hom_inv_id rfl 3 3 z).trans ?_
    rw [pullRow_id, Refinement.cochainMap_id]
    rfl

end Transport

section Comparison

variable (E : Type) [Field E] [CharZero E] [Algebra genericField E]

local instance : SmoothOfRelativeDimension 3 (toBase coeff) :=
  CycleQ2MonicGenericSmooth.explicit_projective_smooth

local instance : SmoothOfRelativeDimension 3 (toBase (extendedCoeff E)) :=
  extended_smooth E

local notation "φ" => extendedCoeff E
local notation "s" => toBase (φ)
local notation "r" => (s) ≫ specBase genericField E
local notation "T" => V (φ) (extended_monic E)
local notation "D" => monicProduct E
local notation "U" => FinAffineCover.ofAffine (Spec (CommRingCat.of E))
local notation "W" => KProdData.cover (D) (U) genericCover
local notation "q" => morphism coeff (algebraMap genericField E)
local notation "pb" => pullRow (t := ambientToField) genericHodgeIso_over modelCover
  genericCover id (fun i => Eq.ge (transport_preimage genericHodgeIso modelCover i))
local notation "liftRow" => pull (morphism_overBase (S := E) coeff)
  (FinAffineCover.open_ (T)) (FinAffineCover.open_ (V coeff genericCoeff_vertex)) id
  (fun i => Eq.ge (morphism_preimage_coordinate coeff (algebraMap genericField E) i))

/-- Pullback of the spatial row in the explicit coordinates of the extended model. -/
abbrev monicRow (z : cechObj ambientToField genericCover.open_ 3 3) :
    cechObj (r) (T).open_ 3 3 := (liftRow) 3 3 ((pb) 3 3 z)

private theorem corner_comap {k : Type} [Field k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (CommRingCat.of k)} {sY : Y ⟶ Spec (CommRingCat.of k)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX)
    {A : FinAffineCover X} {B : FinAffineCover Y} (a : Fin A.m → Fin B.m)
    (ha : Subordinate f A B a) (F : CornerFunctional sX A 2 2 k)
    (G : CornerFunctional sY B 2 2 k) (h : G = F.comap hf B a ha)
    (z : cechObj sY B.open_ 3 3) :
    G.toLinearMap (z G.index) = F.toLinearMap (pullRow hf A B a ha 3 3 z F.index) := by
  subst G
  rfl

private theorem corner_apply {k : Type} [Field k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (CommRingCat.of k)} {A : FinAffineCover X}
    (i : Fin 4 → Fin A.m) (L : deRhamSec sX (A.inter i) 3 →ₗ[k] k)
    (he : ∀ η : deRhamSec sX (A.inter i) 2, L (deRhamDiff k (Sec sX (A.inter i)) 2 η) = 0)
    (hf : ∀ (j : Fin 4) (θ : deRhamSec sX (A.inter (i ∘ j.succAbove)) 3),
      L (deRhamSecRes sX (opensInter_le_face A.open_ i j) 3 θ) = 0)
    (F : CornerFunctional sX A 2 2 k) (h : F = ⟨i, L, he, hf⟩)
    (z : cechObj sX A.open_ 3 3) :
    F.toLinearMap (z F.index) = L (z i) := by
  subst F
  rfl

private theorem corner_model (z : cechObj (toBase coeff) modelCover.open_ 3 3) :
    modelCorner.toLinearMap (z modelCorner.index) =
      orderedSectionTrace coeff normalGradient_span genericCoeff_vertex
        (z (I coeff genericCoeff_vertex)) :=
  corner_apply (sX := toBase coeff) (A := modelCover) (I coeff genericCoeff_vertex)
    (orderedSectionTrace coeff normalGradient_span genericCoeff_vertex)
    (CycleQ2SharedNativeTraceLinear.orderedSectionTrace_differential coeff normalGradient_span
      genericCoeff_vertex)
    (CycleQ2SharedNativeTraceLinear.orderedSectionTrace_face coeff normalGradient_span
      genericCoeff_vertex) modelCorner rfl z

private theorem corner_row (z : cechObj ambientToField genericCover.open_ 3 3) :
    genericCorner.toLinearMap (z genericCorner.index) =
      orderedSectionTrace coeff normalGradient_span genericCoeff_vertex
        ((pb) 3 3 z (I coeff genericCoeff_vertex)) :=
  (corner_comap (sY := ambientToField) genericHodgeIso_over (B := genericCover) id
    (fun i => (transport_preimage genericHodgeIso modelCover i).ge) modelCorner genericCorner rfl z).trans
    (corner_model ((pb) 3 3 z))

/-- Choose one spatial cochain of trace three for the product trace and
for the relative ordered trace on the splitting field. -/
theorem monic_generator :
    ∃ w : cechObj ambientToField genericCover.open_ 3 3,
      cechDiff ambientToField genericCover.open_ 3 3 w = 0 ∧
      genericCorner.toLinearMap (w genericCorner.index) = 3 ∧
      cechDiff (s) (T).open_ 3 3
        (changeRow genericField (s) (T).open_ 3 3 (monicRow E w)) = 0 ∧
      orderedSectionTrace (φ) (extended_gradient E) (extended_monic E)
        (changeRow genericField (s) (T).open_ 3 3 (monicRow E w) (I (φ) (extended_monic E))) = 3 := by
  obtain ⟨z, hz, ht, hd, he⟩ := CycleQ2IncidencePointTrace.generator_pair coeff genericCoeff_vertex
    normalGradient_span (extended_monic E) (extended_gradient E)
  obtain ⟨w, hw, rfl⟩ := transport_row z hz
  exact ⟨w, hw, (corner_row w).trans ht, hd, he⟩

private theorem sub_model (i : Fin (T).m) :
    (T).open_ i ≤ (q) ⁻¹ᵁ modelCover.open_ i :=
  (morphism_preimage_coordinate coeff (algebraMap genericField E) i).ge

private theorem sub_ambient (i : Fin (T).m) :
    (T).open_ i ≤ (D).π₂ ⁻¹ᵁ genericCover.open_ i := by
  have h : (D).π₂ = (q) ≫ genericHodgeIso.hom := rfl
  rw [h, Scheme.Hom.comp_preimage]
  exact (sub_model E i).trans ((q).preimage_mono
    (transport_preimage genericHodgeIso modelCover i).ge)

/-- Each coordinate chart is the rectangle with the whole time point. -/
def coordinateRefinement : Refinement (W) (T) where
  index i := finProdFinEquiv ((0 : Fin 1), i)
  le_open i := by
    apply le_inf
    · exact le_preimage_top _ _
    · simp only [KProdData.coverSnd, Equiv.symm_apply_apply]
      exact sub_ambient E i

theorem model_projection (z : cechObj ambientToField genericCover.open_ 3 3) :
    (coordinateRefinement E).cochainMap 3 3
      (pullRow (D).h₂ (W) genericCover KProdData.coverSnd ((D).cover_le_snd (U) genericCover)
        3 3 z) = monicRow E z := by
  rw [CycleQ2IncidenceBoundaryColumn.pullRow_refine]
  have hind : KProdData.coverSnd ∘ (coordinateRefinement E).index = id := by
    funext i
    exact congrArg Prod.snd (finProdFinEquiv.symm_apply_apply ((0 : Fin 1), i))
  refine Eq.trans ?_ (pullRow_composite (morphism_overBase (S := E) coeff)
    (t := toBase coeff) genericHodgeIso_over (D).h₂ (T) modelCover
    genericCover id id (sub_model E)
    (fun i => (transport_preimage genericHodgeIso modelCover i).ge)
    id (sub_ambient E) rfl rfl 3 3 z).symm
  exact pullRow_indices _ _ _ _ _ _ _ hind 3 3 z

private theorem prefix_refine {k : Type} [Field k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (CommRingCat.of k)} {B C : FinAffineCover X} (ρ : Refinement B C)
    (ω : deRhamSec sX ⊤ 1) (z : cechObj sX B.open_ 3 3) :
    ρ.cochainMap 4 3 (prefixForm ω (fun _ => le_top) z) =
      prefixForm ω (fun _ => le_top) (ρ.cochainMap 3 3 z) := by
  funext α
  refine (deRhamMap_wedge (secRes sX (ρ.inter_le α)) 1 3
    (deRhamSecRes sX le_top 1 ω) (z (ρ.index ∘ α))).trans ?_
  exact congrArg (fun u => deRhamWedge k _ 1 3 u (ρ.cochainMap 3 3 z α))
    (deRhamSecRes_comp_apply sX (ρ.inter_le α) le_top 1 ω)

/-- The time wedge on the product restricts to the prescribed absolute
four-form on the monic charts. -/
theorem monic_time_wedge (z : cechObj ambientToField genericCover.open_ 3 3)
    (ω : deRhamSec (specBase genericField E) ⊤ 1) (τ : E)
    (hω : deRhamMap (secPullback (D).h₁ (le_preimage_top (D).π₁ ⊤)) 1 ω =
      timeForm genericField (s) τ ⊤) :
    (coordinateRefinement E).cochainMap 4 3 (timeWedge (D) (U) genericCover ω z) =
      prefixForm (timeForm genericField (s) τ ⊤) (fun _ => le_top) (monicRow E z) := by
  rw [timeWedge, prefix_refine, hω]
  exact congrArg (prefixForm (timeForm genericField (s) τ ⊤) (fun _ => le_top))
    (model_projection E z)

private theorem class_transfer {k : Type} [Field k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (CommRingCat.of k)} {B C J : FinAffineCover X}
    (ρ : Refinement B C) (ν : Refinement C J)
    (w : cechObj sX B.open_ 4 3) (hw : cechDiff sX B.open_ 4 3 w = 0)
    (v : cechObj sX C.open_ 4 3) (e : ρ.cochainMap 4 3 w = v) :
    ∃ hv : cechDiff sX C.open_ 4 3 v = 0,
      (ν.comp ρ).mapH 4 3 ((cechFormComplex sX B 4).mkH 3 w hw) =
        ν.mapH 4 3 ((cechFormComplex sX C 4).mkH 3 v hv) := by
  subst v
  refine ⟨by rw [ρ.cochainMap_diff, hw, map_zero], ?_⟩
  rw [Refinement.mapH_comp, LinearMap.comp_apply]
  rfl

/-- Transfer the degree formula on the coordinate cover to the product.
The cochain comparison is supplied by `monic_time_wedge`. -/
theorem degree_from_wedge {k : Type} [Field k] {X Y P : Scheme.{0}}
    {sX : X ⟶ Spec (CommRingCat.of k)} {sY : Y ⟶ Spec (CommRingCat.of k)}
    {sP : P ⟶ Spec (CommRingCat.of k)} (A : KProdData sX sY sP)
    (B : FinAffineCover X) (C : FinAffineCover Y) {J R : FinAffineCover P}
    (ρ : Refinement (A.cover B C) J) (ν : Refinement J R)
    (ω : deRhamSec sX ⊤ 1) (w : cechObj sY C.open_ 3 3) (hw : cechDiff sY C.open_ 3 3 w = 0)
    (v : cechObj sP J.open_ 4 3) (e : ρ.cochainMap 4 3 (timeWedge A B C ω w) = v)
    (x : H_cech sP R 4 3) (m : ℕ)
    (h : ∀ hv : cechDiff sP J.open_ 4 3 v = 0,
      (3 : ℕ) • (-x) = m • ν.mapH 4 3 ((cechFormComplex sP J 4).mkH 3 v hv)) :
    (3 : ℕ) • (-x) = m • (ν.comp ρ).mapH 4 3
      ((cechFormComplex sP (A.cover B C) 4).mkH 3 (timeWedge A B C ω w)
        (timeWedge_closed A B C ω w hw)) := by
  obtain ⟨hv, eq⟩ := class_transfer ρ ν _ (timeWedge_closed A B C ω w hw) v e
  exact (h hv).trans (congrArg (m • ·) eq.symm)

end Comparison
end CycleQ2IncidenceCupGlobal
end

/-!
## The pulled hyperplane cup of a closed split fiber

The scalar in the product time-wedge comparison is the number of factors
of the fiber algebra. The two incidence atlases may be chosen separately,
provided their two-form rows represent the same class after pullback.
No comparison of the supported primitives is needed.
-/

noncomputable section
namespace CycleQ2IncidenceCupGlobal

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2IncidenceSupported (Atlas rowProduct rowProduct_closed pullThree timeWedge
  timeWedge_closed)
open CycleQ2IncidenceSupported.Hyperplane (ofLinear charts cupCocycle PrincipalFiber
  linearEdge linearEdge_closed pull_hyperplane_class)
open CycleQ2IncidenceSupported.Triple.Labels (prefixForm)
open CycleQ2IncidenceSupported.TimeKernel (timeForm changeRow)
open CycleQ2IncidencePointTrace (GoodFiber closed_fiber_degree)
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase vertexCoefficient)
open CycleQ2HodgeNormalFirstChart (polynomial)
open CycleQ2HodgeEulerContractionCharts (gradientEntry)
open CycleQ2HodgeBoundaryPencil (linearOpen)
open CycleQ2MarkedFilteredPullback (pullRow)
open CycleQ2SharedNativeTraceLinear (V I orderedSectionTrace)
open CycleQ2AffineResidueEvaluation (specBase)
open scoped KaehlerDifferential

open CycleQ2IncidencePointSupport (Charts Cocycle PairRefinement)

/-- The signed class identity on a refinement of the product cover. -/
def ProductDegree {k : Type} [Field k] {X Y P : Scheme.{0}}
    {sX : X ⟶ Spec (CommRingCat.of k)} {sY : Y ⟶ Spec (CommRingCat.of k)}
    {sP : P ⟶ Spec (CommRingCat.of k)} (A : KProdData sX sY sP)
    (B : FinAffineCover X) (C : FinAffineCover Y) {R : FinAffineCover P}
    (μ : Refinement (A.cover B C) R)
    (ω : deRhamSec sX ⊤ 1) (w : cechObj sY C.open_ 3 3) (hw : cechDiff sY C.open_ 3 3 w = 0)
    (x : H_cech sP R 4 3) (m : ℕ) : Prop :=
  (3 : ℕ) • (-x) = m • μ.mapH 4 3
    ((cechFormComplex sP (A.cover B C) 4).mkH 3 (timeWedge A B C ω w)
      (timeWedge_closed A B C ω w hw))

private theorem degree_on_product {k : Type} [Field k] {X Y P : Scheme.{0}}
    {sX : X ⟶ Spec (CommRingCat.of k)} {sY : Y ⟶ Spec (CommRingCat.of k)}
    {sP : P ⟶ Spec (CommRingCat.of k)} (A : KProdData sX sY sP)
    (B : FinAffineCover X) (C : FinAffineCover Y) {J : FinAffineCover P}
    {R : Charts P} (ρ : Refinement (A.cover B C) J) (ν : Refinement J R.U)
    (ω : deRhamSec sX ⊤ 1) (w : cechObj sY C.open_ 3 3) (hw : cechDiff sY C.open_ 3 3 w = 0)
    (v : cechObj sP J.open_ 4 3) (e : ρ.cochainMap 4 3 (timeWedge A B C ω w) = v)
    (z : Cocycle sP R 4) {x : H_cech sP R.U 4 3} (hc : x = z.ambientClass) (m : ℕ)
    (h : ∀ hv : cechDiff sP J.open_ 4 3 v = 0,
      PairRefinement.degreeComparison z ν m ((cechFormComplex sP J 4).mkH 3 v hv)) :
    ProductDegree A B C (ν.comp ρ) ω w hw x m := by
  subst x
  exact degree_from_wedge A B C ρ ν ω w hw v e z.ambientClass m h

variable {k E : Type} [Field k] [CharZero k] [Field E] [CharZero E] [Algebra k E]
  (φ : CoeffRing →+* E) (hm : φ vertexCoefficient = 1)
  (grad : ∀ i : Fin 4, Ideal.span (Set.range (gradientEntry (polynomial φ i))) = ⊤)
  [SmoothOfRelativeDimension 3 (toBase φ)] [(threefold φ).IsSeparated]
  [IsLocallyNoetherian (threefold φ)]

local notation "s" => toBase φ
local notation "r" => (s) ≫ Spec.map (CommRingCat.ofHom (algebraMap k E))
local notation "T" => V φ hm

variable {X Y Z S : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of k)}
  {sS : S ⟶ Spec (CommRingCat.of k)} {U : FinAffineCover X}
  {B : FinAffineCover (threefold φ)} {ψ : CoeffRing →+* k}
  {f : threefold φ ⟶ X} (hf : f ≫ sX = toBase φ ≫ Spec.map (CommRingCat.ofHom (algebraMap k E)))
  (a : Fin B.m → Fin U.m) (ha : ∀ i, B.open_ i ≤ f ⁻¹ᵁ U.open_ (a i))
  (q : X ⟶ threefold ψ) (p : threefold φ ⟶ threefold ψ)
  (ω : deRhamSec sX ⊤ 1) (τ : E)
  (A : Fin U.m → Fin 4 → k) (hA : ∀ i, U.open_ i ≤ q ⁻¹ᵁ linearOpen ψ (A i))
  (hB : ∀ i, B.open_ i ≤ p ⁻¹ᵁ linearOpen ψ (A (a i)))
  (F : Atlas (toBase φ ≫ Spec.map (CommRingCat.ofHom (algebraMap k E))))
  (ν : Refinement F.V B) (b : Fin 4 → k)
  (g : Y ⟶ threefold φ) (l : Z ⟶ Y) [IsClosedImmersion g] [IsClosedImmersion l]
  {ι : Type} [Fintype ι] [Nonempty ι]
  (D : KProdData (specBase k E) sS (toBase φ ≫ Spec.map (CommRingCat.ofHom (algebraMap k E))))
  (N : FinAffineCover S)

local notation "O" => FinAffineCover.ofAffine (Spec (CommRingCat.of E))
local notation "W" => KProdData.cover D (O) N
local notation "dτ" => timeForm k (s) τ ⊤
local notation "H" => ofLinear p (dτ) B (A ∘ a) hB b
local notation "C" => charts (H) F ν
local notation "z" => cupCocycle (H) F ν
local notation "y" => linearEdge q ω U A hA

/-- The degree identity needed for descent is computed directly on
the pullback of the original cup. -/
theorem pulled_fiber_degree
    (hq : f ≫ q = p)
    (hω : deRhamMap (secPullback hf (le_preimage_top f ⊤)) 1 ω = (dτ))
    (hτ : ∀ η : Ω[E⁄k], ∃ c : E, c • KaehlerDifferential.D k E τ = η)
    (hg : g.ker = F.I) (hl : PrincipalFiber (r) p (A ∘ a) hB b g l)
    (ho : GoodFiber φ (l ≫ g)) (e : Sec ((l ≫ g) ≫ (s)) ⊤ ≃ₐ[E] (ι → E))
    (σ : Refinement (W) (T)) (ρ : Refinement (T) (C).U)
    (x : cechObj sX U.open_ 2 2) (hx : cechDiff sX U.open_ 2 2 x = 0)
    (hd : ∃ d, pullRow hf B U a ha 2 2 x - F.refinedTwo ν = cechDiff (r) B.open_ 2 1 d)
    (u : deRhamSec (specBase k E) ⊤ 1)
    (w : cechObj sS N.open_ 3 3) (hw : cechDiff sS N.open_ 3 3 w = 0)
    (v : cechObj (r) (T).open_ 3 3)
    (hv : cechDiff (s) (T).open_ 3 3 (changeRow k (s) (T).open_ 3 3 v) = 0)
    (ht : orderedSectionTrace φ grad hm (changeRow k (s) (T).open_ 3 3 v (I φ hm)) = 3)
    (he : σ.cochainMap 4 3 (timeWedge D (O) N u w) =
      prefixForm (dτ) (fun _ => le_top) v) :
    ProductDegree D (O) N (ρ.comp σ) u w hw
      (pullThree hf U B a ha 4 (rowProduct x 1 (y))
        (rowProduct_closed x hx _ (linearEdge_closed q ω U A hA)))
      (Finset.univ : Finset ι).card := by
  have hc := pull_hyperplane_class hf a ha q p hq ω (dτ) hω A hA hB F ν b x hx hd
  refine degree_on_product D (O) N σ ρ u w hw _ he (z) hc (Finset.univ : Finset ι).card ?_
  intro h
  exact closed_fiber_degree φ hm p τ F ν (A ∘ a) hB b g l grad hτ hg hl ho e ρ v hv ht h

end CycleQ2IncidenceCupGlobal

section Projections

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2CurveOpenGermComparison (toTargetField)
open CycleQ2CurveGenericSections (GenericField)
open CycleQ2AffineResidueEvaluation (specBase)
open CycleQ2IncidenceBoundaryGenericFiber (fromGeneric)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericField)
open CycleQ2NativeWeightedCover (ambientToField)
open CycleQ2IncidenceSupported.TimeKernel (timeForm)
open CycleQ2GenericHodgeModel (genericHodgeIso)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2HodgeTwistCoefficientChange (morphism)
open scoped KaehlerDifferential

namespace CycleQ2IncidenceCupGlobal

section Time

variable {k L E : Type} [Field k] [Field L] [Field E] [Algebra k L] [Algebra k E]
  [Algebra L E] [IsScalarTower k L E]

/-- Negating the time coordinate accounts for the sign in the test edge. -/
theorem negative_time_coordinate {P : Scheme.{0}} (π : P ⟶ Spec (CommRingCat.of E))
    (τ : L) (u : deRhamModule k L 1)
    (hu : u = ⟨ExteriorAlgebra.ι L (KaehlerDifferential.D k L τ), by simp⟩) :
    deRhamMap (secPullback (f := π) (sY := specBase k E) rfl (le_preimage_top π ⊤)) 1
      (-extendForm k L E u) = timeForm k π (algebraMap L E (-τ)) ⊤ := by
  have e : -u = (⟨ExteriorAlgebra.ι L (KaehlerDifferential.D k L (-τ)), by simp⟩ :
      deRhamModule k L 1) := by
    rw [hu]
    apply Subtype.ext
    change -ExteriorAlgebra.ι L (KaehlerDifferential.D k L τ) =
      ExteriorAlgebra.ι L (KaehlerDifferential.D k L (-τ))
    rw [map_neg, map_neg]
  rw [← (extendForm k L E).map_neg, e, extendForm_time]

theorem negative_time_spans [Algebra.IsSeparable L E] (e : Module.Basis (Fin 1) L Ω[L⁄k])
    (τ : L) (he : e 0 = KaehlerDifferential.D k L τ) (x : Ω[E⁄k]) :
    ∃ a : E, a • KaehlerDifferential.D k E (algebraMap L E (-τ)) = x := by
  obtain ⟨z, hz⟩ := spans_after_extension k L E e τ he x
  exact ⟨-z, by rw [map_neg, map_neg, neg_smul, smul_neg, neg_neg, hz]⟩

variable {X X' Y P P' : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of k)}
  {sX' : X' ⟶ Spec (CommRingCat.of k)} {sY : Y ⟶ Spec (CommRingCat.of k)}
  {sP : P ⟶ Spec (CommRingCat.of k)} {sP' : P' ⟶ Spec (CommRingCat.of k)}
  (A : KProdData sX sY sP) (B : KProdData sX' sY sP')
  {f : P' ⟶ P} {g : X' ⟶ X} (hf : f ≫ sP = sP') (hg : g ≫ sX = sX')

private theorem time_on_square (he : f ≫ A.π₁ = B.π₁ ≫ g) (ω : deRhamSec sX ⊤ 1) :
    deRhamMap (secPullback hf (le_preimage_top f ⊤)) 1
      (-deRhamMap (secPullback A.h₁ (le_preimage_top A.π₁ ⊤)) 1 ω) =
    deRhamMap (secPullback B.h₁ (le_preimage_top B.π₁ ⊤)) 1
      (-deRhamMap (secPullback hg (le_preimage_top g ⊤)) 1 ω) := by
  have eq : (secPullback hf (le_preimage_top f ⊤)).comp
      (secPullback A.h₁ (le_preimage_top A.π₁ ⊤)) =
      (secPullback B.h₁ (le_preimage_top B.π₁ ⊤)).comp (secPullback hg (le_preimage_top g ⊤)) := by
    apply AlgHom.ext
    intro a
    refine (KunnethPullbackAux.appLE_appLE_apply f A.π₁ ⊤ ⊤ ⊤ (le_preimage_top _ _)
      (le_preimage_top _ _) a).trans ?_
    rw [KunnethPullbackAux.appLE_eq_of_eq he]
    exact (KunnethPullbackAux.appLE_appLE_apply B.π₁ g ⊤ ⊤ ⊤ (le_preimage_top _ _)
      (le_preimage_top _ _) a).symm
  rw [map_neg, map_neg, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    ← deRhamMap_comp, ← deRhamMap_comp, eq]

end Time

variable {C D : Scheme.{0}} [IsIntegral C]
  (c : C ⟶ Spec (CommRingCat.of genericField)) (j : D ⟶ C) [IsOpenImmersion j]
  (v : Spec (CommRingCat.of (GenericField c)) ⟶ D) (hv : v ≫ j = fromGeneric c)
  (E : Type) [Field E] [Algebra genericField E] [Algebra (GenericField c) E]
  [IsScalarTower genericField (GenericField c) E]

local notation "A" => KProdData.ofPullback (j ≫ c) ambientToField
local notation "B" => monicProduct E
local notation "f" => fromSplit c j v hv E (B)
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap (GenericField c) E)) ≫ v

omit [IsOpenImmersion j] in
/-- The spatial map of the marked test becomes coefficient extension. -/
theorem fromSplit_spatial :
    (f) ≫ spatial (j ≫ c) = morphism coeff (algebraMap genericField E) := by
  rw [spatial, fromSplit, pullback.lift_snd_assoc]
  change (morphism coeff (algebraMap genericField E) ≫ genericHodgeIso.hom) ≫
    genericHodgeIso.inv = _
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

variable {P : Scheme.{0}} {sP : P ⟶ Spec (CommRingCat.of genericField)}
  (A' : KProdData (specBase genericField E) ambientToField sP)

/-- The time form in the pulled test is the negative extension of the
generic value on any nonempty time chart. -/
theorem fromSplit_time (O : D.Opens) [Nonempty O] (ω : deRhamSec (j ≫ c) ⊤ 1) :
    deRhamMap (secPullback (fromSplit_base c j v hv E A')
      (le_preimage_top (fromSplit c j v hv E A') ⊤)) 1
      (-deRhamMap (secPullback (A).h₁ (le_preimage_top (A).π₁ ⊤)) 1 ω) =
    deRhamMap (secPullback A'.h₁ (le_preimage_top A'.π₁ ⊤)) 1
      (-extendForm genericField (GenericField c) E
        (deRhamMap (toTargetField c j O) 1 (deRhamSecRes (j ≫ c) le_top 1 ω))) := by
  have h := deRhamSecRes_secPullback (extended_over_base c j v hv E) (le_top : O ≤ ⊤)
    (le_refl ⊤) (extended_le c j v hv E O) (le_preimage_top (g) ⊤) 1 ω
  rw [deRhamSecRes_id, LinearMap.id_apply] at h
  refine (time_on_square (A) A' (fromSplit_base c j v hv E A') (extended_over_base c j v hv E)
    (pullback.lift_fst _ _ _) ω).trans ?_
  exact congrArg (fun u => deRhamMap (secPullback A'.h₁ (le_preimage_top A'.π₁ ⊤)) 1 (-u))
    (h.trans (extendForm_generic c j v hv E O _).symm)

end CycleQ2IncidenceCupGlobal
end Projections
end

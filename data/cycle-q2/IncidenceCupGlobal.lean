import Proposal.IncidenceAtlasCup
import Proposal.IncidenceCupFormula
import Proposal.GenericTraceCorner
import Proposal.IncidenceTraceExtension
import Proposal.IncidenceCupFunctional
import Proposal.IncidenceCurveIntegration
import HodgeComputer.Constructions.CechDeRham.TraceGluing
import Proposal.IncidenceCupHyperplaneSymbol

section

/-!
# Global incidence cup and its chartwise trace

Descend the degree-four differential on a common refinement to the product of
an arbitrary finite affine time cover and the four spatial charts. Tracing its
Čech degree-three component gives compatible one-forms on the whole time open.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceCupGlobal

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2IncidenceSupported
open CycleQ2GenericSharedCanonicalTrace (originalTrace)
open CycleQ2GenericTraceCorner (genericCover genericCorner chartClass_traceKunnethPushforward)
open CycleQ2IncidenceCupFormula (theta)
open CycleQ2FilteredCupTrace (closed_top top_class)
open CycleQ2MarkedFilteredPullback (pullRow)

attribute [local irreducible] H_dR H_dR_equiv H_dR_cup H_dR_pullback kunnethPushforward

open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2GeometricHodgeThreefold (threefold toBase)
open CycleQ2GenericHodgeModel (genericHodgeIso)
open CycleQ2GenericDoublePoleAtlas (gradientCover)
open CycleQ2NativeUpperFrame (upperClass)
open CycleQ2IncidenceTraceRow (column)

attribute [local instance] CycleQ2SharedNativeTraceLinear.separated

open CycleQ2LiteralIncidenceRelativeSpread (Time curveMap)
open CycleQ2LiteralIncidenceNormalizedSlice (toRaw)
open CycleQ2LiteralIncidenceRelativeCompletion (Completion structureMap inclusion)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient genericField genericPoint)
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2NativeWeightedCover (ambientToField)
open CycleQ2ProductCoefficients (productBase)
open CycleQ2IncidenceAtlasClass (incidenceClass)

local instance : genericAmbient.IsSeparated := CycleQ2NativeWeightedCover.ambient_separated

/-- The identity pullback of a Čech row is ordinary refinement. -/
theorem pullRow_id {k : Type} [Field k] {X : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of k))
    {U V : FinAffineCover X} (ρ : Refinement U V) (p q : ℕ) (a : cechObj s U.open_ p q) :
    pullRow (Category.id_comp s) V U ρ.index ρ.le_open p q a = ρ.cochainMap p q a := by
  funext α
  have e : secPullback (f := 𝟙 X) (Category.id_comp s)
      (show V.inter α ≤ 𝟙 X ⁻¹ᵁ U.inter (ρ.index ∘ α) from ρ.inter_le α) =
      secRes s (ρ.inter_le α) := by
    ext x
    change (Scheme.Hom.appLE (𝟙 X) _ _ _).hom x = (X.presheaf.map _).hom x
    simp only [Scheme.Hom.appLE]
    change (𝟙 _ ≫ X.presheaf.map _).hom x = (X.presheaf.map _).hom x
    rw [Category.id_comp]
    rfl
  exact congrArg (fun φ => deRhamMap φ p (a (ρ.index ∘ α))) e

/-- The refinement condition for pulling back from the spatial cover. -/
abbrev Subordinate {X Y : Scheme.{0}} (f : X ⟶ Y) (R : FinAffineCover X) (G : FinAffineCover Y)
    (σ : Fin R.m → Fin G.m) : Prop :=
  ∀ i, R.open_ i ≤ f ⁻¹ᵁ G.open_ (σ i)

section Product

variable {D : Scheme.{0}} (d : D ⟶ Spec (CommRingCat.of genericField))

/-- The spatial projection expressed on the monic model. -/
def spatial : pullback d ambientToField ⟶ threefold coeff :=
  pullback.snd _ _ ≫ genericHodgeIso.inv

theorem spatial_over : spatial d ≫ toBase coeff = productBase d ambientToField := by
  rw [spatial, Category.assoc, CycleQ2GenericHodgeModel.genericHodgeIso_inv_over]
  exact (KProdData.ofPullback d ambientToField).h₂

theorem spatial_comp : 𝟙 _ ≫ pullback.snd d ambientToField = spatial d ≫ genericHodgeIso.hom := by
  simp [spatial]

variable [D.IsSeparated]
  (hD : Nonempty (FinAffineCover D)) (hT : Nonempty (FinAffineCover genericAmbient))
  (hP : Nonempty (FinAffineCover (pullback d ambientToField))) (U : FinAffineCover D)

local notation "Q" => productBase d ambientToField
local notation "A" => KProdData.ofPullback d ambientToField
local notation "W" => KProdData.cover (A) U genericCover
local notation "B" => cechDeRhamBicomplex (Q) (W)
local notation "T" => cechDeRhamComplex (Q) (W)

/-- The corner on a single row gives the chartwise class of the actual pushforward. -/
theorem trace_row (w : cechObj (Q) (W).open_ 4 3)
    (ht : (B).totD 7 ((B).totSingle (rfl : 4 + 3 = 7) w) = 0)
    (z : H_dR (Q) hP 7)
    (e : H_dR_equiv (Q) hP (W) 7
      ((T).mkH 7 ((B).totSingle (rfl : 4 + 3 = 7) w) ht) = z) (i : Fin U.m) :
    chartClass U i 1 ((H_dR_equiv d hD U 1).symm
      (kunnethPushforward (A) hD hT hP 1 6 (originalTrace hT) z)) =
    (exactForms genericField _ 1).mkQ (deRhamSecRes d (le_inter_const U i 0) 1
      ((A).traceFamily genericCover genericCorner 1 U w (fun _ => i))) := by
  subst z
  refine (chartClass_traceKunnethPushforward d hD hT hP U i _).trans ?_
  refine (((A).cornerSlant U genericCover i genericCorner 1).onH_dR_equiv hP 6 rfl _).trans ?_
  change (exactForms genericField _ 1).mkQ ((A).traceRow U genericCover i genericCorner 1 w) = _
  exact congrArg _ ((A).traceFamily_apply genericCover genericCorner 1 i w).symm

end Product

section Incidence

variable (V : parameterScheme.Opens) (t : Fin 3 → ℂ) {C D : Scheme.{0}}
  (r : C ⟶ Completion V) (c : C ⟶ Spec (CommRingCat.of genericField))
  (hc : r ≫ structureMap V = c ≫ genericPoint)
  (j : D ⟶ C) (a : D ⟶ Time toRaw V) (ha : j ≫ r = a ≫ inclusion V)
  [IsOpenImmersion j] [IsProper c] [SmoothOfRelativeDimension 1 c] [D.IsSeparated]
  (hs : SmoothOfRelativeDimension 1 (curveMap toRaw V t))
  (hD : Nonempty (FinAffineCover D)) (hT : Nonempty (FinAffineCover genericAmbient))

local notation "Q" => productBase (j ≫ c) ambientToField
local notation "A" => KProdData.ofPullback (j ≫ c) ambientToField
local notation "hP" => Nonempty.intro (KProdData.cover (KProdData.ofPullback (j ≫ c) ambientToField)
  (Classical.choice hD) (Classical.choice hT))

local instance : IsLocallyNoetherian (pullback (j ≫ c) ambientToField) := by
  let := CycleQ2IncidenceAtlasClass.productBase_smooth c j
  let : Smooth (Q) := SmoothOfRelativeDimension.smooth 4 (Q)
  exact LocallyOfFiniteType.isLocallyNoetherian (Q)

local notation "F" => incidenceAtlas V t r c hc j a ha hs

local instance : SmoothOfRelativeDimension 4 (Q) :=
  CycleQ2IncidenceAtlasClass.productBase_smooth c j

variable (U : FinAffineCover D)
local notation "W" => KProdData.cover (A) U genericCover
local notation "B" => cechDeRhamBicomplex (Q) (W)
local notation "T" => cechDeRhamComplex (Q) (W)
local notation "g" => spatial (j ≫ c)
local notation "hg" => spatial_over (j ≫ c)

/-- The incidence two-forms cupped with the double-pole edges on a common refinement. -/
def row (R : FinAffineCover (pullback (j ≫ c) ambientToField))
    (ρ : Refinement (incidenceAtlas V t r c hc j a ha hs).V R)
    (σ : Fin R.m → Fin gradientCover.m) (hσ : Subordinate (g) R gradientCover σ) :
    cechObj (Q) R.open_ 4 3 :=
  cechCupTerm (Q) R 2 2 2 1 (ρ.cochainMap 2 2 (F).twoForms)
    (pullRow (hg) R gradientCover σ hσ 2 1 column.edges)

theorem row_eq
    (R : FinAffineCover (pullback (j ≫ c) ambientToField))
    (ρ : Refinement (incidenceAtlas V t r c hc j a ha hs).V R)
    (σ : Fin R.m → Fin gradientCover.m)
    (hσ : Subordinate (g) R gradientCover σ) :
    row V t r c hc j a ha hs R ρ σ hσ =
    (F).cupRow (Category.id_comp (Q)) (hg) R column ρ.index ρ.le_open σ hσ := by
  unfold row Atlas.cupRow
  rw [pullRow_id]

/-- Any descent represents the original cup on the full parameter open. -/
theorem cup_of_descent
    (R : FinAffineCover (pullback (j ≫ c) ambientToField))
    (ν : Refinement (W) R) (ρ : Refinement (incidenceAtlas V t r c hc j a ha hs).V R)
    (σ : Fin R.m → Fin gradientCover.m)
    (hσ : Subordinate (g) R gradientCover σ)
    (w : cechObj (Q) (W).open_ 4 3) (hw : cechDiff (Q) (W).open_ 4 3 w = 0)
    (b : cechObj (Q) R.open_ 4 2)
    (hb : ν.cochainMap 4 3 w - row V t r c hc j a ha hs R ρ σ hσ =
      cechDiff (Q) R.open_ 4 2 b) :
    H_dR_equiv (Q) hP (W) 7
      ((T).mkH 7 ((B).totSingle (rfl : 4 + 3 = 7) w) (closed_top (W) w hw)) =
    H_dR_cup (Q) hP 4 3 (incidenceClass V t r c hc j a ha hs hD hT)
      (H_dR_pullback (A).h₂ hP hT 3 (upperClass 0)) := by
  obtain ⟨ht, he⟩ := incidence_cup V t r c hc j a ha hs hD hT (Category.id_comp (Q))
    (hg) (spatial_comp (j ≫ c)) hP R ρ.index ρ.le_open σ hσ
  rw [H_dR_pullback_id, LinearMap.id_apply] at he
  rw [row_eq] at hb
  exact (top_class ν hP w _ (closed_top (W) w hw) ht b hb).trans he.symm

/-- Any descent gives the chart classes of θ after reduction modulo exact forms. -/
theorem theta_of_descent
    (R : FinAffineCover (pullback (j ≫ c) ambientToField))
    (ν : Refinement (W) R) (ρ : Refinement (incidenceAtlas V t r c hc j a ha hs).V R)
    (σ : Fin R.m → Fin gradientCover.m)
    (hσ : Subordinate (g) R gradientCover σ)
    (w : cechObj (Q) (W).open_ 4 3) (hw : cechDiff (Q) (W).open_ 4 3 w = 0)
    (b : cechObj (Q) R.open_ 4 2)
    (hb : ν.cochainMap 4 3 w - row V t r c hc j a ha hs R ρ σ hσ =
      cechDiff (Q) R.open_ 4 2 b) (i : Fin U.m) :
    chartClass U i 1 ((H_dR_equiv (j ≫ c) hD U 1).symm
      (theta V t r c hc j a ha hs hD hT)) =
    (exactForms genericField _ 1).mkQ (deRhamSecRes (j ≫ c) (le_inter_const U i 0) 1
      ((A).traceFamily genericCover genericCorner 1 U w (fun _ => i))) :=
  trace_row (j ≫ c) hD hT hP U w (closed_top (W) w hw) _
    (cup_of_descent V t r c hc j a ha hs hD hT U R ν ρ σ hσ w hw b hb) i

/-- A single coherent descent computes θ on every parameter chart. -/
theorem exists_row :
    ∃ (R : FinAffineCover (pullback (j ≫ c) ambientToField)) (ν : Refinement (W) R)
      (ρ : Refinement (F).V R) (σ : Fin R.m → Fin gradientCover.m)
      (hσ : Subordinate (g) R gradientCover σ)
      (w : cechObj (Q) (W).open_ 4 3) (b : cechObj (Q) R.open_ 4 2),
      cechDiff (Q) (W).open_ 4 3 w = 0 ∧
      ν.cochainMap 4 3 w - row V t r c hc j a ha hs R ρ σ hσ = cechDiff (Q) R.open_ 4 2 b ∧
      let ω := (A).traceFamily genericCover genericCorner 1 U w
      cechDiff (j ≫ c) U.open_ 1 0 ω = 0 ∧
      ∀ i, chartClass U i 1 ((H_dR_equiv (j ≫ c) hD U 1).symm
        (theta V t r c hc j a ha hs hD hT)) =
        (exactForms genericField _ 1).mkQ
          (deRhamSecRes (j ≫ c) (le_inter_const U i 0) 1 (ω (fun _ => i))) := by
  obtain ⟨R, ν, f, σ, hf, hσ⟩ := common_cover (𝟙 _) (g) (F).V gradientCover (W)
  let ρ : Refinement (F).V R := ⟨f, hf⟩
  obtain ⟨w, hw, b, hb⟩ := (F).cupRow_descent (Category.id_comp (Q)) (hg) R column
    ρ.index ρ.le_open σ hσ ν
  rw [← row_eq] at hb
  exact ⟨R, ν, ρ, σ, hσ, w, b, hw, hb, (A).traceFamily_closed genericCover genericCorner 1 w hw,
    theta_of_descent V t r c hc j a ha hs hD hT U R ν ρ σ hσ w hw b hb⟩

end Incidence

end CycleQ2IncidenceCupGlobal
end

#print axioms CycleQ2IncidenceCupGlobal.exists_row

end

section

/-!
## Detecting the incidence trace on an open cover

A regular differential on the proper curve has no rational primitive unless
it vanishes. A compatible row on a test open is already regular there, so
only the omitted points require a separate check. Each nonempty chart then
detects the class, even if the chartwise comparison holds only modulo exact forms.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidenceCupRegular

open CategoryTheory AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham
open CycleQ2CurveGenericSections CycleQ2CurveOpenGermComparison
open CycleQ2CurveNormalGeometry CycleQ2CurveCupRow CycleQ2IncidenceTraceExtension

variable {k : Type} [Field k] {C D : Scheme.{0}} [IsIntegral C]
  (c : C ⟶ Spec (CommRingCat.of k)) (j : D ⟶ C) [IsOpenImmersion j]

section Proper

variable (hstalk : ∀ x : C, ValuationRing (C.presheaf.stalk x))
  (hdim : ∀ W : C.affineOpens, Ring.KrullDimLE 1 Γ(C, W.1))
  (hC : Nonempty (FinAffineCover C))

include hstalk hdim hC in
/-- The only everywhere regular differential with a rational primitive is zero. -/
theorem generic_not_exact [CharZero k] [C.IsSeparated] [IsProper c]
    [SmoothOfRelativeDimension 1 c] (ξ : deRhamModule k (GenericField c) 1)
    (hne : ξ ≠ 0) (hreg : ∀ x, RegularAt c x ξ) :
    (exactForms k (GenericField c) 1).mkQ ξ ≠ 0 := by
  obtain ⟨V, hV⟩ := exists_nonempty_cover hC
  let : ∀ i, Nonempty (V.open_ i) := hV
  obtain ⟨i, _⟩ := Opens.mem_iSup.mp
    (show genericPoint C ∈ ⨆ i, V.open_ i by rw [V.covers]; trivial)
  let : IsAffine (V.open_ i).toScheme := V.isAffine i
  have hi : ⊤ ≤ (V.open_ i).ι ⁻¹ᵁ V.open_ i := (V.open_ i).ι_preimage_self.ge
  intro he
  obtain ⟨α, hδ, hα, hz⟩ := exists_regular_row_mod_exact c (V.open_ i).ι V i hi
    hstalk hdim 0 ξ hne hreg (by rw [map_zero, he])
  exact readForm_not_exact c (V.open_ i).ι V i hi hstalk hdim α hδ hα hz.symm

end Proper

/-- Restricting a section on the test scheme does not change its generic
value in the function field of the proper curve. -/
theorem toTargetField_restrict {A B : D.Opens} [Nonempty A] [Nonempty B]
    (h : A ≤ B) (a : deRhamSec (j ≫ c) B 1) :
    deRhamMap (toTargetField c j A) 1 (deRhamSecRes (j ≫ c) h 1 a) =
      deRhamMap (toTargetField c j B) 1 a := by
  let e := imageSections c j B
  let b := deRhamMap e.symm.toAlgHom 1 a
  have hb : deRhamMap (secPullback (f := j) (sY := c) rfl
      (Scheme.Hom.preimage_image_eq j B).ge) 1 b = a := by
    change deRhamMap e.toAlgHom 1 (deRhamMap e.symm.toAlgHom 1 a) = a
    rw [← LinearMap.comp_apply, ← deRhamMap_comp, AlgEquiv.comp_symm, deRhamMap_id]
    rfl
  rw [← hb, deRhamSecRes_secPullback (f := j) (sX := c) rfl (j.image_mono h) h
    (Scheme.Hom.preimage_image_eq j A).ge, deRhamMap_pullback, deRhamMap_pullback,
    formsToField_restrict]

variable (U : FinAffineCover D) [∀ i, Nonempty (U.open_ i)]
  (ω : cechObj (j ≫ c) U.open_ 1 0) (hδ : cechDiff (j ≫ c) U.open_ 1 0 ω = 0)
  (i : Fin U.m)

/-- Generic value of the one-form on one chart of the test scheme. -/
def genericVertex : deRhamModule k (GenericField c) 1 :=
  deRhamMap (toTargetField c j (U.open_ i)) 1
    (deRhamSecRes (j ≫ c) (le_inter_const U i 0) 1 (ω (fun _ => i)))

include hδ in
theorem genericVertex_eq (l : Fin U.m) :
    genericVertex c j U ω i = genericVertex c j U ω l := by
  let : Nonempty D := Nonempty.map Subtype.val (inferInstance : Nonempty (U.open_ i))
  let : IsIntegral D := isIntegral_of_isOpenImmersion j
  let β : Fin 2 → Fin U.m := ![l, i]
  have h := congrFun hδ β
  change (∑ k : Fin 2, (-1 : ℤ) ^ k.val • deRhamSecRes (j ≫ c)
    (opensInter_le_face U.open_ β k) 1 (ω (β ∘ k.succAbove))) = 0 at h
  rw [Fin.sum_univ_two] at h
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
    ← sub_eq_add_neg, sub_eq_zero] at h
  have h₁ : β ∘ (0 : Fin 2).succAbove = fun _ => i := by funext k; fin_cases k; rfl
  have h₀ : β ∘ (1 : Fin 2).succAbove = fun _ => l := by funext k; fin_cases k; rfl
  have hi : U.inter β ≤ U.open_ i := opensInter_le U.open_ β 1
  have hl : U.inter β ≤ U.open_ l := opensInter_le U.open_ β 0
  unfold genericVertex
  rw [← toTargetField_restrict c j hi, ← toTargetField_restrict c j hl,
    deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]
  exact congrArg (deRhamMap (toTargetField c j (U.inter β)) 1)
    ((deRhamSecRes_cech_congr (j ≫ c) _ ω h₁ _ _).symm.trans
      (h.trans (deRhamSecRes_cech_congr (j ≫ c) _ ω h₀ _ _)))

include hδ in
/-- A given vertex already extends regularly over the image of the entire test scheme. -/
theorem regularAt_of_mem (x : C) (hx : x ∈ j.opensRange) :
    RegularAt c x (genericVertex c j U ω i) := by
  obtain ⟨y, rfl⟩ := hx
  obtain ⟨l, hl⟩ := Opens.mem_iSup.mp (show y ∈ ⨆ l, U.open_ l by rw [U.covers]; trivial)
  have hy : j y ∈ j ''ᵁ U.open_ l := ⟨y, hl, rfl⟩
  rw [genericVertex_eq c j U ω hδ i l]
  unfold genericVertex toTargetField
  rw [deRhamMap_comp, LinearMap.comp_apply]
  exact regularAt_section c hy _

variable [CharZero k] [C.IsSeparated] [IsProper c] [SmoothOfRelativeDimension 1 c]
  (hstalk : ∀ x : C, ValuationRing (C.presheaf.stalk x))
  (hdim : ∀ W : C.affineOpens, Ring.KrullDimLE 1 Γ(C, W.1))
  (hC : Nonempty (FinAffineCover C))
  (hne : genericVertex c j U ω i ≠ 0)
  (hb : ∀ x, x ∉ j.opensRange → RegularAt c x (genericVertex c j U ω i))

include hδ hstalk hdim hC hne hb in
/-- Nonvanishing and boundary regularity at a single vertex suffice to rule out
a primitive on every chart. -/
theorem vertex_not_exact (l : Fin U.m) :
    (exactForms k (Sec (j ≫ c) (U.open_ l)) 1).mkQ
      (deRhamSecRes (j ≫ c) (le_inter_const U l 0) 1 (ω (fun _ => l))) ≠ 0 := by
  have hreg (x : C) : RegularAt c x (genericVertex c j U ω i) := by
    by_cases hx : x ∈ j.opensRange
    · exact regularAt_of_mem c j U ω hδ i x hx
    · exact hb x hx
  intro he
  apply generic_not_exact c hstalk hdim hC _ hne hreg
  rw [genericVertex_eq c j U ω hδ i l]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (deRhamMap_mem_exactForms (toTargetField c j (U.open_ l)) 1
      ((Submodule.Quotient.mk_eq_zero _).mp he))

include hδ hstalk hdim hC hne hb in
/-- A class represented chartwise modulo exact forms by the compatible
trace family is nonzero. -/
theorem theta_ne_zero [D.IsSeparated] (hD : Nonempty (FinAffineCover D))
    (θ : H_dR (j ≫ c) hD 1)
    (hθ : ∀ l, chartClass U l 1 ((H_dR_equiv (j ≫ c) hD U 1).symm θ) =
      (exactForms k (Sec (j ≫ c) (U.open_ l)) 1).mkQ
        (deRhamSecRes (j ≫ c) (le_inter_const U l 0) 1 (ω (fun _ => l)))) :
    θ ≠ 0 := by
  intro he
  apply vertex_not_exact c j U ω hδ i hstalk hdim hC hne hb i
  rw [← hθ i, he, map_zero, map_zero]

end CycleQ2IncidenceCupRegular

#print axioms CycleQ2IncidenceCupRegular.generic_not_exact
#print axioms CycleQ2IncidenceCupRegular.vertex_not_exact
#print axioms CycleQ2IncidenceCupRegular.theta_ne_zero
end

end

section

/-!
## The generic incidence coefficient on the restricted column

The one-form from the global Čech descent is the chart functional on the
restriction of the initial upper column to the test surface. This equality
already holds for differential forms before reducing modulo exact forms.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceCupGlobal

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2IncidenceSupported
open CycleQ2GenericTraceCorner (genericCover genericCorner)
open CycleQ2MarkedFilteredPullback (pullRow)
open CycleQ2IncidenceBoundaryColumn (edge_closed)
open CycleQ2IncidenceCupRegular (genericVertex)
open CycleQ2CurveOpenGermComparison (toTargetField)
open CycleQ2GenericSmoothCurveGraph (TestSurface)
open CycleQ2IncidenceAtlasClass (testEmbedding testEmbedding_base)
open CycleQ2GenericDoublePoleAtlas (gradientCover)
open CycleQ2IncidenceTraceRow (column)

open CycleQ2LiteralIncidenceRelativeSpread (Time curveMap)
open CycleQ2LiteralIncidenceNormalizedSlice (toRaw)
open CycleQ2LiteralIncidenceRelativeCompletion (Completion structureMap inclusion)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient genericField genericPoint)
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2NativeWeightedCover (ambientToField)
open CycleQ2ProductCoefficients (productBase)

local instance : genericAmbient.IsSeparated := CycleQ2NativeWeightedCover.ambient_separated

variable (V : parameterScheme.Opens) (t : Fin 3 → ℂ) {C D : Scheme.{0}}
  (r : C ⟶ Completion V) (c : C ⟶ Spec (CommRingCat.of genericField))
  (hc : r ≫ structureMap V = c ≫ genericPoint)
  (j : D ⟶ C) (a : D ⟶ Time toRaw V) (ha : j ≫ r = a ≫ inclusion V)
  [IsOpenImmersion j] [IsProper c] [SmoothOfRelativeDimension 1 c] [D.IsSeparated]
  (hs : SmoothOfRelativeDimension 1 (curveMap toRaw V t))

local notation "Q" => productBase (j ≫ c) ambientToField
local notation "A" => KProdData.ofPullback (j ≫ c) ambientToField
local instance : IsLocallyNoetherian (pullback (j ≫ c) ambientToField) := by
  let := CycleQ2IncidenceAtlasClass.productBase_smooth c j
  let : Smooth (Q) := SmoothOfRelativeDimension.smooth 4 (Q)
  exact LocallyOfFiniteType.isLocallyNoetherian (Q)

local notation "F" => incidenceAtlas V t r c hc j a ha hs

local notation "E" => testEmbedding V t r c hc j a ha
local notation "hE" => testEmbedding_base V t r c hc j a ha

include hc ha in
omit [IsOpenImmersion j] [IsProper c] [SmoothOfRelativeDimension 1 c] in
/-- The test surface is a closed subscheme of the product over the test open. -/
theorem testSurface_separated : (TestSurface V t a).IsSeparated := by
  refine ⟨?_⟩
  rw [← terminal.comp_from (E)]
  infer_instance

omit [D.IsSeparated] in
theorem testEmbedding_ker : (E).ker = (F).I := rfl

variable (U : FinAffineCover D)
local notation "W" => KProdData.cover (A) U genericCover
local notation "g" => spatial (j ≫ c)
local notation "hg" => spatial_over (j ≫ c)

/-- Evaluation on the first upper column recovers the traced form on each chart. -/
theorem traceFamily_eq_functional
    (R : FinAffineCover (pullback (j ≫ c) ambientToField))
    (ν : Refinement (W) R) (ρ : Refinement (incidenceAtlas V t r c hc j a ha hs).V R)
    (σ : Fin R.m → Fin gradientCover.m)
    (hσ : Subordinate (g) R gradientCover σ)
    (w : cechObj (Q) (W).open_ 4 3) (hw : cechDiff (Q) (W).open_ 4 3 w = 0)
    (b : cechObj (Q) R.open_ 4 2)
    (hb : ν.cochainMap 4 3 w - row V t r c hc j a ha hs R ρ σ hσ =
      cechDiff (Q) R.open_ 4 2 b) (i : Fin U.m) :
    letI := testSurface_separated V t r c hc j a ha
    deRhamSecRes (j ≫ c) (le_inter_const U i 0) 1
      ((A).traceFamily genericCover genericCorner 1 U w (fun _ => i)) =
    (F).functionalAt (A) U genericCover i genericCorner ν ρ (hE)
      (testEmbedding_ker V t r c hc j a ha hs)
      (restrictedEdge (hE) R (pullRow (hg) R gradientCover σ hσ 2 1 column.edges)
        (edge_closed (hg) R gradientCover σ hσ column)) := by
  let := testSurface_separated V t r c hc j a ha
  refine ((A).traceFamily_apply genericCover genericCorner 1 i w).trans ?_
  exact ((F).functionalAt_apply (A) U genericCover i genericCorner ν ρ (hE)
    (testEmbedding_ker V t r c hc j a ha hs)
    (pullRow (hg) R gradientCover σ hσ 2 1 column.edges)
    (edge_closed (hg) R gradientCover σ hσ column) w hw b hb).symm

variable [IsIntegral C] [∀ i, Nonempty (U.open_ i)]

/-- The same identification in the function field of the proper parameter curve. -/
theorem genericVertex_eq_functional
    (R : FinAffineCover (pullback (j ≫ c) ambientToField))
    (ν : Refinement (W) R) (ρ : Refinement (incidenceAtlas V t r c hc j a ha hs).V R)
    (σ : Fin R.m → Fin gradientCover.m)
    (hσ : Subordinate (g) R gradientCover σ)
    (w : cechObj (Q) (W).open_ 4 3) (hw : cechDiff (Q) (W).open_ 4 3 w = 0)
    (b : cechObj (Q) R.open_ 4 2)
    (hb : ν.cochainMap 4 3 w - row V t r c hc j a ha hs R ρ σ hσ =
      cechDiff (Q) R.open_ 4 2 b) (i : Fin U.m) :
    letI := testSurface_separated V t r c hc j a ha
    genericVertex c j U ((A).traceFamily genericCover genericCorner 1 U w) i =
    deRhamMap (toTargetField c j (U.open_ i)) 1
      ((F).functionalAt (A) U genericCover i genericCorner ν ρ (hE)
        (testEmbedding_ker V t r c hc j a ha hs)
        (restrictedEdge (hE) R (pullRow (hg) R gradientCover σ hσ 2 1 column.edges)
          (edge_closed (hg) R gradientCover σ hσ column))) :=
  congrArg (deRhamMap (toTargetField c j (U.open_ i)) 1)
    (traceFamily_eq_functional V t r c hc j a ha hs U R ν ρ σ hσ w hw b hb i)

end CycleQ2IncidenceCupGlobal
end

#print axioms CycleQ2IncidenceCupGlobal.genericVertex_eq_functional

end

section

/-!
## Generic value of a pulled back trace row

On every smaller open the evaluation of a trace row in the function field
of the complete curve agrees with the generic value of its vertex on the
original cover. The comparison holds for the forms themselves.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidenceCupRegular

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2CurveOpenGermComparison CycleQ2IncidenceTraceExtension

attribute [local instance] topNonempty

variable {k : Type} [Field k] {C D X : Scheme.{0}} [IsIntegral C]
  (c : C ⟶ Spec (CommRingCat.of k)) (j : D ⟶ C) [IsOpenImmersion j]
  (f : X ⟶ D) [IsOpenImmersion f]

/-- The section pullback of a test function agrees with the map of sections
to the function field of the proper curve. -/
theorem toTargetField_comp_pullback {A : D.Opens} [Nonempty A]
    {B : X.Opens} [Nonempty B] (h : B ≤ f ⁻¹ᵁ A) :
    (toTargetField c (f ≫ j) B).comp (secPullback (Eq.symm (Category.assoc f j c)) h) =
      toTargetField c j A := by
  let hA := (Scheme.Hom.preimage_image_eq j A).ge
  have hB : B ≤ (f ≫ j) ⁻¹ᵁ (j ''ᵁ A) := fun _ hx => hA (h hx)
  have hs : Function.Surjective (secPullback (f := j) (sY := c) rfl hA) :=
    (imageSections c j A).surjective
  have he : (secPullback (Eq.symm (Category.assoc f j c)) h).comp
      (secPullback (f := j) (sY := c) rfl hA) =
        secPullback (f := f ≫ j) (sY := c) rfl hB := by
    ext a
    exact ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE f j _ _ _ hA h) a
  rw [← AlgHom.cancel_right hs, AlgHom.comp_assoc, he,
    toTargetField_pullback, toTargetField_pullback]

theorem deRhamMap_comp_pullback {A : D.Opens} [Nonempty A] {B : X.Opens} [Nonempty B]
    (h : B ≤ f ⁻¹ᵁ A) (p : ℕ) (a : deRhamSec (j ≫ c) A p) :
    deRhamMap (toTargetField c (f ≫ j) B) p
      (deRhamMap (secPullback (Eq.symm (Category.assoc f j c)) h) p a) =
      deRhamMap (toTargetField c j A) p a := by
  rw [← LinearMap.comp_apply, ← deRhamMap_comp, toTargetField_comp_pullback]

variable (U : FinAffineCover D) [∀ i, Nonempty (U.open_ i)]
  (ω : cechObj (j ≫ c) U.open_ 1 0) (i : Fin U.m)

/-- The value on a subopen can be computed on the original vertex. -/
theorem genericVertex_pullback [Nonempty X] (g : X ⟶ D) [IsOpenImmersion g]
    (hi : ⊤ ≤ g ⁻¹ᵁ U.open_ i) :
    genericForm c (g ≫ j)
      (deRhamMap (secPullback (Eq.symm (Category.assoc g j c)) hi) 1
        (deRhamSecRes (j ≫ c) (le_inter_const U i 0) 1 (ω (fun _ => i)))) =
      genericVertex c j U ω i :=
  deRhamMap_comp_pullback c j g hi 1 _

variable {Y P : Scheme.{0}} [Y.IsSeparated]
  {sY : Y ⟶ Spec (CommRingCat.of k)} {sP : P ⟶ Spec (CommRingCat.of k)}
  (M : KProdData (j ≫ c) sY sP) (V : FinAffineCover Y) {p q : ℕ}
  (τ : CornerFunctional sY V p q k)
  (w : cechObj sP (M.cover U V).open_ (1 + (p + 1)) (q + 1))

theorem genericVertex_traceFamily :
    genericVertex c j U (M.traceFamily V τ 1 U w) i =
      deRhamMap (toTargetField c j (U.open_ i)) 1 (M.traceRow U V i τ 1 w) := by
  rw [genericVertex, M.traceFamily_apply]

/-- Evaluating the trace row on any smaller nonempty affine computes the
generic one-form of the original family. -/
theorem traceRow_pullback [Nonempty X] (g : X ⟶ D) [IsOpenImmersion g]
    (hi : ⊤ ≤ g ⁻¹ᵁ U.open_ i) :
    genericForm c (g ≫ j)
      (deRhamMap (secPullback (Eq.symm (Category.assoc g j c)) hi) 1
        (M.traceRow U V i τ 1 w)) =
      genericVertex c j U (M.traceFamily V τ 1 U w) i :=
  (deRhamMap_comp_pullback c j g hi 1 _).trans
    (genericVertex_traceFamily c j U i M V τ w).symm

end CycleQ2IncidenceCupRegular

#print axioms CycleQ2IncidenceCupRegular.genericVertex_pullback
#print axioms CycleQ2IncidenceCupRegular.traceRow_pullback
end

end

section

/-!
## Testing the global incidence coefficient against one generator

For the actual test surface the spatial four-chart cover determines
linear frames for the hyperplane edge on the chosen refinement. A
generic proportionality to this edge gives a formula for the generic
value of the traced global cup.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceCupGlobal

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2IncidenceSupported
open CycleQ2GenericTraceCorner (genericCover genericCorner)
open CycleQ2MarkedFilteredPullback (pullRow)
open CycleQ2IncidenceBoundaryColumn (edge_closed)
open CycleQ2IncidenceCupRegular (genericVertex)
open CycleQ2CurveOpenGermComparison (toTargetField)
open CycleQ2GenericSmoothCurveGraph (TestSurface)
open CycleQ2IncidenceAtlasClass (testEmbedding testEmbedding_base)
open CycleQ2GenericDoublePoleAtlas (gradientCover)
open CycleQ2IncidenceTraceRow (column)

open CycleQ2LiteralIncidenceRelativeSpread (Time curveMap)
open CycleQ2LiteralIncidenceNormalizedSlice (toRaw)
open CycleQ2LiteralIncidenceRelativeCompletion (Completion structureMap inclusion)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient genericField genericPoint)
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2NativeWeightedCover (ambientToField)
open CycleQ2ProductCoefficients (productBase)

local instance : genericAmbient.IsSeparated := CycleQ2NativeWeightedCover.ambient_separated

variable (V : parameterScheme.Opens) (t : Fin 3 → ℂ) {C D : Scheme.{0}}
  (r : C ⟶ Completion V) (c : C ⟶ Spec (CommRingCat.of genericField))
  (hc : r ≫ structureMap V = c ≫ genericPoint)
  (j : D ⟶ C) (a : D ⟶ Time toRaw V) (ha : j ≫ r = a ≫ inclusion V)
  [IsOpenImmersion j] [IsProper c] [SmoothOfRelativeDimension 1 c] [D.IsSeparated]
  (hs : SmoothOfRelativeDimension 1 (curveMap toRaw V t))

local notation "Q" => productBase (j ≫ c) ambientToField
local notation "A" => KProdData.ofPullback (j ≫ c) ambientToField
local instance : IsLocallyNoetherian (pullback (j ≫ c) ambientToField) := by
  let := CycleQ2IncidenceAtlasClass.productBase_smooth c j
  let : Smooth (Q) := SmoothOfRelativeDimension.smooth 4 (Q)
  exact LocallyOfFiniteType.isLocallyNoetherian (Q)

local notation "F" => incidenceAtlas V t r c hc j a ha hs

local notation "E" => testEmbedding V t r c hc j a ha
local notation "hE" => testEmbedding_base V t r c hc j a ha

open TopologicalSpace
open CycleQ2CurveGenericSections (GenericField)
open CycleQ2MarkedTimeCohomology (timeScalar)
open CycleQ2MonicGenericSmooth (coeff)
open CycleQ2GeometricHodgeThreefold (coordinateOpen)
open CycleQ2GenericHodgeModel (genericHodgeIso)
open CycleQ2GenericTraceCorner (modelCover)
open CycleQ2GenericDoublePoleAtlas (transport_preimage)

variable (U : FinAffineCover D)
local notation "W" => KProdData.cover (A) U genericCover
local notation "g" => spatial (j ≫ c)
local notation "hg" => spatial_over (j ≫ c)

section Coordinates

omit [D.IsSeparated] [IsOpenImmersion j] [IsProper c] [SmoothOfRelativeDimension 1 c] in
/-- The spatial frames on the refined product are the four weight-one coordinates. -/
theorem coordinate_frames (R : FinAffineCover (pullback (j ≫ c) ambientToField))
    (ν : Refinement (W) R) (i : Fin R.m) :
    R.open_ i ≤ (g) ⁻¹ᵁ coordinateOpen coeff
      (KProdData.coverSnd (mU := U.m) (mV := 4) (ν.index i)) := by
  refine ((ν.le_open i).trans ((A).cover_le_snd U genericCover (ν.index i))).trans ?_
  let k := KProdData.coverSnd (mU := U.m) (mV := genericCover.m) (ν.index i)
  change pullback.snd (j ≫ c) ambientToField ⁻¹ᵁ genericCover.open_ k ≤
    (pullback.snd (j ≫ c) ambientToField ≫ genericHodgeIso.inv) ⁻¹ᵁ modelCover.open_ k
  rw [← transport_preimage genericHodgeIso modelCover k, ← Scheme.Hom.comp_preimage,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The sign places the logarithm before the time differential. -/
def testHyperplane (R : FinAffineCover (pullback (j ≫ c) ambientToField))
    (ν : Refinement (W) R) (ω : deRhamSec (j ≫ c) ⊤ 1) (b : Fin 4 → genericField) :
    Hyperplane (Q) R :=
  Hyperplane.ofCoordinates (g)
    (-deRhamMap (secPullback (A).h₁ (le_preimage_top (A).π₁ ⊤)) 1 ω) R
    (fun i ↦ KProdData.coverSnd (mU := U.m) (mV := 4) (ν.index i))
    (coordinate_frames c j U R ν) b

end Coordinates

variable [IsIntegral C] [∀ i, Nonempty (U.open_ i)]

local notation "L" => GenericField c
local notation "p" => (E) ≫ pullback.fst (j ≫ c) ambientToField

/-- Generic testing of the actual global cup against a second class in the
same restriction image. -/
theorem genericVertex_proportional
    (R : FinAffineCover (pullback (j ≫ c) ambientToField))
    (ν : Refinement (W) R) (ρ : Refinement (incidenceAtlas V t r c hc j a ha hs).V R)
    (σ : Fin R.m → Fin gradientCover.m)
    (hσ : Subordinate (g) R gradientCover σ)
    (w : cechObj (Q) (W).open_ 4 3) (hw : cechDiff (Q) (W).open_ 4 3 w = 0)
    (b : cechObj (Q) R.open_ 4 2)
    (hb : ν.cochainMap 4 3 w - row V t r c hc j a ha hs R ρ σ hσ =
      cechDiff (Q) R.open_ 4 2 b) (i : Fin U.m)
    {B : Type} [CommRing B] [IsDomain B] [Algebra B (L)] [IsFractionRing B (L)]
    (m : D ⟶ Spec (CommRingCat.of B)) {T : Scheme.{0}} (f : T ⟶ TestSurface V t a)
    (l : T ⟶ Spec (CommRingCat.of (L)))
    (cart : IsPullback f l ((p) ≫ m) (Spec.map (CommRingCat.ofHom (algebraMap B (L)))))
    (hι : ∀ r : B, toTargetField c j (U.open_ i) (timeScalar (j ≫ c) m (U.open_ i) r) =
      algebraMap B (L) r)
    (z : LinearMap.range (restriction (hE) R)) (d : L)
    (hz : genericEdgeClass (hE) R ((p) ≫ m) f (L) l cart z =
      d • genericEdgeClass (hE) R ((p) ≫ m) f (L) l cart
        (restrictedEdge (hE) R (pullRow (hg) R gradientCover σ hσ 2 1 column.edges)
          (edge_closed (hg) R gradientCover σ hσ column))) :
    letI := testSurface_separated V t r c hc j a ha
    d • genericVertex c j U ((A).traceFamily genericCover genericCorner 1 U w) i =
    deRhamMap (toTargetField c j (U.open_ i)) 1
      ((F).functionalAt (A) U genericCover i genericCorner ν ρ (hE)
        (testEmbedding_ker V t r c hc j a ha hs) z) := by
  let := testSurface_separated V t r c hc j a ha
  have := CycleQ2IncidenceAtlasClass.product_noetherianSpace c j
  have : NoetherianSpace (TestSurface V t a) := (E).isClosedEmbedding.isInducing.noetherianSpace
  rw [genericVertex_eq_functional V t r c hc j a ha hs U R ν ρ σ hσ w hw b hb i]
  exact ((F).functionalAt_generic_proportional (A) U genericCover i genericCorner ν ρ (hE)
    (testEmbedding_ker V t r c hc j a ha hs) m ((p) ≫ m) rfl f (L) l cart
    (toTargetField c j (U.open_ i)) hι z _ d hz).symm

end CycleQ2IncidenceCupGlobal
end

end

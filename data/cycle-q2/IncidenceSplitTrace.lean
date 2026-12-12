import Proposal.IncidenceCupFunctionalWedge
import HodgeComputer.Constructions.CechDeRham.SupportPair
import Proposal.IncidenceGenericTest
import Proposal.IncidenceCupTimeWedgeKernel
import HodgeComputer.Constructions.CechDeRham.FiniteTraceResidue
import Proposal.IncidenceCupDegree

/-!
# Descent of the hyperplane trace from the splitting field

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-!
## Descent of the coefficient of a supported cup

The product cover, the cover used for the incidence equations and the
one used for the splitting field need not have compatible labels.
Pull the whole coherent class to the new refinement. A comparison there
can be tested by the original corner functional before passing to
one-forms modulo exact differentials.
-/

noncomputable section
namespace CycleQ2IncidenceSupported

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2RelativeHodgePullback (pull differential inter_le)

variable {K : Type} [Field K] {P P' : Scheme.{0}}
  {sP : P ⟶ Spec (CommRingCat.of K)} {sP' : P' ⟶ Spec (CommRingCat.of K)}
  {F : P' ⟶ P} (hF : F ≫ sP = sP')

section Rows

variable (U : FinAffineCover P) (V : FinAffineCover P')
  (ρ : Fin V.m → Fin U.m) (hρ : ∀ i, V.open_ i ≤ F ⁻¹ᵁ U.open_ (ρ i))
  (p : ℕ) (z : cechObj sP U.open_ p 3) (hz : cechDiff sP U.open_ p 3 z = 0)

local notation "R" => pull hF (FinAffineCover.open_ V) (FinAffineCover.open_ U) ρ hρ

include hz in
theorem pull_closed_three : cechDiff sP' V.open_ p 3 ((R) p 3 z) = 0 := by
  rw [differential, hz, map_zero]

/-- Pullback of a coherent degree-three cocycle with explicit labels. -/
def pullThree : H_cech sP' V p 3 :=
  (cechFormComplex sP' V p).mkH 3 ((R) p 3 z) (pull_closed_three hF U V ρ hρ p z hz)

include hz in
theorem pullThree_refine {W : FinAffineCover P'} (ν : Refinement V W)
    (σ : Fin W.m → Fin U.m) (hσ : ∀ i, W.open_ i ≤ F ⁻¹ᵁ U.open_ (σ i))
    (e : ρ ∘ ν.index = σ) :
    ν.mapH (sX := sP') p 3 (pullThree hF U V ρ hρ p z hz) =
      pullThree hF U W σ hσ p z hz := by
  subst σ
  apply congrArg (Submodule.mkQ ((cechFormComplex sP' W p).boundariesInCycles 3))
  apply Subtype.ext
  change ν.cochainMap p 3 ((R) p 3 z) =
    pull hF W.open_ U.open_ (ρ ∘ ν.index) hσ p 3 z
  funext α
  have e := deRhamSecRes_secPullback hF le_rfl (ν.inter_le α)
    (inter_le W.open_ U.open_ (ρ ∘ ν.index) hσ α)
    (inter_le V.open_ U.open_ ρ hρ (ν.index ∘ α)) p (z ((ρ ∘ ν.index) ∘ α))
  rw [deRhamSecRes_id] at e
  exact e

variable [P'.IsSeparated]

include hz in
/-- Appending two copies of the same cover allows independent label
choices on the two copies. -/
theorem pullThree_eq (σ : Fin V.m → Fin U.m)
    (hσ : ∀ i, V.open_ i ≤ F ⁻¹ᵁ U.open_ (σ i)) :
    pullThree hF U V ρ hρ p z hz = pullThree hF U V σ hσ p z hz := by
  let A := V.append V
  let τ : Fin A.m → Fin U.m := Fin.append ρ σ
  have hτ (i : Fin A.m) : A.open_ i ≤ F ⁻¹ᵁ U.open_ (τ i) := by
    change Fin.append V.open_ V.open_ i ≤ F ⁻¹ᵁ U.open_ (Fin.append ρ σ i)
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left, Fin.append_left]
      exact hρ j
    · rw [Fin.append_right, Fin.append_right]
      exact hσ j
  let a : Refinement A V :=
    ⟨Fin.castAdd V.m, fun i => (Fin.append_left V.open_ V.open_ i).ge⟩
  let b : Refinement A V :=
    ⟨Fin.natAdd V.m, fun i => (Fin.append_right V.open_ V.open_ i).ge⟩
  rw [← pullThree_refine hF U A τ hτ p z hz a ρ hρ (funext (Fin.append_left ρ σ)),
    ← pullThree_refine hF U A τ hτ p z hz b σ hσ (funext (Fin.append_right ρ σ)),
    Refinement.mapH_eq sP' a p b 3]

omit [P'.IsSeparated] in
theorem pullThree_descent {W : FinAffineCover P} (ν : Refinement W U)
    (w : cechObj sP W.open_ p 3) (hw : cechDiff sP W.open_ p 3 w = 0)
    (b : cechObj sP U.open_ p 2)
    (hb : ν.cochainMap p 3 w - z = cechDiff sP U.open_ p 2 b) :
    pullThree hF U V ρ hρ p z hz =
      pullThree hF W V (ν.index ∘ ρ)
        (fun i => (hρ i).trans (F.preimage_mono (ν.le_open _))) p w hw := by
  let σ := ν.index ∘ ρ
  have hσ (i : Fin V.m) : V.open_ i ≤ F ⁻¹ᵁ W.open_ (σ i) :=
    (hρ i).trans (F.preimage_mono (ν.le_open _))
  have he : (R) p 3 (ν.cochainMap p 3 w) = pull hF V.open_ W.open_ σ hσ p 3 w := by
    funext α
    have e := deRhamSecRes_secPullback hF (ν.inter_le (ρ ∘ α)) le_rfl
      (inter_le V.open_ U.open_ ρ hρ α) (inter_le V.open_ W.open_ σ hσ α) p
      (w (σ ∘ α))
    rw [deRhamSecRes_id] at e
    exact e.symm
  symm
  let C := cechFormComplex sP' V p
  apply (C.mkH_eq_mkH_iff 3 _ _ _ _).mpr
  apply (C.mem_boundaries_succ_iff 2 _).mpr
  refine ⟨(R) p 2 b, ?_⟩
  change cechDiff sP' V.open_ p 2 ((R) p 2 b) =
    pull hF V.open_ W.open_ σ hσ p 3 w - (R) p 3 z
  rw [differential, ← hb, map_sub, he]

end Rows

section Product

variable {X X' Y : Scheme.{0}}
  {sX : X ⟶ Spec (CommRingCat.of K)} {sX' : X' ⟶ Spec (CommRingCat.of K)}
  {sY : Y ⟶ Spec (CommRingCat.of K)}
  (D : KProdData sX sY sP) (D' : KProdData sX' sY sP')
  (U : FinAffineCover X) (U' : FinAffineCover X') (V : FinAffineCover Y)
  (i : Fin U.m) (i' : Fin U'.m) (τ : CornerFunctional sY V 2 2 K)
  {f : X' ⟶ X} (hf : f ≫ sX = sX') (h₁ : F ≫ D.π₁ = D'.π₁ ≫ f)
  (h₂ : F ≫ D.π₂ = D'.π₂) (hi : ∀ j, U'.open_ j ≤ f ⁻¹ᵁ U.open_ i)

local notation "W" => KProdData.cover D U V
local notation "W'" => KProdData.cover D' U' V

private def indexAt (a : Fin (U'.m * V.m)) : Fin (U.m * V.m) :=
  finProdFinEquiv (i, KProdData.coverSnd a)

local notation "j" => indexAt U U' V i

include h₁ h₂ hi in
private theorem indexAt_le (a : Fin (W').m) : (W').open_ a ≤ F ⁻¹ᵁ (W).open_ ((j) a) := by
  change prodRect D'.π₁ D'.π₂ (U'.open_ (KProdData.coverFst a)) (V.open_ (KProdData.coverSnd a)) ≤
    F ⁻¹ᵁ prodRect D.π₁ D.π₂ (U.open_ (KProdData.coverFst ((j) a)))
      (V.open_ (KProdData.coverSnd ((j) a)))
  simp only [prodRect, KProdData.coverFst, KProdData.coverSnd, indexAt, Equiv.symm_apply_apply]
  rw [Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage,
    h₁, h₂, Scheme.Hom.comp_preimage]
  exact inf_le_inf (D'.π₁.preimage_mono (hi _)) le_rfl

variable [Y.IsSeparated] [P'.IsSeparated] {R' : FinAffineCover P'}
    (ν' : Refinement (D'.cover U' V) R')

local notation "hj" => indexAt_le D D' U U' V i h₁ h₂ hi

include h₁ h₂ hi in
private theorem trace_pull (w : cechObj sP (W).open_ 4 3) (hw : cechDiff sP (W).open_ 4 3 w = 0)
    (l : Fin R'.m → Fin (W).m) (hl : ∀ a, R'.open_ a ≤ F ⁻¹ᵁ (W).open_ (l a)) :
    refinedTraceAt D' U' V i' τ ν' (pullThree hF (W) R' l hl 4 w hw) =
      deRhamMap (secPullback hf (hi i')) 1 (D.traceRow U V i τ 1 w) := by
  let h (a : Fin R'.m) := (ν'.le_open a).trans ((hj) (ν'.index a))
  rw [pullThree_eq hF (W) R' l hl 4 w hw ((j) ∘ ν'.index) h,
    ← pullThree_refine hF (W) (W') (j) (hj) 4 w hw ν' ((j) ∘ ν'.index) h rfl,
    refinedTraceAt, LinearMap.comp_apply, LinearEquiv.coe_coe]
  let x := pullThree hF (W) (W') (j) (hj) 4 w hw
  change coordinateTraceAt D' U' V i' τ
    ((ν'.formEquiv sP' 4 3).symm ((ν'.formEquiv sP' 4 3) x)) = _
  rw [LinearEquiv.symm_apply_apply]
  refine traceRow_natural D U V i τ D' U' i' hf hF h₁ h₂ (hi i') w
    (pull hF (W').open_ (W).open_ (j) (hj) 4 3 w) ?_
  have eq : (j) ∘ D'.leftTuple U' V i' τ.index = D.leftTuple U V i τ.index := by
    funext a
    simp [indexAt, KProdData.coverSnd, KProdData.leftTuple]
  have same {α : Fin 4 → Fin (W).m} (e : α = D.leftTuple U V i τ.index)
      (h : (W').inter (D'.leftTuple U' V i' τ.index) ≤ F ⁻¹ᵁ (W).inter α) :
      deRhamMap (secPullback hF h) 4 (w α) =
        deRhamMap (secPullback hF (timeCorner_le D U V i τ D' U' i' h₁ h₂ (hi i'))) 4
          (w (D.leftTuple U V i τ.index)) := by
    subst α
    rfl
  exact same eq (inter_le (W').open_ (W).open_ (j) (hj) _)

variable [P.IsSeparated] {R : FinAffineCover P} (ν : Refinement (D.cover U V) R)
  (σ : Fin R'.m → Fin R.m) (hσ : ∀ a, R'.open_ a ≤ F ⁻¹ᵁ R.open_ (σ a))

include h₁ h₂ hi in
/-- The coefficient of an arbitrary closed four-form can be evaluated
after passage to the splitting field. The two refinements and the label
map between them are independent. -/
theorem refinedTraceAt_pull (z : cechObj sP R.open_ 4 3) (hz : cechDiff sP R.open_ 4 3 z = 0) :
    refinedTraceAt D' U' V i' τ ν' (pullThree hF R R' σ hσ 4 z hz) =
      deRhamMap (secPullback hf (hi i')) 1
        (refinedTraceAt D U V i τ ν ((cechFormComplex sP R 4).mkH 3 z hz)) := by
  obtain ⟨w, hw, b, hb⟩ := ν.exists_descent sP 4 2 z hz
  rw [refinedTraceAt_apply D U V i τ ν z hz w hw b hb,
    pullThree_descent hF R R' σ hσ 4 z hz ν w hw b hb]
  exact trace_pull hF D D' U U' V i i' τ hf h₁ h₂ hi ν' w hw _ _

end Product

section Value

variable [CharZero K] {X Y : Scheme.{0}} [Y.IsSeparated] [P.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    (D : KProdData sX sY sP) (U : FinAffineCover X) (V : FinAffineCover Y)
    (i : Fin U.m) (τ : CornerFunctional sY V 2 2 K) {R : FinAffineCover P}
    (ν : Refinement (D.cover U V) R)

local notation "W" => KProdData.cover D U V

private theorem cancel_three {M : Type} [AddCommGroup M] [Module K M] (x y : M)
    (m : ℕ) (h : (3 : ℕ) • (-x) = m • ((3 : K) • y)) :
    x = -(m : K) • y := by
  rw [← Nat.cast_smul_eq_nsmul K, Nat.cast_ofNat, ← Nat.cast_smul_eq_nsmul K, smul_comm] at h
  have e : -x = (m : K) • y := by
    simpa only [inv_smul_smul₀ (show (3 : K) ≠ 0 from by norm_num)] using
      congrArg (fun u : M => (3 : K)⁻¹ • u) h
  rw [neg_smul, ← e, neg_neg]

/-- The value is a ground-field integer. The degree three of the
normalizing generator cancels before we descend the time form. -/
theorem refinedTraceAt_degree (x : H_cech sP R 4 3) (ω : deRhamSec sX ⊤ 1)
    (w : cechObj sY V.open_ 3 3) (hw : cechDiff sY V.open_ 3 3 w = 0)
    (ht : τ.toLinearMap (w τ.index) = 3) (m : ℕ)
    (he : (3 : ℕ) • (-x) = m • ν.mapH (sX := sP) 4 3
      ((cechFormComplex sP (W) 4).mkH 3 (timeWedge D U V ω w)
        (timeWedge_closed D U V ω w hw))) :
    refinedTraceAt D U V i τ ν x = -(m : K) • deRhamSecRes sX le_top 1 ω := by
  have h := congrArg (refinedTraceAt D U V i τ ν) he
  rw [map_nsmul, map_neg, map_nsmul] at h
  let a := (cechFormComplex sP (W) 4).mkH 3 (timeWedge D U V ω w)
    (timeWedge_closed D U V ω w hw)
  have e : refinedTraceAt D U V i τ ν (ν.mapH (sX := sP) 4 3 a) =
      (3 : K) • deRhamSecRes sX (le_top : U.open_ i ≤ ⊤) 1 ω := by
    change coordinateTraceAt D U V i τ ((ν.formEquiv sP 4 3).symm ((ν.formEquiv sP 4 3) a)) = _
    rw [LinearEquiv.symm_apply_apply, ← ht]
    exact traceRow_timeWedge D U V i τ ω w
  rw [e] at h
  exact cancel_three _ _ m h

end Value

end CycleQ2IncidenceSupported
end

/-!
## Descending the generic trace from an algebraic splitting field

The time differential stays a generator over a separable extension.
On every nonempty time chart, evaluation over the extension is scalar
extension of the same germ in the function field of the proper curve.
This comparison is injective on one-forms before taking the quotient by
exact forms.
-/

noncomputable section
namespace CycleQ2IncidenceCupGlobal

open CategoryTheory AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham
open CycleQ2AffineResidueEvaluation (specBase sectionEquiv sectionAlg)
open CycleQ2IncidenceBoundaryGenericFiber (fromGeneric fromGeneric_base)
open CycleQ2IncidenceBoundaryProjection (specBase_over baseEquiv_natural)
open CycleQ2CurveGenericSections CycleQ2CurveOpenGermComparison
open CycleQ2IncidenceSupported.TimeKernel (timeForm scalar)
open scoped KaehlerDifferential

section Fields

variable (K L E : Type) [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]
  [Algebra L E] [IsScalarTower K L E]

local notation "ι" => IsScalarTower.toAlgHom K L E

/-- Evaluate an absolute time one-form as a global section on the new point. -/
def extendForm : deRhamModule K L 1 →ₗ[K] deRhamSec (specBase K E) ⊤ 1 :=
  deRhamMap ((sectionEquiv K E).toAlgHom.comp (ι)) 1

variable [Algebra.IsSeparable L E]

theorem extendForm_injective : Function.Injective (extendForm K L E) := by
  intro u v huv
  apply deRhamMap_injective_of_isSeparable K L E 1
  apply_fun deRhamMap (sectionEquiv K E).symm.toAlgHom 1 at huv
  unfold extendForm at huv
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← deRhamMap_comp,
    ← AlgHom.comp_assoc, AlgEquiv.symm_comp, AlgHom.id_comp] at huv
  exact huv

/-- A time coordinate whose differential is a basis before splitting
supplies the generator used by the absolute time wedge. -/
theorem spans_after_extension (e : Module.Basis (Fin 1) L Ω[L⁄K]) (τ : L)
    (he : e 0 = KaehlerDifferential.D K L τ) (ω : Ω[E⁄K]) :
    ∃ z : E, z • KaehlerDifferential.D K E (algebraMap L E τ) = ω := by
  let : Algebra.FormallyEtale L E := Algebra.FormallyEtale.of_isSeparable L E
  let b := IntegralTrace.baseChangeKaehlerBasis (L := E) e
  have h : b 0 = KaehlerDifferential.D K E (algebraMap L E τ) := by
    rw [show b 0 = _ from IntegralTrace.baseChangeKaehlerBasis_zero e,
      he, KaehlerDifferential.map_D]
  exact ⟨b.repr ω 0, by rw [← h]; simpa using b.sum_repr ω⟩

omit [Algebra.IsSeparable L E] in
theorem extendForm_time {P : Scheme.{0}} (s : P ⟶ Spec (CommRingCat.of E)) (τ : L) :
    deRhamMap (secPullback (f := s) (sY := specBase K E) rfl (le_preimage_top s ⊤)) 1
      (extendForm K L E
        (⟨ExteriorAlgebra.ι L (KaehlerDifferential.D K L τ), by simp⟩ : deRhamModule K L 1)) =
      timeForm K s (algebraMap L E τ) ⊤ := by
  let f := (secPullback (f := s) (sY := specBase K E) rfl (le_preimage_top s ⊤)).comp
    ((sectionEquiv K E).toAlgHom.comp (ι))
  rw [extendForm, ← LinearMap.comp_apply, ← deRhamMap_comp]
  apply Subtype.ext
  change deRhamAlgMap f (ExteriorAlgebra.ι L (KaehlerDifferential.D K L τ)) = _
  rw [deRhamAlgMap_ι, kaehlerMap_D]
  have h : f τ = scalar K s ⊤ (algebraMap L E τ) := rfl
  rw [h]
  rfl

end Fields

section GenericPoint

variable {K : Type} [Field K] {C D : Scheme.{0}} [IsIntegral C]
  (c : C ⟶ Spec (CommRingCat.of K)) (j : D ⟶ C) [IsOpenImmersion j]
  (v : Spec (CommRingCat.of (GenericField c)) ⟶ D) (hv : v ≫ j = fromGeneric c)

local notation "L" => GenericField c

include hv in
theorem generic_le (W : D.Opens) [Nonempty W] : ⊤ ≤ v ⁻¹ᵁ W := by
  rw [← j.preimage_image_eq W, ← Scheme.Hom.comp_preimage, hv]
  intro x _
  have h : fromGeneric c x ∈ Set.range (fromGeneric c) := Set.mem_range_self x
  change fromGeneric c x ∈ Set.range (C.fromSpecStalk (genericPoint C)) at h
  rw [Scheme.range_fromSpecStalk] at h
  exact h.mem_open (j ''ᵁ W).isOpen (generic_mem _)

omit [IsOpenImmersion j] in
include hv in
theorem generic_over_base : v ≫ j ≫ c = specBase K L := by
  rw [← Category.assoc, hv, fromGeneric_base]

include hv in
private theorem generic_app (W : D.Opens) [Nonempty W] :
    secPullback (generic_over_base c j v hv) (generic_le c j v hv W) =
      (sectionEquiv K L).toAlgHom.comp (toTargetField c j W) := by
  let U := j ''ᵁ W
  have hs : Function.Surjective (secPullback (f := j) (sY := c) rfl
      (Scheme.Hom.preimage_image_eq j W).ge) := (imageSections c j W).surjective
  rw [← AlgHom.cancel_right hs, AlgHom.comp_assoc, toTargetField_pullback]
  have aux (f : Spec (CommRingCat.of L) ⟶ C) (hf : f = fromGeneric c) (h : ⊤ ≤ f ⁻¹ᵁ U) :
      f.appLE U ⊤ h = C.germToFunctionField U ≫ (Scheme.ΓSpecIso (CommRingCat.of L)).inv := by
    subst f
    have hU := generic_mem U
    change (C.fromSpecStalk (genericPoint C)).appLE U ⊤ h = _
    erw [Scheme.Hom.appLE, Scheme.fromSpecStalk_app hU, Category.assoc, Category.assoc,
      ← Functor.map_comp]
  ext a
  exact (ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE v j _ _ _
    (Scheme.Hom.preimage_image_eq j W).ge (generic_le c j v hv W)) a).trans
      (ConcreteCategory.congr_hom (aux _ hv _) a)

variable (E : Type) [Field E] [Algebra K E] [Algebra (GenericField c) E]
  [IsScalarTower K (GenericField c) E]

local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap L E))

omit [IsOpenImmersion j] in
include hv in
theorem extended_over_base : ((g) ≫ v) ≫ j ≫ c = specBase K E := by
  rw [Category.assoc, generic_over_base c j v hv]
  exact specBase_over (specBase K L) rfl (specBase K E) rfl

omit [Algebra K E] [IsScalarTower K (GenericField c) E] in
include hv in
theorem extended_le (W : D.Opens) [Nonempty W] : ⊤ ≤ ((g) ≫ v) ⁻¹ᵁ W := by
  rw [Scheme.Hom.comp_preimage]
  exact (le_preimage_top (g) ⊤).trans ((g).preimage_mono (generic_le c j v hv W))

include hv in
/-- Extension of the generic value on the selected chart is evaluation
on the point over the larger field. -/
theorem extendForm_generic (W : D.Opens) [Nonempty W] (ω : deRhamSec (j ≫ c) W 1) :
    extendForm K L E (deRhamMap (toTargetField c j W) 1 ω) =
      deRhamMap (secPullback (extended_over_base c j v hv E) (extended_le c j v hv E W)) 1 ω := by
  let a := secPullback (specBase_over (specBase K L) rfl (specBase K E) rfl)
    (le_preimage_top (g) ⊤)
  have eq : (sectionEquiv K E).toAlgHom.comp (IsScalarTower.toAlgHom K L E) =
      a.comp (sectionEquiv K L).toAlgHom := by
    apply AlgHom.ext
    intro b
    exact (baseEquiv_natural (specBase K L) rfl (specBase K E) rfl b).symm
  rw [extendForm, ← LinearMap.comp_apply, ← deRhamMap_comp, eq,
    AlgHom.comp_assoc, ← generic_app c j v hv W]
  have e : a.comp (secPullback (generic_over_base c j v hv) (generic_le c j v hv W)) =
      secPullback (extended_over_base c j v hv E) (extended_le c j v hv E W) := by
    apply AlgHom.ext
    intro b
    exact ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE (g) v _ _ _
      (generic_le c j v hv W) (le_preimage_top (g) ⊤)) b
  rw [e]

open CycleQ2IncidenceSupported

variable [Algebra.IsSeparable (GenericField c) E] [CharZero K]
  {Y P P' : Scheme.{0}} [Y.IsSeparated] [P.IsSeparated] [P'.IsSeparated]
  {sY : Y ⟶ Spec (CommRingCat.of K)} {sP : P ⟶ Spec (CommRingCat.of K)}
  {sP' : P' ⟶ Spec (CommRingCat.of K)}
  (A : KProdData (j ≫ c) sY sP) (A' : KProdData (specBase K E) sY sP')
  {F : P' ⟶ P} (hF : F ≫ sP = sP')
  (h₁ : F ≫ A.π₁ = A'.π₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap (GenericField c) E)) ≫ v)
  (h₂ : F ≫ A.π₂ = A'.π₂)
  (U : FinAffineCover D) (V : FinAffineCover Y) (i : Fin U.m) [Nonempty (U.open_ i)]
  (tr : CornerFunctional sY V 2 2 K) {R : FinAffineCover P} {R' : FinAffineCover P'}
  (ν : Refinement (A.cover U V) R)
  (ν' : Refinement (A'.cover (FinAffineCover.ofAffine _) V) R')
  (σ : Fin R'.m → Fin R.m) (hσ : ∀ a, R'.open_ a ≤ F ⁻¹ᵁ R.open_ (σ a))

local notation "Ue" => FinAffineCover.ofAffine (Spec (CommRingCat.of E))
local notation "We" => KProdData.cover A' (Ue) V

include h₁ h₂ hv in
/-- The test hyperplane uses the *negative* pulled time differential.
Its sign cancels the one from the connecting map for the point classes.
An absolute degree calculation over the splitting field therefore gives
the positive point count over the original function field. -/
theorem generic_trace_degree (z : cechObj sP R.open_ 4 3) (hz : cechDiff sP R.open_ 4 3 z = 0)
    (u : deRhamModule K L 1) (w : cechObj sY V.open_ 3 3) (hw : cechDiff sY V.open_ 3 3 w = 0)
    (ht : tr.toLinearMap (w tr.index) = 3) (m : ℕ)
    (he : (3 : ℕ) • (-pullThree hF R R' σ hσ 4 z hz) =
      m • ν'.mapH (sX := sP') 4 3 ((cechFormComplex sP' (We) 4).mkH 3
        (timeWedge A' (Ue) V (-extendForm K L E u) w)
        (timeWedge_closed A' (Ue) V (-extendForm K L E u) w hw))) :
    deRhamMap (toTargetField c j (U.open_ i)) 1
      (refinedTraceAt A U V i tr ν ((cechFormComplex sP R 4).mkH 3 z hz)) = (m : K) • u := by
  have h := refinedTraceAt_degree A' (Ue) V (0 : Fin 1) tr ν' _ _ _ hw ht m he
  have e := refinedTraceAt_pull hF A A' U (Ue) V i (0 : Fin 1) tr
    (extended_over_base c j v hv E) h₁ h₂ (fun _ => extended_le c j v hv E (U.open_ i))
    ν' ν σ hσ z hz
  apply extendForm_injective K L E
  rw [extendForm_generic c j v hv E, map_smul]
  refine e.symm.trans (h.trans ?_)
  change -(m : K) • deRhamSecRes (specBase K E) (le_refl ⊤) 1 (-extendForm K L E u) = _
  rw [deRhamSecRes_id, LinearMap.id_apply]
  exact neg_smul_neg (m : K) _

end GenericPoint

end CycleQ2IncidenceCupGlobal
end

/-!
## The marked degree test on the extended threefold

Pull the actual coherent hyperplane cup back to the splitting field.
There the time form in the chosen hyperplane edge has the opposite sign
to the basis of the time differentials. A degree calculation for this
four-form gives a ground-field scalar for the original pairing.
-/

noncomputable section
namespace CycleQ2IncidenceCupGlobal

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2IncidenceSupported
open CycleQ2GenericTraceCorner (genericCover genericCorner)
open CycleQ2CurveOpenGermComparison (toTargetField)
open CycleQ2CurveGenericSections (GenericField)
open CycleQ2AffineResidueEvaluation (specBase)
open CycleQ2IncidenceBoundaryGenericFiber (fromGeneric)
open CycleQ2IncidenceAtlasClass (testEmbedding_base)
open CycleQ2LiteralIncidenceRelativeSpread (Time curveMap)
open CycleQ2LiteralIncidenceNormalizedSlice (toRaw)
open CycleQ2LiteralIncidenceRelativeCompletion (Completion structureMap inclusion)
open CycleQ2LiteralIncidenceGenericCorrespondence (genericAmbient genericField genericPoint)
open CycleQ2IncidenceEtaleParameter (parameterScheme)
open CycleQ2NativeWeightedCover (ambientToField)
open CycleQ2ProductCoefficients (productBase)

local instance : genericAmbient.IsSeparated := CycleQ2NativeWeightedCover.ambient_separated

section Comparison

variable (V : parameterScheme.Opens) (t : Fin 3 → ℂ) {C D : Scheme.{0}}
  (r : C ⟶ Completion V) (c : C ⟶ Spec (CommRingCat.of genericField))
  (hc : r ≫ structureMap V = c ≫ genericPoint)
  (j : D ⟶ C) (a : D ⟶ Time toRaw V) (ha : j ≫ r = a ≫ inclusion V)
  [IsOpenImmersion j] [IsProper c] [SmoothOfRelativeDimension 1 c] [D.IsSeparated]
  (hs : SmoothOfRelativeDimension 1 (curveMap toRaw V t))
  (U : FinAffineCover D) [IsIntegral C] [∀ i, Nonempty (U.open_ i)]
  (R : FinAffineCover (pullback (j ≫ c) ambientToField))
  (ν : Refinement ((KProdData.ofPullback (j ≫ c) ambientToField).cover U genericCover) R)
  (ρ : Refinement (incidenceAtlas V t r c hc j a ha hs).V R)
  (i : Fin U.m) (ω : deRhamSec (j ≫ c) ⊤ 1) (b : Fin 4 → genericField)

local notation "Q" => productBase (j ≫ c) ambientToField
local notation "A" => KProdData.ofPullback (j ≫ c) ambientToField
local notation "G" => incidenceAtlas V t r c hc j a ha hs
local notation "H" => testHyperplane c j U R ν ω b
local notation "L" => GenericField c
local notation "k" => genericField

local instance : IsLocallyNoetherian (pullback (j ≫ c) ambientToField) := by
  let := CycleQ2IncidenceAtlasClass.productBase_smooth c j
  let : Smooth (Q) := SmoothOfRelativeDimension.smooth 4 (Q)
  exact LocallyOfFiniteType.isLocallyNoetherian (Q)

/-- The ambient four-form used in the marked comparison. -/
def hyperplaneCup : cechObj (Q) R.open_ 4 3 :=
  rowProduct ((G).refinedTwo ρ) 1 (H).z

local notation "Z" => hyperplaneCup V t r c hc j a ha hs U R ν ρ ω b

omit [IsIntegral C] [∀ i, Nonempty (U.open_ i)] in
theorem hyperplaneCup_closed : cechDiff (Q) R.open_ 4 3 (Z) = 0 :=
  rowProduct_closed ((G).refinedTwo ρ) ((G).refinedTwo_closed ρ) (H).z (H).hz

local notation "hz" => hyperplaneCup_closed V t r c hc j a ha hs U R ν ρ ω b

/-- Evaluate the explicit cup rather than a choice of lift from the
restriction image. -/
theorem hyperplaneValue_eq :
    hyperplaneValue V t r c hc j a ha hs U R ν ρ i ω b =
      deRhamMap (toTargetField c j (U.open_ i)) 1
        (refinedTraceAt (A) U genericCover i genericCorner ν
          ((cechFormComplex (Q) R 4).mkH 3 (Z) (hz))) := by
  let := testSurface_separated V t r c hc j a ha
  unfold hyperplaneValue
  dsimp only
  rw [Atlas.functionalAt, LinearMap.comp_apply, Atlas.restrictedCup_apply]
  rfl

variable (v : Spec (CommRingCat.of (GenericField c)) ⟶ D) (hv : v ≫ j = fromGeneric c)
  (E : Type) [Field E] [Algebra genericField E] [Algebra (GenericField c) E]
  [IsScalarTower genericField (GenericField c) E] [Algebra.IsSeparable (GenericField c) E]
  {P : Scheme.{0}} [P.IsSeparated] {sP : P ⟶ Spec (CommRingCat.of genericField)}
  (A' : KProdData (specBase genericField E) ambientToField sP)

local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap (GenericField c) E))
local notation "Ue" => FinAffineCover.ofAffine (Spec (CommRingCat.of E))
local notation "We" => KProdData.cover A' (Ue) genericCover

/-- The unique map from the extended product to the original product
with the prescribed time and spatial projections. -/
def fromSplit : P ⟶ pullback (j ≫ c) ambientToField :=
  pullback.lift (A'.π₁ ≫ (g) ≫ v) A'.π₂ (by
    rw [Category.assoc, extended_over_base c j v hv E, A'.h₁, A'.h₂])

local notation "p" => fromSplit c j v hv E A'

omit [IsOpenImmersion j] [IsProper c] [SmoothOfRelativeDimension 1 c] [D.IsSeparated]
  [Algebra.IsSeparable (GenericField c) E] [P.IsSeparated] in
theorem fromSplit_base : (p) ≫ productBase (j ≫ c) ambientToField = sP := by
  change (p) ≫ pullback.fst _ _ ≫ j ≫ c = sP
  rw [fromSplit, pullback.lift_fst_assoc, Category.assoc, extended_over_base c j v hv E, A'.h₁]

variable {R' : FinAffineCover P}
  (ν' : Refinement (A'.cover (FinAffineCover.ofAffine _) genericCover) R')
  (σ : Fin R'.m → Fin R.m) (hσ : ∀ l, R'.open_ l ≤ fromSplit c j v hv E A' ⁻¹ᵁ R.open_ (σ l))

local notation "x" => pullThree (fromSplit_base c j v hv E A') R R' σ hσ 4 (Z) (hz)
local notation "u" => deRhamMap (toTargetField c j (FinAffineCover.open_ U i)) 1
  (deRhamSecRes (j ≫ c) le_top 1 ω)

/-- A degree calculation in coherent cohomology after splitting
evaluates the very same hyperplane functional used in the pencil test. -/
theorem hyperplaneValue_of_split (w : cechObj ambientToField genericCover.open_ 3 3)
    (hw : cechDiff ambientToField genericCover.open_ 3 3 w = 0)
    (ht : genericCorner.toLinearMap (w genericCorner.index) = 3) (m : ℕ)
    (he : (3 : ℕ) • (-(x)) = m • ν'.mapH (sX := sP) 4 3
      ((cechFormComplex sP (We) 4).mkH 3 (timeWedge A' (Ue) genericCover
        (-extendForm k L E (u)) w)
        (timeWedge_closed A' (Ue) genericCover (-extendForm k L E (u)) w hw))) :
    hyperplaneValue V t r c hc j a ha hs U R ν ρ i ω b = (m : k) • (u) := by
  rw [hyperplaneValue_eq]
  exact generic_trace_degree c j v hv E (A) A' (fromSplit_base c j v hv E A')
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) U genericCover i genericCorner
    ν ν' σ hσ (Z) (hz) (u) w hw ht m he

end Comparison

end CycleQ2IncidenceCupGlobal
end

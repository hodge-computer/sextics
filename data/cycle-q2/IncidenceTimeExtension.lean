import Proposal.IncidenceGenericTest
import Proposal.IncidenceCupTraceDescent
import Proposal.IncidenceCupTimeWedgeKernel
import HodgeComputer.Constructions.CechDeRham.FiniteTraceResidue

/-!
# Descending the generic trace from an algebraic splitting field

The time differential stays a generator over a separable extension.
On every nonempty time chart, evaluation over the extension is scalar
extension of the same germ in the function field of the proper curve.
This comparison is injective on one-forms before taking the quotient by
exact forms.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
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

#print axioms CycleQ2IncidenceCupGlobal.spans_after_extension
#print axioms CycleQ2IncidenceCupGlobal.extendForm_time
#print axioms CycleQ2IncidenceCupGlobal.extendForm_generic
#print axioms CycleQ2IncidenceCupGlobal.extendForm_injective
#print axioms CycleQ2IncidenceCupGlobal.generic_trace_degree

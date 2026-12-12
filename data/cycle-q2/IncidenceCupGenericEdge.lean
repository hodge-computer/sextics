import Proposal.IncidenceCupGlobal
import Proposal.IncidencePencilLine
import Proposal.IncidenceCurveIntegration
import Proposal.IncidenceTimeFinite
import HodgeComputer.Constructions.CechDeRham.SupportPair
import Proposal.IncidenceCupFunctional

section

/-!
# Chartwise identification of the trace modulo exact differentials

A calculation on the logarithmic test at a single vertex determines
all the generic chart classes. Its scalar belongs to the coefficient
field, so regularity at the missing points passes to the cup. Regularity
on the open comes from the compatible row itself.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceCupRegular

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham
open CycleQ2CurveGenericSections CycleQ2CurveOpenGermComparison
open CycleQ2CurveCupRow
open CycleQ2IncidenceTraceExtension (RegularAt)
open CycleQ2IncidenceBoundaryTrace CycleQ2IncidenceBoundaryGenericFiber
open CycleQ2DoublePoleCech (ResidueSections)
open CycleQ2IncidenceTimeTrace (logClass)
open CycleQ2ProjectiveLineStructure (structureMap)
open CycleQ2MarkedTimeCohomology (timeComplex forgetTime)
open CycleQ2IncidenceBoundaryColumn (edgeClass)
open scoped KaehlerDifferential

variable {k : Type} [Field k] {C D : Scheme.{0}} [IsIntegral C]
  (c : C ⟶ Spec (CommRingCat.of k)) (j : D ⟶ C) [IsOpenImmersion j]
  (U : FinAffineCover D) [∀ i, Nonempty (U.open_ i)] [D.IsSeparated]
  (hD : Nonempty (FinAffineCover D))

local notation "L" => GenericField c

/-- Evaluate a de Rham class on one chart and pass to the function field. -/
def genericChart (i : Fin U.m) : H_dR (j ≫ c) hD 1 →ₗ[k] FormsModExact k L 1 :=
  let u := toTargetField c j (U.open_ i)
  (Submodule.mapQ (exactForms k (Sec (j ≫ c) (U.open_ i)) 1) (exactForms k L 1)
    (deRhamMap u 1) (fun _ h => deRhamMap_mem_exactForms u 1 h)).comp
    ((chartClass U i 1).comp (H_dR_equiv (j ≫ c) hD U 1).symm.toLinearMap)

variable (θ : H_dR (j ≫ c) hD 1) (ω : cechObj (j ≫ c) U.open_ 1 0)
  (hδ : cechDiff (j ≫ c) U.open_ 1 0 ω = 0)
  (hθ : ∀ i, chartClass U i 1 ((H_dR_equiv (j ≫ c) hD U 1).symm θ) =
    (exactForms k (Sec (j ≫ c) (U.open_ i)) 1).mkQ
      (deRhamSecRes (j ≫ c) (le_inter_const U i 0) 1 (ω (fun _ => i))))

include hθ hδ in
theorem genericChart_eq (i l : Fin U.m) :
    genericChart c j U hD l θ = (exactForms k L 1).mkQ (genericVertex c j U ω i) := by
  rw [genericVertex_eq c j U ω hδ i l]
  simp only [genericChart, LinearMap.comp_apply, LinearEquiv.coe_coe, hθ]
  rfl

variable [CharZero k] [C.IsSeparated] [IsProper c] [SmoothOfRelativeDimension 1 c]
  (hstalk : ∀ x : C, ValuationRing (C.presheaf.stalk x))
  (hdim : ∀ W : C.affineOpens, Ring.KrullDimLE 1 Γ(C, W.1))
  (hC : Nonempty (FinAffineCover C))

include hθ hδ hstalk hdim hC in
/-- A constant multiple at one vertex suffices. The equalities on all
charts are equalities in the actual quotient by exact differentials. -/
theorem of_component (i : Fin U.m) (S : Set (deRhamModule k L 1))
    (hne : ∀ ξ ∈ S, ξ ≠ 0)
    (hreg : ∀ ξ ∈ Submodule.span k S, ∀ x, x ∉ j.opensRange → RegularAt c x ξ)
    (h : ∃ ξ ∈ S, ∃ b : k, b ≠ 0 ∧ genericVertex c j U ω i = b • ξ) :
    θ ≠ 0 ∧ ∃ ξ ∈ S, ∃ b : k, b ≠ 0 ∧ (exactForms k L 1).mkQ ξ ≠ 0 ∧
      ∀ l, genericChart c j U hD l θ = b • (exactForms k L 1).mkQ ξ := by
  obtain ⟨ξ, hξ, b, hb, he⟩ := h
  have hn : genericVertex c j U ω i ≠ 0 := by rw [he]; exact smul_ne_zero hb (hne ξ hξ)
  have hs : genericVertex c j U ω i ∈ Submodule.span k S := by
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hξ)
  have hr : ∀ x, RegularAt c x (genericVertex c j U ω i) := by
    intro x
    by_cases hx : x ∈ j.opensRange
    · exact regularAt_of_mem c j U ω hδ i x hx
    · exact hreg _ hs x hx
  have hq := generic_not_exact c hstalk hdim hC _ hn hr
  have hclass := genericChart_eq c j U hD θ ω hδ hθ i
  refine ⟨fun hzero => hq ((hclass i).symm.trans (by rw [hzero, map_zero])), ξ, hξ, b, hb, ?_, ?_⟩
  · intro hz
    apply hq
    rw [he, map_smul, hz, smul_zero]
  · intro l
    rw [hclass l, he, map_smul]

variable {N Y : Scheme.{0}} (p : N ⟶ C) [IsSeparated p]
  {t : Y ⟶ Spec (CommRingCat.of k)} (q : N ⟶ Y) (hq : q ≫ t = p ≫ c)
  (V : FinAffineCover Y) (R : ResidueSections t V)

local notation "sL" => fromGeneric c ≫ c
local notation "sZ" => pullback.snd p (fromGeneric c) ≫ fromGeneric c ≫ c
local notation "P" => structureMap k

variable (π : pullback p (fromGeneric c) ⟶ pullback (fromGeneric c ≫ c) (structureMap k))
  [IsFinite π] (hπ : π ≫ pullback.fst (fromGeneric c ≫ c) (structureMap k) =
    pullback.snd p (fromGeneric c))
  (W : FinAffineCover (pullback p (fromGeneric c))) (σ : Fin W.m → Fin V.m)
  (hσ : ∀ i, W.open_ i ≤ (pullback.fst p (fromGeneric c) ≫ q) ⁻¹ᵁ V.open_ (σ i))

local notation "pr" => π ≫ pullback.fst (sL) (P)
local notation "hsp" => spatial_over c p q hq (fromGeneric c)
local notation "edge" => AddEquiv.symm (forgetTime (sZ) (pr) W.open_ 2) (edgeClass (hsp) W V σ hσ R)
local notation "S" => componentValues c p q hq V R π hπ

include hθ hδ hstalk hdim hC in
/-- It suffices to evaluate the ambient functional on the logarithmic
class of a single pencil for one basis of time differentials. -/
theorem of_log_evaluation (i : Fin U.m)
    (hgen : ∀ z : (timeComplex (sZ) (pr) W.open_ 2).H 1, ∃ d : L, d • (edge) = z)
    (hS : (S).Nonempty) (hne : ∀ ξ ∈ (S), ξ ≠ 0)
    (hreg : ∀ ξ ∈ Submodule.span k (S), ∀ x, x ∉ j.opensRange → RegularAt c x ξ)
    (e : Module.Basis (Fin 1) L Ω[L⁄k])
    (h : letI := genericSeparated c p
         ∀ d : L, d • (edge) = logClass (sL) (fromGeneric_base c) π (generic_over c p π hπ) e W →
          ∃ b : k, b ≠ 0 ∧ d • genericVertex c j U ω i = b •
            (⟨ExteriorAlgebra.ι L (e 0), by simp⟩ : deRhamModule k L 1)) :
    θ ≠ 0 ∧ ∃ ξ ∈ (S), ∃ b : k, b ≠ 0 ∧ (exactForms k L 1).mkQ ξ ≠ 0 ∧
      ∀ l, genericChart c j U hD l θ = b • (exactForms k L 1).mkQ ξ :=
  of_component c j U hD θ ω hδ hθ hstalk hdim hC i (S) hne hreg
    (comparison_in_basis c p q hq V R π hπ W σ hσ hgen hS e _ h)

end CycleQ2IncidenceCupRegular
end

#print axioms CycleQ2IncidenceCupRegular.of_log_evaluation

end

section

/-!
## Moving the pencil comparison between covers

Both the logarithmic class and the double-pole edge commute with refinement.
The maps are linear over the time field, so changing charts preserves the
same scalar in a comparison of the two classes.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceSupported

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2DoublePoleCech (ResidueSections)
open CycleQ2IncidenceBoundaryColumn (edgeClass edgeClass_refine)
open CycleQ2IncidenceTimeFinite (timeRefinement)
open CycleQ2IncidenceTimeTrace (logClass logRow logRow_closed)
open CycleQ2IncidenceBoundaryProjection (affineCover)
open CycleQ2MarkedTimeCohomology (timeComplex forgetTime)
open CycleQ2ProjectiveLineStructure (structureMap)
open CycleQ2AffineResidueEvaluation (specBase)
open scoped KaehlerDifferential

variable {K : Type} [Field K] {X Y : Scheme.{0}} [X.IsSeparated]
  {s : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}

private theorem compare_inter (A P C : FinAffineCover X) (r : Refinement (A.interCover P) C)
    (a : Refinement A C) (b : Refinement P C) (z : H_cech s P 2 1) :
    let i : Refinement A (A.interCover P) := ⟨A.interCoverLeft P, A.interCoverLeft_le P⟩
    let j : Refinement P (A.interCover P) := ⟨A.interCoverRight P, A.interCoverRight_le P⟩
    a.mapH 2 1 ((i.formEquiv s 2 1).symm (j.formEquiv s 2 1 z)) = b.mapH 2 1 z := by
  intro i j
  rw [Refinement.mapH_eq s a 2 (r.comp i) 1, Refinement.mapH_eq s b 2 (r.comp j) 1,
    Refinement.mapH_comp, Refinement.mapH_comp, LinearMap.comp_apply, LinearMap.comp_apply]
  exact congrArg (r.mapH 2 1) ((i.formEquiv s 2 1).apply_symm_apply _)

variable {L : Type} [Field L] [Algebra K L]
    (sL : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K)) (hL : sL = specBase K L)
    (π : X ⟶ pullback sL (structureMap K)) [IsFinite π]
    (hπ : π ≫ pullback.fst sL (structureMap K) ≫ sL = s)
    (e : Module.Basis (Fin 1) L Ω[L⁄K])

local notation "l" => π ≫ pullback.fst sL (structureMap K)

/-- Transport of the pencil class through the time-linear refinement equivalence. -/
theorem timeRefinement_logClass {A W : FinAffineCover X} (ρ : Refinement W A) :
    timeRefinement s (l) 2 ρ (logClass sL hL π hπ e W) = logClass sL hL π hπ e A := by
  let P := affineCover sL π
  let B := W.interCover P
  let D := A.interCover P
  let C := B.interCover D
  let b : Refinement B C := ⟨B.interCoverLeft D, B.interCoverLeft_le D⟩
  let d : Refinement D C := ⟨B.interCoverRight D, B.interCoverRight_le D⟩
  let a := d.comp (show Refinement A D from ⟨A.interCoverLeft P, A.interCoverLeft_le P⟩)
  let p := d.comp (show Refinement P D from ⟨A.interCoverRight P, A.interCoverRight_le P⟩)
  let z := (cechFormComplex s P 2).mkH 1 (logRow sL hL π hπ e) (logRow_closed sL hL π hπ e)
  apply (timeRefinement s (l) 2 a).injective
  apply (forgetTime s (l) C.open_ 2).injective
  have h := compare_inter W P C b (a.comp ρ) p z
  dsimp only at h
  rw [Refinement.mapH_comp, LinearMap.comp_apply] at h
  exact h.trans (compare_inter A P C d a p z).symm

variable {q : X ⟶ Y} (hq : q ≫ sY = s)
  (W V : FinAffineCover X) (G : FinAffineCover Y)
  (ρ : Fin W.m → Fin G.m) (hρ : ∀ i, W.open_ i ≤ q ⁻¹ᵁ G.open_ (ρ i))
  (σ : Fin V.m → Fin G.m) (hσ : ∀ i, V.open_ i ≤ q ⁻¹ᵁ G.open_ (σ i))
  (R : ResidueSections sY G)

omit [Algebra K L] [IsFinite π] in
private theorem refine_edge {A : FinAffineCover X} (a : Refinement W A)
    (τ : Fin A.m → Fin G.m) (hτ : ∀ i, A.open_ i ≤ q ⁻¹ᵁ G.open_ (τ i))
    (h : ρ ∘ a.index = τ) :
    timeRefinement s (l) 2 a ((forgetTime s (l) W.open_ 2).symm (edgeClass hq W G ρ hρ R)) =
      (forgetTime s (l) A.open_ 2).symm (edgeClass hq A G τ hτ R) :=
  congrArg (forgetTime s (l) A.open_ 2).symm (edgeClass_refine hq W G ρ hρ R a τ hτ h)

/-- A proportionality on one cover determines the same identity on any other cover
subordinate to the same spatial morphism. -/
theorem edgeClass_log_multiple (d : L)
    (hd : d • (forgetTime s (l) W.open_ 2).symm (edgeClass hq W G ρ hρ R) =
      logClass sL hL π hπ e W) :
    d • (forgetTime s (l) V.open_ 2).symm (edgeClass hq V G σ hσ R) =
      logClass sL hL π hπ e V := by
  let A := W.append V
  let τ : Fin A.m → Fin G.m := Fin.append ρ σ
  have hτ (i : Fin A.m) : A.open_ i ≤ q ⁻¹ᵁ G.open_ (τ i) := by
    change Fin.append W.open_ V.open_ i ≤ q ⁻¹ᵁ G.open_ (Fin.append ρ σ i)
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left, Fin.append_left]
      exact hρ j
    · rw [Fin.append_right, Fin.append_right]
      exact hσ j
  let a : Refinement A W :=
    ⟨Fin.castAdd V.m, fun i => (Fin.append_left W.open_ V.open_ i).ge⟩
  let b : Refinement A V :=
    ⟨Fin.natAdd W.m, fun i => (Fin.append_right W.open_ V.open_ i).ge⟩
  have hA : d • (forgetTime s (l) A.open_ 2).symm (edgeClass hq A G τ hτ R) =
      logClass sL hL π hπ e A := by
    apply (timeRefinement s (l) 2 a).injective
    rw [map_smul, timeRefinement_logClass, refine_edge sL π hq A G τ hτ R a ρ hρ
      (funext (Fin.append_left ρ σ))]
    exact hd
  have hv := congrArg (timeRefinement s (l) 2 b) hA
  rw [map_smul, timeRefinement_logClass, refine_edge sL π hq A G τ hτ R b σ hσ
    (funext (Fin.append_right ρ σ))] at hv
  exact hv

end CycleQ2IncidenceSupported
end

#print axioms CycleQ2IncidenceSupported.edgeClass_log_multiple

end

section

/-!
## The restricted first column on the generic pencil

Restriction to the surface followed by base change to the time field
agrees with the direct coherent pullback along the composite spatial map.
The logarithmic comparison therefore carries over with its original scalar.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidenceSupported

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2DoublePoleCech (ResidueSections)
open CycleQ2MarkedFilteredPullback (pullRow)
open CycleQ2IncidenceBoundaryColumn (edgeClass edge_composite edge_closed)
open CycleQ2MarkedTimeCohomology (timeComplex forgetTime)
open CycleQ2IncidenceTimeTrace (logClass)
open CycleQ2ProjectiveLineStructure (structureMap)
open CycleQ2AffineResidueEvaluation (specBase)
open scoped KaehlerDifferential

variable {K : Type} [Field K] {Y P Z T : Scheme.{0}}
  {sY : Y ⟶ Spec (CommRingCat.of K)} {sP : P ⟶ Spec (CommRingCat.of K)}
  {sZ : Z ⟶ Spec (CommRingCat.of K)} {g : Z ⟶ P} [IsClosedImmersion g]
  (hg : g ≫ sP = sZ) (U : FinAffineCover P)
  {B : Type} [CommRing B] (t : Z ⟶ Spec (CommRingCat.of B))
  (f : T ⟶ Z) (L : Type) [Field L] [Algebra B L]

section Cochains

variable (l : T ⟶ Spec (CommRingCat.of L))
  (cart : IsPullback f l t (Spec.map (CommRingCat.ofHom (algebraMap B L))))

private theorem class_eq {m : ℕ} (s : T ⟶ Spec (CommRingCat.of K)) (W : Fin m → T.Opens)
    {x y : cechObj s W 2 1} (hx : cechDiff s W 2 1 x = 0) (hy : cechDiff s W 2 1 y = 0)
    (h : x = y) :
    (cechCohomComplex s W 2).mkH 1 x hx = (cechCohomComplex s W 2).mkH 1 y hy := by
  subst x
  rfl

local notation "hfg" => Eq.trans (Category.assoc f g sP) (congrArg (fun a => f ≫ a) hg)

/-- On arbitrary two-form edges the generic restriction is represented by the
direct pullback along the composite. -/
theorem forget_genericEdgeClass (y : cechObj sP U.open_ 2 1)
    (hy : cechDiff sP U.open_ 2 1 y = 0) :
    forgetTime (f ≫ sZ) l (fun i => f ⁻¹ᵁ inverseOpens g U i) 2
      (genericEdgeClass hg U t f L l cart (restrictedEdge hg U y hy)) =
    (cechCohomComplex (f ≫ sZ) (inverseOpens (f ≫ g) U) 2).mkH 1
      (cechPullback (hfg) (V := inverseOpens (f ≫ g) U) (W := U.open_) (fun _ => le_rfl) 2 1 y)
      (pull_one_closed (hfg) U 2 y hy) := by
  let A := U.pullbackOfAffine g (fun i => (U.isAffine i).preimage g)
  have hx := pull_one_closed (g := f) (sZ := f ≫ sZ) rfl A 2 _ (pull_one_closed hg U 2 y hy)
  refine class_eq (f ≫ sZ) (inverseOpens (f ≫ g) U) hx (pull_one_closed (hfg) U 2 y hy) ?_
  funext α
  change ((deRhamMap (secPullback (f := f) (sX := f ≫ sZ) rfl _) 2).comp
    (deRhamMap (secPullback hg _) 2)) (y α) = deRhamMap (secPullback (hfg) _) 2 (y α)
  rw [← deRhamMap_comp]
  refine congrArg (fun φ => deRhamMap φ 2 (y α)) ?_
  ext a
  change (g.appLE _ _ _ ≫ f.appLE _ _ _).hom a = ((f ≫ g).appLE _ _ _).hom a
  have hs {A : P.Opens} {B : Z.Opens} {C : T.Opens}
      (i : B ≤ g ⁻¹ᵁ A) (j : C ≤ f ⁻¹ᵁ B) (k : C ≤ (f ≫ g) ⁻¹ᵁ A) :
      g.appLE A B i ≫ f.appLE B C j = (f ≫ g).appLE A C k := by
    rw [Scheme.Hom.appLE, Category.assoc, Scheme.Hom.map_appLE, Scheme.Hom.appLE,
      ← Category.assoc, ← Scheme.Hom.comp_app]
    rfl
  exact congrArg (fun m => CommRingCat.Hom.hom m a) (hs _ _ _)

/-- Pulling the restricted edge to the generic point gives the spatial edge
on the induced cover with its natural time scalars. -/
theorem genericEdgeClass_eq_edgeClass (hU : ∀ i, IsAffineOpen ((f ≫ g) ⁻¹ᵁ U.open_ i))
    {q : P ⟶ Y} (hq : q ≫ sY = sP) (V : FinAffineCover Y)
    (σ : Fin U.m → Fin V.m) (hσ : ∀ i, U.open_ i ≤ q ⁻¹ᵁ V.open_ (σ i))
    (R : ResidueSections sY V) :
    genericEdgeClass hg U t f L l cart (restrictedEdge hg U (pullRow hq U V σ hσ 2 1 R.edges)
      (edge_closed hq U V σ hσ R)) =
    (forgetTime (f ≫ sZ) l (inverseOpens (f ≫ g) U) 2).symm
      (edgeClass (q := (f ≫ g) ≫ q) (by rw [Category.assoc, hq, (hfg)]) (U.pullbackOfAffine
        (f ≫ g) hU) V σ (fun i _ hx => hσ i hx) R) := by
  apply (forgetTime (f ≫ sZ) l (inverseOpens (f ≫ g) U) 2).eq_symm_apply.mpr
  refine (forget_genericEdgeClass hg U t f L l cart _ (edge_closed hq U V σ hσ R)).trans ?_
  exact class_eq (f ≫ sZ) (inverseOpens (f ≫ g) U)
    (pull_one_closed (hfg) U 2 _ (edge_closed hq U V σ hσ R))
    (edge_closed (q := (f ≫ g) ≫ q) (by rw [Category.assoc, hq, (hfg)]) (U.pullbackOfAffine
      (f ≫ g) hU) V σ (fun i _ hx => hσ i hx) R)
    (edge_composite hq U V σ hσ R (hfg) hU)

end Cochains

variable [T.IsSeparated] [Algebra K L]
    (sL : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K)) (hL : sL = specBase K L)
    (π : T ⟶ pullback sL (structureMap K)) [IsFinite π]
    (hπ : π ≫ pullback.fst sL (structureMap K) ≫ sL = f ≫ sZ)

local notation "l" => π ≫ pullback.fst sL (structureMap K)

/-- The scalar relating the first edge to the logarithmic pencil class is
unchanged by the choice of cover, or by expressing the edge as a restriction
from the ambient product. -/
theorem genericEdgeClass_log_multiple
    (cart : IsPullback f (l) t (Spec.map (CommRingCat.ofHom (algebraMap B L))))
    (hU : ∀ i, IsAffineOpen ((f ≫ g) ⁻¹ᵁ U.open_ i))
    {q : P ⟶ Y} (hq : q ≫ sY = sP) (V : FinAffineCover Y)
    (σ : Fin U.m → Fin V.m) (hσ : ∀ i, U.open_ i ≤ q ⁻¹ᵁ V.open_ (σ i))
    (R : ResidueSections sY V)
    (s' : T ⟶ Spec (CommRingCat.of K)) (q' : T ⟶ Y)
    (hsp : f ≫ g ≫ q = q') (hes : f ≫ sZ = s') (hq' : q' ≫ sY = s')
    (W : FinAffineCover T) (ρ : Fin W.m → Fin V.m)
    (hρ : ∀ i, W.open_ i ≤ q' ⁻¹ᵁ V.open_ (ρ i))
    (e : Module.Basis (Fin 1) L Ω[L⁄K]) (d : L)
    (hd : d • (forgetTime s' (l) W.open_ 2).symm (edgeClass hq' W V ρ hρ R) =
      logClass sL hL π (hπ.trans hes) e W) :
    d • genericEdgeClass hg U t f L (l) cart
      (restrictedEdge hg U (pullRow hq U V σ hσ 2 1 R.edges) (edge_closed hq U V σ hσ R)) =
    logClass sL hL π hπ e (U.pullbackOfAffine (f ≫ g) hU) := by
  subst s'
  rw [← Category.assoc] at hsp
  subst q'
  rw [genericEdgeClass_eq_edgeClass hg U t f L (l) cart hU hq V σ hσ R]
  exact edgeClass_log_multiple sL hL π hπ e hq' W (U.pullbackOfAffine (f ≫ g) hU) V ρ hρ σ
    (fun i _ hx => hσ i hx) R d hd

end CycleQ2IncidenceSupported
end

#print axioms CycleQ2IncidenceSupported.genericEdgeClass_log_multiple

end

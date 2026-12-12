import Proposal.IncidencePointTimeDegree
import Proposal.IncidencePointTraceGenerator

/-!
# Point classes with the time differential first

The local residue of the coordinate connecting cocycle is the negative
of the chosen symbol. We keep this sign when comparing an absolute cup
with the spatial classes of a finite set of points.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2IncidenceSupported.Triple.Labels (prefixForm prefixForm_differential)
open CycleQ2IncidenceSupported.TimeKernel
open CycleQ2RelativeRowSpecialization (changeForms changeForms_res)
open scoped KaehlerDifferential

namespace CycleQ2IncidencePointSupport

variable {k E : Type} [Field k] [Field E] [Algebra k E]
    {X : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of E)) (τ : E)
    (hτ : ∀ ω : Ω[E⁄k], ∃ z : E, z • KaehlerDifferential.D k E τ = ω)
    {m : ℕ} (U : Fin m → X.Opens)

local notation "r" => s ≫ Spec.map (CommRingCat.ofHom (algebraMap k E))
local notation "C" => changeRow k s
local notation "dτ" => timeForm k s τ ⊤

/-- Wedge a spatial cochain with the time form, using any lift to
absolute three-forms. -/
def timeRow (K : Type) [Field K] [Algebra K E] {q : ℕ} (x : cechObj s U 3 q) :
    cechObj (s ≫ Spec.map (CommRingCat.ofHom (algebraMap K E))) U 4 q :=
  prefixForm (timeForm K s τ ⊤) (fun _ => le_top) ((changeRow_surjective K s U 3 q x).choose)

include hτ in
theorem timeRow_change {q : ℕ} (v : cechObj (r) U 3 q) :
    timeRow s τ U k ((C) U 3 q v) = prefixForm (dτ) (fun _ => le_top) v := by
  let h := changeRow_surjective k s U 3 q ((C) U 3 q v)
  funext α
  change prefixForm (dτ) (fun _ => le_top) h.choose α = _
  unfold prefixForm
  rw [timeForm_res, ← sub_eq_zero, ← map_sub]
  apply wedge_changeForms_zero k s τ hτ
  rw [map_sub]
  exact sub_eq_zero.mpr (congrFun h.choose_spec α)

include hτ in
theorem timeRow_differential {q : ℕ} (x : cechObj s U 3 q) :
    cechDiff (r) U 4 q (timeRow s τ U k x) = timeRow s τ U k (cechDiff s U 3 q x) := by
  obtain ⟨v, rfl⟩ := changeRow_surjective k s U 3 q x
  rw [changeRow_differential, timeRow_change s τ hτ, timeRow_change s τ hτ,
    prefixForm_differential]

include hτ in
theorem timeRow_zero (q : ℕ) : timeRow s τ U k (q := q) 0 = 0 := by
  have h := timeRow_change s τ hτ U (0 : cechObj (r) U 3 q)
  rw [map_zero] at h
  refine h.trans ?_
  funext α
  exact map_zero _

include hτ in
theorem timeRow_res {q : ℕ} (x : cechObj s U 3 q)
    (α : Fin (q + 1) → Fin m) {P : X.Opens} (h : P ≤ opensInter U α)
    (v : deRhamSec (r) P 3)
    (hv : changeForms (algebraMap k E) s P 3 v = deRhamSecRes s h 3 (x α)) :
    deRhamSecRes (r) h 4 (timeRow s τ U k x α) =
      deRhamWedge k _ 1 3 (timeForm k s τ P) v := by
  obtain ⟨w, rfl⟩ := changeRow_surjective k s U 3 q x
  rw [timeRow_change s τ hτ]
  unfold prefixForm
  refine (deRhamMap_wedge (secRes (r) h) 1 3 _ _).trans ?_
  rw [deRhamSecRes_comp_apply, timeForm_res, ← sub_eq_zero, ← map_sub]
  apply wedge_changeForms_zero k s τ hτ
  rw [map_sub, hv]
  exact sub_eq_zero.mpr (changeForms_res (algebraMap k E) s h 3 (w α))

variable {B : Charts X}

include hτ in
theorem timeRow_restrict (x : cechObj s B.U.open_ 3 3) :
    timeRow s τ B.V k (B.restrict x) = B.restrict (timeRow s τ B.U.open_ k x) := by
  obtain ⟨v, hv⟩ := changeRow_surjective k s B.V 3 3 (B.restrict x)
  rw [← hv, timeRow_change s τ hτ]
  funext α
  unfold prefixForm
  rw [timeForm_res]
  have h : opensInter B.V α ≤ opensInter B.U.open_ (B.r ∘ α) :=
    le_iInf fun i => (opensInter_le B.V α i).trans (B.le _)
  exact (timeRow_res s τ hτ _ x (B.r ∘ α) h (v α) (congrFun hv α)).symm

/-- The primitive on the complementary opens is transported together
with the ambient cochain. -/
def Cocycle.timeLift (z : Cocycle s B 3)
    (hτ : ∀ ω : Ω[E⁄k], ∃ a : E, a • KaehlerDifferential.D k E τ = ω) :
    Cocycle (r) B 4 where
  w := timeRow s τ B.U.open_ k z.w
  v := timeRow s τ B.V k z.v
  hw := by rw [timeRow_differential s τ hτ, z.hw, timeRow_zero s τ hτ]
  hv := by rw [timeRow_differential s τ hτ, z.hv, timeRow_restrict s τ hτ]

private def timeSec (K : Type) [Field K] [Algebra K E] {O : X.Opens} (z : deRhamSec s O 3) :
    deRhamSec (s ≫ Spec.map (CommRingCat.ofHom (algebraMap K E))) O 4 :=
  deRhamWedge K _ 1 3 (timeForm K s τ O) (changeForms_surjective K s O 3 z).choose

include hτ in
private theorem timeSec_change (O : X.Opens) (v : deRhamSec (r) O 3) :
    timeSec s τ k (changeForms (algebraMap k E) s O 3 v) =
      deRhamWedge k _ 1 3 (timeForm k s τ O) v := by
  unfold timeSec
  rw [← sub_eq_zero, ← map_sub]
  apply wedge_changeForms_zero k s τ hτ
  rw [map_sub]
  exact sub_eq_zero.mpr (changeForms_surjective k s O 3 (changeForms (algebraMap k E) s O 3 v)).choose_spec

include hτ in
private theorem timeSec_sub {O : X.Opens} (x y : deRhamSec s O 3) :
    timeSec s τ k (x - y) = timeSec s τ k x - timeSec s τ k y := by
  obtain ⟨u, rfl⟩ := changeForms_surjective k s O 3 x
  obtain ⟨v, rfl⟩ := changeForms_surjective k s O 3 y
  rw [← map_sub, timeSec_change s τ hτ, timeSec_change s τ hτ, timeSec_change s τ hτ, map_sub]

include hτ in
private theorem timeRow_eval {q : ℕ} (x : cechObj s U 3 q) (α : Fin (q + 1) → Fin m) :
    timeRow s τ U k x α = timeSec s τ k (x α) := by
  obtain ⟨u, rfl⟩ := changeRow_surjective k s U 3 q x
  rw [timeRow_change s τ hτ]
  unfold prefixForm
  rw [timeForm_res]
  exact (timeSec_change s τ hτ _ (u α)).symm

include hτ in
private theorem timeRow_value {O : X.Opens} {q : ℕ}
    (x : cechObj s U 3 q) (α : Fin (q + 1) → Label U O) :
    value (timeRow s τ U k x) α = timeSec s τ k (value x α) := by
  let h : O ≤ opensInter U (Subtype.val ∘ α) := le_iInf fun i => (α i).property
  exact timeRow_res s τ hτ U x _ h _ (changeForms_surjective k s O 3 (value x α)).choose_spec

include hτ in
/-- Inserting time commutes with the residue in every ambient chart. -/
theorem timeLift_residue (z : Cocycle s B 3) (i : Fin B.U.m) :
    B.residue (z.timeLift s τ hτ).w (z.timeLift s τ hτ).v i =
      timeRow s τ (B.pieces (B.U.open_ i)) k (B.residue z.w z.v i) := by
  funext α
  rw [timeRow_eval s τ hτ]
  unfold Cocycle.timeLift Charts.residue
  simp only [timeRow_value s τ hτ, timeSec_sub s τ hτ]

open CycleQ2IncidenceSupported.Triple (Labels)
open CycleQ2IncidencePointTrace (changeForms_theta)
open CycleQ2MarkedRelativeResidue.OverRing (relative)

private theorem change_smul (O : X.Opens) (c : Sec s O) (v : deRhamSec (r) O 3) :
    changeForms (algebraMap k E) s O 3 ((show Sec (r) O from c) • v) =
      c • changeForms (algebraMap k E) s O 3 v := by
  let : Algebra k (Sec s O) := Sec.algebra (r) O
  let : IsScalarTower k E (Sec s O) := IsScalarTower.of_algebraMap_eq'
    (CycleQ2RelativeCoefficientQuotient.section_scalars (algebraMap k E) s O)
  exact (relative k E 3 (A := Sec s O)).map_smul c v

variable {O : X.Opens} {hU : ∀ i, U i ≤ O} {t : Fin 3 → Sec s O} (ρ : Labels hU t)

/-- The unit data and the labels of a logarithmic symbol are unchanged
when it is read over the ground field. -/
def overGround (K : Type) [Field K] [Algebra K E] :
    Labels (sX := s ≫ Spec.map (CommRingCat.ofHom (algebraMap K E))) hU t where
  index := ρ.index
  unit := ρ.unit
  eq := ρ.eq

include hτ in
theorem timeRow_symbol (w : Sec s O) :
    timeRow s τ U k (ρ.symbol w) =
      prefixForm (timeForm k s τ O) hU ((overGround s U ρ k).symbol w) := by
  have h : changeRow k s U 3 2 ((overGround s U ρ k).symbol w) = ρ.symbol w := by
    funext α
    let c := secRes s (CycleQ2IncidenceSupported.Triple.Labels.inter_le hU α) w
    let v := regularImmersionTheta (A := Sec (r) _) (K := k) (ρ.units α)
    exact (change_smul (k := k) s _ c v).trans (congrArg (c • ·)
      (changeForms_theta (algebraMap k E) s _ (ρ.units α)))
  rw [← h, timeRow_change s τ hτ]
  funext α
  unfold prefixForm
  rw [timeForm_res, timeForm_res]

include hτ in
theorem timeRow_neg {q : ℕ} (z : cechObj s U 3 q) :
    timeRow s τ U k (-z) = -timeRow s τ U k z := by
  obtain ⟨v, rfl⟩ := changeRow_surjective k s U 3 q z
  rw [← map_neg, timeRow_change s τ hτ, timeRow_change s τ hτ]
  funext α
  exact map_neg _ _

section Coordinate

variable (W : Fin 4 → X.Opens) (ha : ∀ i, IsAffineOpen (W i)) (hc : ⨆ i, W i = ⊤)
  (z : cechObj s (coordinatePieces W) 3 2) (hz : cechDiff s (coordinatePieces W) 3 2 z = 0)

local notation "A" => coordinateCharts W ha hc

/-- Connecting class with the zero primitive on the three other opens. -/
def coordinateClass : Cocycle s (A) 3 where
  w := Coordinate.ambient z
  hw := Coordinate.ambient_closed z hz
  v := 0
  hv := (map_zero _).trans (Coordinate.restrict_zero z hz ha hc).symm

include hτ in
theorem time_coordinate_residue :
    let y := (coordinateClass s W ha hc z hz).timeLift s τ hτ
    (A).residue y.w y.v (0 : Fin 4) = -timeRow s τ (coordinatePieces W) k z := by
  dsimp only
  rw [timeLift_residue]
  exact (congrArg (timeRow s τ (coordinatePieces W) k)
    (Coordinate.residue_zero z hz ha hc)).trans (timeRow_neg s τ hτ _ z)

end Coordinate

section Cohomology

variable (T : FinAffineCover X)
local notation "S" => cechFormComplex s T 3
local notation "A" => cechFormComplex (r) T 4

include hτ in
private theorem timeRow_add {q : ℕ} (x y : cechObj s U 3 q) :
    timeRow s τ U k (x + y) = timeRow s τ U k x + timeRow s τ U k y := by
  obtain ⟨u, rfl⟩ := changeRow_surjective k s U 3 q x
  obtain ⟨v, rfl⟩ := changeRow_surjective k s U 3 q y
  rw [← map_add, timeRow_change s τ hτ, timeRow_change s τ hτ, timeRow_change s τ hτ]
  funext α
  exact map_add _ _ _

include hτ in
theorem timeRow_closed {q : ℕ} (x : cechObj s U 3 q) (hx : cechDiff s U 3 q x = 0) :
    cechDiff (r) U 4 q (timeRow s τ U k x) = 0 := by
  rw [timeRow_differential s τ hτ, hx, timeRow_zero s τ hτ]

include hτ in
private def timeCycles : (S).cycles 3 →+ (A).cycles 3 where
  toFun x := ⟨timeRow s τ T.open_ k x.val, timeRow_closed s τ hτ _ _ x.property⟩
  map_zero' := Subtype.ext (timeRow_zero s τ hτ _ _)
  map_add' x y := Subtype.ext (timeRow_add s τ hτ _ x.val y.val)

include hτ in
/-- On coherent cohomology the time wedge is additive across the change of fields. -/
def timeClass : H_cech s T 3 3 →+ H_cech (r) T 4 3 :=
  QuotientAddGroup.map _ _ (timeCycles s τ hτ T) (by
    intro z hz
    obtain ⟨b, hb⟩ := ((S).mem_boundaries_succ_iff 2 z.val).mp hz
    apply ((A).mem_boundaries_succ_iff 2 _).mpr
    exact ⟨timeRow s τ T.open_ k (q := 2) b, (timeRow_differential s τ hτ _ _).trans
      (congrArg (timeRow s τ T.open_ k (q := 3)) hb)⟩)

include hτ in
theorem timeRow_refinement {T' : FinAffineCover X} (ρ : Refinement T T') {q : ℕ}
    (x : cechObj s T.open_ 3 q) :
    timeRow s τ T'.open_ k (ρ.cochainMap 3 q x) =
      ρ.cochainMap 4 q (timeRow s τ T.open_ k x) := by
  obtain ⟨v, hv⟩ := changeRow_surjective k s T'.open_ 3 q (ρ.cochainMap 3 q x)
  rw [← hv, timeRow_change s τ hτ]
  funext α
  unfold prefixForm
  rw [timeForm_res]
  exact (timeRow_res s τ hτ _ x (ρ.index ∘ α) (ρ.inter_le α) (v α) (congrFun hv α)).symm

include hτ in
theorem timeClass_refinement {T' : FinAffineCover X} (ρ : Refinement T T')
    (x : H_cech s T 3 3) :
    timeClass s τ hτ T' (ρ.mapH (sX := s) 3 3 x) =
      ρ.mapH (sX := (r)) 4 3 (timeClass s τ hτ T x) := by
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    apply congrArg (Submodule.mkQ ((cechFormComplex (r) T' 4).boundariesInCycles 3))
    exact Subtype.ext (timeRow_refinement s τ hτ T ρ (q := 3) x.val)

include hτ in
theorem timeClass_change (w : cechObj (r) T.open_ 3 3)
    (hw : cechDiff s T.open_ 3 3 ((C) T.open_ 3 3 w) = 0)
    (hw' : cechDiff (r) T.open_ 4 3 (prefixForm (dτ) (fun _ => le_top) w) = 0) :
    timeClass s τ hτ T ((S).mkH 3 _ hw) =
      (A).mkH 3 (prefixForm (dτ) (fun _ => le_top) w) hw' := by
  apply congrArg (Submodule.mkQ ((A).boundariesInCycles 3))
  exact Subtype.ext (timeRow_change s τ hτ T.open_ w)

variable [X.IsSeparated]

include hτ in
/-- The equality is tested on the punctured charts for the absolute
four-form. Only the point classes are initially defined over the spatial
field. The minus sign is the sign of the connecting cocycle. -/
theorem timeClass_of_residues {ι : Type} (J : Finset ι)
    (hs : B.Separating) {D : ι → Charts X} (σ : ∀ i, PairRefinement (D i) B)
    (y : ∀ i, Cocycle s (D i) 3) (z : Cocycle (r) B 4)
    (h : ∀ j, -B.residueMap (r) 4 j z.supported =
      ∑ i ∈ J, (B.localComplex (r) 4 j).mkH 2
        ((σ i).localize ((y i).timeLift s τ hτ) j)
        ((σ i).localize_closed ((y i).timeLift s τ hτ) j)) :
    -z.ambientClass = timeClass s τ hτ B.U
      (∑ i ∈ J, (σ i).ambient.mapH (sX := s) 3 3 (y i).ambientClass) := by
  have e := B.eq_sum_of_residueMap (r) 4 hs J (-z.supported)
    (fun i => ((σ i).transport ((y i).timeLift s τ hτ)).supported) (by
      intro j
      rw [map_neg, h]
      exact Finset.sum_congr rfl fun i _ =>
        ((σ i).residueMap_transport ((y i).timeLift s τ hτ) j).symm)
  let π := (KComplex.fibProj (CycleQ2IncidencePointRefinement.formComplexMap
    (r) B.U.open_ B.V B.r B.le 4)).mapH 3
  have he := congrArg π e
  rw [map_neg, map_sum] at he
  refine he.trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (timeClass_refinement s τ hτ _ (σ i).ambient (y i).ambientClass).symm

include hτ in
/-- Compare an absolute cocycle to the time wedge on a common refinement,
without first assuming that this cocycle has a spatial lift. -/
theorem degree_of_time_residues {ι : Type} (J : Finset ι)
    (hs : B.Separating) {D : ι → Charts X} (σ : ∀ i, PairRefinement (D i) B)
    (y : ∀ i, Cocycle s (D i) 3) (z : Cocycle (r) B 4)
    (h : ∀ j, -B.residueMap (r) 4 j z.supported =
      ∑ i ∈ J, (B.localComplex (r) 4 j).mkH 2
        ((σ i).localize ((y i).timeLift s τ hτ) j)
        ((σ i).localize_closed ((y i).timeLift s τ hτ) j))
    (F : H_cech s B.U 3 3 →ₗ[E] E) (hF : Function.Injective F)
    (hy : ∀ i ∈ J, F ((σ i).ambient.mapH (sX := s) 3 3 (y i).ambientClass) = 1)
    (ρ : Refinement T B.U) (w : cechObj (r) T.open_ 3 3)
    (hw : cechDiff s T.open_ 3 3 ((C) T.open_ 3 3 w) = 0)
    (ht : F (ρ.mapH (sX := s) 3 3 ((S).mkH 3 _ hw)) = 3)
    (hw' : cechDiff (r) T.open_ 4 3 (prefixForm (dτ) (fun _ => le_top) w) = 0) :
    (3 : ℕ) • (-z.ambientClass) = J.card • ρ.mapH (sX := (r)) 4 3
      ((A).mkH 3 (prefixForm (dτ) (fun _ => le_top) w) hw') := by
  rw [timeClass_of_residues s τ hτ J hs σ y z h, ← timeClass_change s τ hτ T w hw,
    ← timeClass_refinement s τ hτ, ← map_nsmul, ← map_nsmul]
  apply congrArg (timeClass s τ hτ B.U)
  apply hF
  rw [map_nsmul, map_sum, Finset.sum_congr rfl hy, map_nsmul, ht, Finset.sum_const,
    smul_comm, nsmul_eq_mul (3 : ℕ), Nat.cast_ofNat, mul_one]

end Cohomology

end CycleQ2IncidencePointSupport
end

#print axioms CycleQ2IncidencePointSupport.timeRow_symbol
#print axioms CycleQ2IncidencePointSupport.timeLift_residue
#print axioms CycleQ2IncidencePointSupport.time_coordinate_residue
#print axioms CycleQ2IncidencePointSupport.degree_of_time_residues

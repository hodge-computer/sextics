import Proposal.IncidencePointSupport
import Proposal.IncidenceCupHyperplaneSymbol

section

/-!
# Computing the local supported class on the three principal opens

The complement in each chart is covered by the three distinguished opens
of that chart. All their ambient labels agree, so the inserted ambient
term in the residue vanishes. Thus it suffices to compare the actual
complementary primitive on those three opens.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham
open CycleQ2IncidencePointRefinement

namespace CycleQ2IncidencePointSupport.Charts

variable {K : Type} [Field K] {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of K)}
  {p m : ℕ} (A : Charts X)
  (w : cechObj sX A.U.open_ p 3) (v : cechObj sX A.V p 2)
  (hw : cechDiff sX A.U.open_ p 3 w = 0) (hv : cechDiff sX A.V p 2 v = A.restrict w)
  (i : Fin A.U.m) (ρ : Fin m → Fin A.n) (hρ : ∀ a, A.r (ρ a) = i)

include hρ in
theorem selected_le (a : Fin m) : (A.V ∘ ρ) a ≤ A.pieces (A.U.open_ i) (ρ a) :=
  le_inf ((A.le _).trans (le_of_eq (congrArg A.U.open_ (hρ a)))) le_rfl

include hw in
theorem residue_select :
    cochainMap sX (A.pieces (A.U.open_ i)) (A.V ∘ ρ) ρ (A.selected_le i ρ hρ) p 2
      (A.residue w v i) =
    cochainMap sX A.V (A.V ∘ ρ) ρ (fun _ ↦ le_rfl) p 2 v := by
  funext α
  let β := ρ ∘ α
  let a := labels (A.pieces (A.U.open_ i)) β
  let b := A.proj (A.U.open_ i) ∘ a
  let j := A.ambient i (a 0)
  have hu (k) : A.up (b k) = j := Subtype.ext (hρ (α k))
  have hz : value w ![j,j,j,j] = 0 := by
    simpa only [sub_self, zero_add] using A.cocycle w hw j j j j j
  change deRhamSecRes sX _ p (value v b - value w ![j,A.up (b 0),A.up (b 1),A.up (b 2)]) =
    deRhamSecRes sX _ p (v β)
  rw [hu, hu, hu, hz, sub_zero]
  exact deRhamSecRes_comp_apply sX _ _ p _

include hw hv hρ in
theorem residue_exact_of_selection [X.IsSeparated]
    (hcov : ⨆ a, (A.V ∘ ρ) a = ⨆ a, A.pieces (A.U.open_ i) a)
    (h : ∃ b, cechDiff sX (A.V ∘ ρ) p 1 b =
      cochainMap sX A.V (A.V ∘ ρ) ρ (fun _ ↦ le_rfl) p 2 v) :
    ∃ b, cechDiff sX (A.pieces (A.U.open_ i)) p 1 b = A.residue w v i := by
  apply exact_of_refinement sX _ (A.V ∘ ρ) ρ (A.selected_le i ρ hρ) p
    (fun a ↦ (A.U.isAffine i).inf (A.affine a)) (fun a ↦ A.affine (ρ a)) hcov _
    (A.residue_closed w v hw hv i)
  rw [A.residue_select w v hw i ρ hρ]
  exact h

end CycleQ2IncidencePointSupport.Charts

namespace CycleQ2IncidenceSupported.Hyperplane

open CycleQ2IncidencePointSupport

variable {K : Type} [Field K] {X : Scheme.{0}} [X.IsSeparated]
  {sX : X ⟶ Spec (CommRingCat.of K)} {U : FinAffineCover X}
  (H : Hyperplane sX U) (F : Atlas sX) (ν : Refinement F.V U)

/-- The ambient and complementary charts of the hyperplane section. -/
def charts : Charts X where
  U := U
  n := U.m * 3
  V := H.opens F ν
  affine := H.opens_affine F ν
  r := chart
  le := H.opens_le F ν

local notation "A" => H.charts F ν
local notation "V" => H.opens F ν
local notation "W" => fun i : Fin U.m ↦ V ∘ idx i

theorem local_cover (i : Fin U.m) :
    ⨆ a, (W) i a = ⨆ a, (A).pieces (U.open_ i) a := by
  refine le_antisymm (iSup_le fun a ↦ ((A).selected_le i (idx i) (chart_idx i) a).trans
    (le_iSup _ (idx i a))) ?_
  intro x hx
  obtain ⟨l, hl⟩ := Opens.mem_iSup.mp hx
  have hc : x ∈ F.W ⊔ H.Hc := by
    rw [← H.opens_iSup F ν]
    exact Opens.mem_iSup.mpr ⟨l, hl.2⟩
  apply Opens.mem_iSup.mpr
  rcases hc with hw | hh
  · have hd : x ∈ ⨆ a, F.domain (ν.index i) a := by
      rw [F.domain_iSup]
      exact ⟨hw, ν.le_open i hl.1⟩
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hd
    refine ⟨a.castSucc, ?_⟩
    change x ∈ H.opens F ν (idx i a.castSucc)
    rw [opens_first]
    exact ⟨hl.1, ha⟩
  · refine ⟨2, ?_⟩
    change x ∈ H.opens F ν (idx i 2)
    rw [opens_last]
    exact ⟨hl.1, hh⟩

variable [CharZero K] [IsLocallyNoetherian X]

local notation "w" => cechCupTerm sX U 2 2 2 1 (ν.cochainMap 2 2 F.twoForms) H.z
local notation "v" => H.primitive F ν

theorem residue_refine (i : Fin U.m) :
    cochainMap sX ((A).pieces (U.open_ i)) ((W) i) (idx i)
      ((A).selected_le i (idx i) (chart_idx i)) 4 2 ((A).residue w v i) =
    cochainMap sX V ((W) i) (idx i) (fun _ ↦ le_rfl) 4 2 v :=
  (A).residue_select w v (H.cup_closed F ν) i (idx i) (chart_idx i)

/-- Vanishing on each three-open family implies vanishing of the class
in the actual supported complex of the hyperplane section. -/
theorem exact_of_residue_refine (hs : (A).Separating)
    (h : ∀ i : Fin U.m, ∃ b, cechDiff sX ((W) i) 4 1 b =
      cochainMap sX V ((W) i) (idx i) (fun _ ↦ le_rfl) 4 2 v) :
    H.supportedClass F ν = 0 := by
  obtain ⟨d, e, hd, he⟩ := (A).exact_of_residue w v (H.cup_closed F ν) hs
    (fun i ↦ (A).residue_exact_of_selection w v (H.cup_closed F ν) (H.primitive_diff F ν)
      i (idx i) (chart_idx i) (H.local_cover F ν i) (h i))
  let S := KComplex.fib (H.restriction F ν)
  apply (S.mkH_eq_zero_iff 3 _ _).mpr
  exact (S.mem_boundaries_succ_iff 2 _).mpr ⟨(d, e), Prod.ext hd he⟩

end CycleQ2IncidenceSupported.Hyperplane

#print axioms CycleQ2IncidenceSupported.Hyperplane.residue_refine
#print axioms CycleQ2IncidenceSupported.Hyperplane.exact_of_residue_refine
end

end

section

/-!
## Separating affine charts around a finite set of closed points

Take one affine neighborhood at each point, avoiding every other point
of the support. In the complement choose affine opens still inside the
complement. Retaining a finite subcover preserves the distinction of the
chosen centers, and therefore separates the supported classes.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidencePointSupport

open AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham
open CycleQ2IncidenceSupported

variable {X : Scheme.{0}}

/-- A refinement with a distinct center on every chart. Outside the open
complement, only the center of a chart may belong to that chart. -/
structure PointCover (U : FinAffineCover X) (W : X.Opens) where
  cover : FinAffineCover X
  refines : Refinement U cover
  center : Fin cover.m ↪ X
  mem : ∀ i, center i ∈ cover.open_ i
  unique : ∀ i (x : X), x ∈ cover.open_ i → x ∉ W → x = center i

namespace PointCover

variable {U : FinAffineCover X} {W : X.Opens} (P : PointCover U W)

theorem overlap (i j : Fin P.cover.m) (h : i ≠ j) :
    P.cover.open_ i ⊓ P.cover.open_ j ≤ W := by
  intro x hx
  by_contra he
  exact h (P.center.injective ((P.unique i x hx.1 he).symm.trans (P.unique j x hx.2 he)))

theorem outside (i : Fin P.cover.m) (h : P.center i ∈ W) : P.cover.open_ i ≤ W := by
  intro x hx
  by_contra he
  exact he ((P.unique i x hx he).symm ▸ h)

theorem existsUnique_index (x : X) (hx : x ∉ W) : ∃! i, x ∈ P.cover.open_ i := by
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (show x ∈ ⨆ i, P.cover.open_ i by
    rw [P.cover.covers]; trivial)
  exact ⟨i, hi, fun j hj ↦ P.center.injective ((P.unique j x hj hx).symm.trans
    (P.unique i x hi hx))⟩

variable (U W) (hfin : {x : X | x ∉ W}.Finite)
  (hc : ∀ x : X, x ∉ W → IsClosed ({x} : Set X))

include hfin hc in
private theorem isolating_open (x : X) :
    ∃ T : X.Opens, x ∈ T ∧ ∀ y : X, y ∈ T → y ∉ W → y = x := by
  classical
  let t := hfin.toFinset.erase x
  let S := ⋃ y ∈ t, ({y} : Set X)
  have hS : IsClosed S := isClosed_biUnion_finset fun y hy ↦
    hc y (hfin.mem_toFinset.mp (Finset.mem_erase.mp hy).2)
  refine ⟨⟨Sᶜ, hS.isOpen_compl⟩, ?_, ?_⟩
  · intro h
    obtain ⟨y, hy, he⟩ := Set.mem_iUnion₂.mp h
    exact (Finset.mem_erase.mp hy).1 (Set.mem_singleton_iff.mp he).symm
  · intro y hy he
    by_contra h
    exact hy (Set.mem_iUnion₂.mpr ⟨y, Finset.mem_erase.mpr ⟨h, hfin.mem_toFinset.mpr he⟩, rfl⟩)

include hfin hc in
/-- Prescribed labels and neighborhoods can encode, for example, the affine
charts where the equations of the point have the desired transition matrix. -/
theorem exists_subordinate (r : X → Fin U.m) (hr : ∀ x, x ∈ U.open_ (r x))
    (N : X → X.Opens) (hN : ∀ x, x ∈ N x) :
    ∃ P : PointCover U W, (∀ i, P.refines.index i = r (P.center i)) ∧
      (∀ i, P.cover.open_ i ≤ N (P.center i)) := by
  classical
  let : CompactSpace X := U.compactSpace
  choose T hT ht using isolating_open W hfin hc
  have ha (x : X) : ∃ A : X.Opens, IsAffineOpen A ∧ x ∈ A ∧
      A ≤ U.open_ (r x) ⊓ N x ⊓ T x :=
    exists_isAffineOpen_mem_and_subset ⟨⟨hr x, hN x⟩, hT x⟩
  choose A aff mem le using ha
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : X ↦ (A x : Set X))
    (fun x ↦ (A x).isOpen) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, mem x⟩)
  let e : Fin s.card ≃ s := (finCongr (Fintype.card_coe s).symm).trans (Fintype.equivFin s).symm
  let c : Fin s.card ↪ X := ⟨fun i ↦ (e i).val, fun _ _ h ↦ e.injective (Subtype.ext h)⟩
  let V : FinAffineCover X := {
    m := s.card
    open_ := fun i ↦ A (c i)
    isAffine := fun i ↦ aff (c i)
    covers := by
      apply top_unique
      intro x _
      obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
      apply Opens.mem_iSup.mpr
      refine ⟨e.symm ⟨y, hy⟩, ?_⟩
      change x ∈ A (e (e.symm ⟨y, hy⟩)).val
      simpa using hxy }
  let R : Refinement U V := {
    index := fun i ↦ r (c i)
    le_open := fun i ↦ (le (c i)).trans (inf_le_left.trans inf_le_left) }
  refine ⟨⟨V, R, c, fun i ↦ mem (c i), fun i x hx ↦ ht (c i) x ((le _ hx).2)⟩, fun _ ↦ rfl, ?_⟩
  exact fun i ↦ (le (c i)).trans (inf_le_left.trans inf_le_right)

include hfin hc in
theorem nonempty : Nonempty (PointCover U W) := by
  have h (x : X) : ∃ i, x ∈ U.open_ i :=
    Opens.mem_iSup.mp (by rw [U.covers]; trivial)
  choose r hr using h
  obtain ⟨P, _⟩ := exists_subordinate U W hfin hc r hr (fun _ ↦ ⊤) (fun _ ↦ trivial)
  exact ⟨P⟩

open CategoryTheory

variable {U W} {K : Type} [Field K] {sX : X ⟶ Spec (CommRingCat.of K)}
  [X.IsSeparated]

theorem separating (H : Hyperplane sX P.cover) (F : Atlas sX) (ν : Refinement F.V P.cover)
    (h : W = F.W ⊔ H.Hc) : (H.charts F ν).Separating := by
  intro i j hij
  change P.cover.open_ i ⊓ P.cover.open_ j ≤ ⨆ l, H.opens F ν l
  rw [H.opens_iSup, ← h]
  exact P.overlap i j hij

end PointCover
end CycleQ2IncidencePointSupport

#print axioms CycleQ2IncidencePointSupport.PointCover.exists_subordinate
#print axioms CycleQ2IncidencePointSupport.PointCover.separating
end

end

section

/-!
## Local classes determine the supported coherent class

The inserted-chart formula for a local residue sends a global boundary
to a boundary. Thus it induces a linear map on supported cohomology.
For separating charts, comparing these local classes suffices to express
a global class as a sum of classes supported at individual points.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2IncidencePointRefinement

namespace CycleQ2IncidencePointSupport.Charts

variable {K : Type} [Field K] {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of K)}
  {p : ℕ} (A : Charts X)

abbrev support (sX : X ⟶ Spec (CommRingCat.of K)) (p : ℕ) :=
  KComplex.fib (formComplexMap sX A.U.open_ A.V A.r A.le p)

abbrev localComplex (sX : X ⟶ Spec (CommRingCat.of K)) (p : ℕ) (i : Fin A.U.m) :=
  cechCohomComplex sX (A.pieces (A.U.open_ i)) p

variable (d : cechObj sX A.U.open_ p 2) (e : cechObj sX A.V p 1)

/-- Insert the ambient label and subtract the complementary cochain. -/
def insertion (i : Fin A.U.m) : cechObj sX (A.pieces (A.U.open_ i)) p 1 := fun α ↦
  let a := labels (A.pieces (A.U.open_ i)) α
  let b := A.proj (A.U.open_ i) ∘ a
  value d ![A.ambient i (a 0), A.up (b 0), A.up (b 1)] - value e b

theorem insertion_value {O : X.Opens} (i : Label A.U.open_ O) (a b : Label A.V O) :
    value (A.insertion d e i.val) ![A.down i.property a, A.down i.property b] =
      value d ![i,A.up a,A.up b] - value e ![a,b] := by
  unfold value
  unfold insertion
  rw [map_sub]
  refine congrArg₂ (· - ·) ?_ ?_
  · exact value_res_eq d (β := ![i,A.up a,A.up b]) (by intro k; fin_cases k <;> rfl)
  · exact value_res_eq e (β := ![a,b]) (by intro k; fin_cases k <;> rfl)

theorem insertion_diff (i : Fin A.U.m) :
    cechDiff sX (A.pieces (A.U.open_ i)) p 1 (A.insertion d e i) =
      A.residue (cechDiff sX A.U.open_ p 2 d) (A.restrict d - cechDiff sX A.V p 1 e) i := by
  apply value_ext2
  intro O a' b' c'
  let I := A.ambient i a'
  let a := A.proj _ a'
  let b := A.proj _ b'
  let c := A.proj _ c'
  let α := ![A.down I.property a,A.down I.property b,A.down I.property c]
  change value (cechDiff sX _ p 1 (A.insertion d e I.val)) α =
    value (A.residue _ _ I.val) α
  unfold α
  rw [value_diff1, A.insertion_value, A.insertion_value, A.insertion_value,
    A.residue_value, value_sub, A.restrict_value, value_diff1, value_diff2]
  have he : A.up ∘ ![a,b,c] = ![A.up a,A.up b,A.up c] := by funext k; fin_cases k <;> rfl
  rw [he]
  abel

variable (sX p) (i : Fin A.U.m)
local notation "S" => A.support sX p
local notation "L" => A.localComplex sX p i

private theorem value_add {n q : ℕ} {V : Fin n → X.Opens} {O : X.Opens}
    (w w' : cechObj sX V p q) (α : Fin (q + 1) → Label V O) :
    value (w + w') α = value w α + value w' α :=
  map_add _ _ _

private theorem value_smul {n q : ℕ} {V : Fin n → X.Opens} {O : X.Opens}
    (c : K) (w : cechObj sX V p q) (α : Fin (q + 1) → Label V O) :
    value (c • w) α = c • value w α :=
  map_smul _ c _

theorem residue_add (w w' : cechObj sX A.U.open_ p 3) (v v' : cechObj sX A.V p 2) :
    A.residue (w + w') (v + v') i = A.residue w v i + A.residue w' v' i := by
  funext α
  change A.residue (w + w') (v + v') i α = A.residue w v i α + A.residue w' v' i α
  simp only [residue, value_add]
  abel

theorem residue_smul (c : K) (w : cechObj sX A.U.open_ p 3) (v : cechObj sX A.V p 2) :
    A.residue (c • w) (c • v) i = c • A.residue w v i := by
  funext α
  change A.residue (c • w) (c • v) i α = c • A.residue w v i α
  simp only [residue, value_smul, smul_sub]

def onCochains : (S).obj 3 →ₗ[K] (L).obj 2 where
  toFun z := A.residue z.1 z.2 i
  map_add' z z' := A.residue_add sX p i z.1 z'.1 z.2 z'.2
  map_smul' c z := A.residue_smul sX p i c z.1 z.2

def onCycles : (S).cycles 3 →ₗ[K] (L).cycles 2 :=
  ((A.onCochains sX p i).comp ((S).cycles 3).subtype).codRestrict _ fun z ↦ by
    have h : (S).d 3 z.val = 0 := z.property
    have hw : cechDiff sX A.U.open_ p 3 z.val.1 = 0 := congrArg Prod.fst h
    have hv : A.restrict z.val.1 - cechDiff sX A.V p 2 z.val.2 = 0 := congrArg Prod.snd h
    exact A.residue_closed z.val.1 z.val.2 hw (sub_eq_zero.mp hv).symm i

/-- Residue of a supported degree-three class on the punctured affine chart. -/
def residueMap : (S).H 3 →ₗ[K] (L).H 2 :=
  Submodule.mapQ _ _ (A.onCycles sX p i) fun z hz ↦ by
    change z.val ∈ (S).boundaries 3 at hz
    obtain ⟨u, hu⟩ := ((S).mem_boundaries_succ_iff 2 _).mp hz
    change A.onCochains sX p i z.val ∈ (L).boundaries 2
    rw [← hu]
    exact ((L).mem_boundaries_succ_iff 1 _).mpr ⟨_, A.insertion_diff u.1 u.2 i⟩

theorem residueMap_mkH (w : cechObj sX A.U.open_ p 3) (v : cechObj sX A.V p 2)
    (hw : cechDiff sX A.U.open_ p 3 w = 0) (hv : cechDiff sX A.V p 2 v = A.restrict w) :
    A.residueMap sX p i ((S).mkH 3 (w, v) (Prod.ext hw (sub_eq_zero.mpr hv.symm))) =
      (L).mkH 2 (A.residue w v i) (A.residue_closed w v hw hv i) := rfl

variable [X.IsSeparated] (hs : A.Separating)

include hs in
/-- Joint injectivity of all chart residues. -/
theorem eq_zero_of_residueMap (z : (S).H 3) (hz : ∀ i, A.residueMap sX p i z = 0) :
    z = 0 := by
  induction z using Submodule.Quotient.induction_on with | H z => ?_
  have h : (S).d 3 z.val = 0 := z.property
  have hw : cechDiff sX A.U.open_ p 3 z.val.1 = 0 := congrArg Prod.fst h
  have hloc (i : Fin A.U.m) : ∃ b, cechDiff sX (A.pieces (A.U.open_ i)) p 1 b =
      A.residue z.val.1 z.val.2 i := by
    apply ((A.localComplex sX p i).mem_boundaries_succ_iff 1 _).mp
    have hzi : A.onCycles sX p i z ∈ (A.localComplex sX p i).boundariesInCycles 2 :=
      (Submodule.Quotient.mk_eq_zero _).mp (hz i)
    exact hzi
  obtain ⟨b, e, hb, he⟩ := A.exact_of_residue z.val.1 z.val.2 hw hs hloc
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (((S).mem_boundaries_succ_iff 2 z.val).mpr ⟨(b, e), Prod.ext hb he⟩)

include hs in
/-- A sum of point classes agrees with the given global class once the
corresponding equality holds on the punctured charts. -/
theorem eq_sum_of_residueMap {ι : Type} (t : Finset ι) (z : (S).H 3) (y : ι → (S).H 3)
    (h : ∀ i, A.residueMap sX p i z = ∑ a ∈ t, A.residueMap sX p i (y a)) :
    z = ∑ a ∈ t, y a := by
  apply sub_eq_zero.mp
  apply A.eq_zero_of_residueMap sX p hs
  intro i
  rw [map_sub, map_sum, h, sub_self]

include hs in
theorem decompose (z : (S).H 3) (y : Fin A.U.m → (S).H 3)
    (hsame : ∀ i, A.residueMap sX p i z = A.residueMap sX p i (y i))
    (hoff : ∀ i j, i ≠ j → A.residueMap sX p i (y j) = 0) :
    z = ∑ i, y i := by
  apply A.eq_sum_of_residueMap sX p hs
  intro i
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ hji ↦ hoff i j hji.symm)]
  exact hsame i

end CycleQ2IncidencePointSupport.Charts

#print axioms CycleQ2IncidencePointSupport.Charts.residueMap_mkH
#print axioms CycleQ2IncidencePointSupport.Charts.decompose
end

end

section

/-!
## Comparing classes supported at separate points on different covers

The ambient and complementary charts can be refined independently. The
two resulting labels on the complement need not agree. The degree-three
Čech homotopy corrects the complementary primitive. On an affine chart the
change to its local residue is precisely the coboundary of the analogous
degree-two homotopy.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidencePointSupport

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2IncidencePointRefinement

variable {K : Type} [Field K] {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of K)}
  {p : ℕ} {A B : Charts X} {O : X.Opens}

/-- Ambient Čech cocycle and its specified primitive on the complement. -/
structure Cocycle (sX : X ⟶ Spec (CommRingCat.of K)) (A : Charts X) (p : ℕ) where
  w : cechObj sX A.U.open_ p 3
  v : cechObj sX A.V p 2
  hw : cechDiff sX A.U.open_ p 3 w = 0
  hv : cechDiff sX A.V p 2 v = A.restrict w

def Cocycle.supported (z : Cocycle sX A p) : (A.support sX p).H 3 :=
  (A.support sX p).mkH 3 (z.w, z.v) (Prod.ext z.hw (sub_eq_zero.mpr z.hv.symm))

def Cocycle.ambientClass (z : Cocycle sX A p) : H_cech sX A.U p 3 :=
  (cechFormComplex sX A.U p).mkH 3 z.w z.hw

theorem Cocycle.residueMap (z : Cocycle sX A p) (i : Fin A.U.m) :
    A.residueMap sX p i z.supported =
      (A.localComplex sX p i).mkH 2 (A.residue z.w z.v i)
        (A.residue_closed z.w z.v z.hw z.hv i) := rfl

/-- Independent label choices on the ambient scheme and on its open complement. -/
structure PairRefinement (B A : Charts X) where
  ambient : Refinement B.U A.U
  selection : Fin A.n → Fin B.n
  le : ∀ a, A.V a ≤ B.V (selection a)

namespace PairRefinement

variable (φ : PairRefinement B A) (z : Cocycle sX B p)

def left (i : Label A.U.open_ O) : Label B.U.open_ O :=
  ⟨φ.ambient.index i.val, i.property.trans (φ.ambient.le_open _)⟩

def right (a : Label A.V O) : Label B.V O :=
  ⟨φ.selection a.val, a.property.trans (φ.le _)⟩

def first (a : Label A.V O) : Label B.U.open_ O := φ.left (A.up a)

def second (a : Label A.V O) : Label B.U.open_ O := B.up (φ.right a)

theorem ambient_value (i j k l : Label A.U.open_ O) :
    value (φ.ambient.cochainMap p 3 z.w) ![i,j,k,l] =
      value z.w ![φ.left i,φ.left j,φ.left k,φ.left l] := by
  unfold value
  refine (deRhamSecRes_comp_apply sX _ _ p (z.w _)).trans ?_
  apply deRhamSecRes_cech_congr sX _ z.w
  funext a; fin_cases a <;> rfl

def complementary : cechObj sX A.V p 2 :=
  cochainMap sX B.V A.V φ.selection φ.le p 2 z.v

theorem complementary_value (a b c : Label A.V O) :
    value (φ.complementary z) ![a,b,c] = value z.v ![φ.right a,φ.right b,φ.right c] := by
  unfold value
  refine (deRhamSecRes_comp_apply sX _ _ p (z.v _)).trans ?_
  apply deRhamSecRes_cech_congr sX _ z.v
  funext i; fin_cases i <;> rfl

local notation "r" => φ.first
local notation "s" => φ.second

/-- The three terms of the Čech homotopy from the ambient to the complementary label. -/
def prism : cechObj sX A.V p 2 := fun α ↦
  let a := labels A.V α 0
  let b := labels A.V α 1
  let c := labels A.V α 2
  value z.w ![r a,s a,s b,s c] - value z.w ![r a,r b,s b,s c] +
    value z.w ![r a,r b,r c,s c]

theorem prism_value (a b c : Label A.V O) :
    value (φ.prism z) ![a,b,c] =
      value z.w ![r a,s a,s b,s c] - value z.w ![r a,r b,s b,s c] +
        value z.w ![r a,r b,r c,s c] := by
  unfold value
  unfold prism
  rw [map_add, map_sub]
  refine congrArg₂ (· + ·) (congrArg₂ (· - ·) ?_ ?_) ?_
  · exact value_res_eq z.w (β := ![r a,s a,s b,s c]) (by intro k; fin_cases k <;> rfl)
  · exact value_res_eq z.w (β := ![r a,r b,s b,s c]) (by intro k; fin_cases k <;> rfl)
  · exact value_res_eq z.w (β := ![r a,r b,r c,s c]) (by intro k; fin_cases k <;> rfl)

theorem prism_diff (a b c d : Label A.V O) :
    value (cechDiff sX A.V p 2 (φ.prism z)) ![a,b,c,d] =
      value z.w ![s a,s b,s c,s d] - value z.w ![r a,r b,r c,r d] := by
  rw [value_diff2, φ.prism_value, φ.prism_value, φ.prism_value, φ.prism_value]
  linear_combination (norm := abel)
    -B.cocycle z.w z.hw (r a) (s a) (s b) (s c) (s d) +
    B.cocycle z.w z.hw (r a) (r b) (s b) (s c) (s d) -
    B.cocycle z.w z.hw (r a) (r b) (r c) (s c) (s d) +
    B.cocycle z.w z.hw (r a) (r b) (r c) (r d) (s d)

theorem complementary_diff (a b c d : Label A.V O) :
    value (cechDiff sX A.V p 2 (φ.complementary z)) ![a,b,c,d] =
      value z.w ![s a,s b,s c,s d] := by
  rw [value_diff2, φ.complementary_value, φ.complementary_value,
    φ.complementary_value, φ.complementary_value, ← value_diff2, z.hv, B.restrict_value]
  apply congrArg (value z.w)
  funext i; fin_cases i <;> rfl

/-- A representative on the new covers with the specified ambient refinement. -/
def transport : Cocycle sX A p where
  w := φ.ambient.cochainMap p 3 z.w
  v := φ.complementary z - φ.prism z
  hw := by rw [Refinement.cochainMap_diff, z.hw, map_zero]
  hv := by
    rw [map_sub]
    apply value_ext3
    intro O a b c d
    have he : A.up ∘ ![a,b,c,d] = ![A.up a,A.up b,A.up c,A.up d] := by
      funext i; fin_cases i <;> rfl
    rw [value_sub, φ.complementary_diff, φ.prism_diff, sub_sub_cancel, A.restrict_value,
      he, φ.ambient_value]
    rfl

theorem piece_le (i : Fin A.U.m) (a : Fin A.n) :
    A.pieces (A.U.open_ i) a ≤ B.pieces (B.U.open_ (φ.ambient.index i)) (φ.selection a) :=
  inf_le_inf (φ.ambient.le_open i) (φ.le a)

/-- The original residue restricted to the new punctured chart. -/
def localize (i : Fin A.U.m) : cechObj sX (A.pieces (A.U.open_ i)) p 2 :=
  cochainMap sX (B.pieces (B.U.open_ (φ.ambient.index i))) (A.pieces (A.U.open_ i))
    φ.selection (φ.piece_le i) p 2 (B.residue z.w z.v (φ.ambient.index i))

theorem localize_closed (i : Fin A.U.m) :
    cechDiff sX (A.pieces (A.U.open_ i)) p 2 (φ.localize z i) = 0 := by
  rw [localize, cochainMap_diff, B.residue_closed z.w z.v z.hw z.hv, map_zero]

theorem localize_value (i : Label A.U.open_ O) (a b c : Label A.V O) :
    value (φ.localize z i.val)
        ![A.down i.property a,A.down i.property b,A.down i.property c] =
      value z.v ![φ.right a,φ.right b,φ.right c] -
        value z.w ![φ.left i,s a,s b,s c] := by
  refine Eq.trans ?_ (B.residue_value z.w z.v (φ.left i) (φ.right a) (φ.right b) (φ.right c))
  unfold value
  refine (deRhamSecRes_comp_apply sX _ _ p (B.residue z.w z.v (φ.ambient.index i) _)).trans ?_
  apply deRhamSecRes_cech_congr sX _ (B.residue z.w z.v (φ.ambient.index i))
  funext k; fin_cases k <;> rfl

def localPrism (i : Fin A.U.m) : cechObj sX (A.pieces (A.U.open_ i)) p 1 := fun α ↦
  let u := labels (A.pieces (A.U.open_ i)) α
  let I := φ.left (A.ambient i (u 0))
  let a := A.proj _ (u 0)
  let b := A.proj _ (u 1)
  value z.w ![I,r a,s a,s b] - value z.w ![I,r a,r b,s b]

theorem localPrism_value (i : Label A.U.open_ O) (a b : Label A.V O) :
    value (φ.localPrism z i.val) ![A.down i.property a,A.down i.property b] =
      value z.w ![φ.left i,r a,s a,s b] - value z.w ![φ.left i,r a,r b,s b] := by
  unfold value
  unfold localPrism
  rw [map_sub]
  refine congrArg₂ (· - ·) ?_ ?_
  · exact value_res_eq z.w (β := ![φ.left i,r a,s a,s b]) (by intro k; fin_cases k <;> rfl)
  · exact value_res_eq z.w (β := ![φ.left i,r a,r b,s b]) (by intro k; fin_cases k <;> rfl)

theorem localPrism_diff (i : Fin A.U.m) :
    cechDiff sX (A.pieces (A.U.open_ i)) p 1 (φ.localPrism z i) =
      A.residue (φ.transport z).w (φ.transport z).v i - φ.localize z i := by
  apply value_ext2
  intro O a' b' c'
  let I := A.ambient i a'
  let a := A.proj _ a'
  let b := A.proj _ b'
  let c := A.proj _ c'
  let α := ![A.down I.property a,A.down I.property b,A.down I.property c]
  change value (cechDiff sX _ p 1 (φ.localPrism z I.val)) α =
    value (A.residue (φ.ambient.cochainMap p 3 z.w) (φ.complementary z - φ.prism z) I.val -
      φ.localize z I.val) α
  unfold α
  rw [value_diff1, φ.localPrism_value, φ.localPrism_value, φ.localPrism_value,
    value_sub, A.residue_value, value_sub, φ.complementary_value, φ.prism_value,
    φ.ambient_value, φ.localize_value]
  rw [show φ.left (A.up a) = r a from rfl, show φ.left (A.up b) = r b from rfl,
    show φ.left (A.up c) = r c from rfl]
  linear_combination (norm := abel)
    B.cocycle z.w z.hw (φ.left I) (r a) (s a) (s b) (s c) -
    B.cocycle z.w z.hw (φ.left I) (r a) (r b) (s b) (s c) +
    B.cocycle z.w z.hw (φ.left I) (r a) (r b) (r c) (s c)

theorem residueMap_transport (i : Fin A.U.m) :
    A.residueMap sX p i (φ.transport z).supported =
      (A.localComplex sX p i).mkH 2 (φ.localize z i) (φ.localize_closed z i) := by
  rw [Cocycle.residueMap]
  apply ((A.localComplex sX p i).mkH_eq_mkH_iff 2 _ _ _ _).mpr
  exact ((A.localComplex sX p i).mem_boundaries_succ_iff 1 _).mpr
    ⟨_, φ.localPrism_diff z i⟩

end PairRefinement

namespace PairRefinement

variable (φ : PairRefinement B A) (z : Cocycle sX B p)

/-- A chart which avoids the point contributes zero, even when the chosen
ambient label is a chart meeting that point. -/
theorem localize_exact_of_le [X.IsSeparated] (i : Fin A.U.m)
    (h : A.U.open_ i ≤ ⨆ b, B.V b) :
    ∃ b, cechDiff sX (A.pieces (A.U.open_ i)) p 1 b = φ.localize z i := by
  let R := B.pieces (B.U.open_ (φ.ambient.index i))
  let T := B.pieces (A.U.open_ i)
  let V := A.pieces (A.U.open_ i)
  have h₁ : ∀ a, T a ≤ R (id a) := fun a ↦ inf_le_inf (φ.ambient.le_open i) le_rfl
  have h₂ : ∀ a, V a ≤ T (φ.selection a) := fun a ↦ inf_le_inf le_rfl (φ.le a)
  let y := B.residue z.w z.v (φ.ambient.index i)
  let r := cochainMap sX R T id h₁ p 2 y
  have hr : cechDiff sX T p 2 r = 0 := by
    unfold r y
    rw [cochainMap_diff, B.residue_closed z.w z.v z.hw z.hv, map_zero]
  obtain ⟨b, hb⟩ := (B.exact_pieces sX (A.U.isAffine i) h p).exactSucc 1 r hr
  refine ⟨cochainMap sX T V φ.selection h₂ p 1 b, ?_⟩
  rw [cochainMap_diff, hb]
  funext α
  exact deRhamSecRes_comp_apply sX _ _ p _

theorem residueMap_zero_of_le [X.IsSeparated] (i : Fin A.U.m)
    (h : A.U.open_ i ≤ ⨆ b, B.V b) :
    A.residueMap sX p i (φ.transport z).supported = 0 := by
  rw [φ.residueMap_transport]
  apply ((A.localComplex sX p i).mkH_eq_zero_iff 2 _ _).mpr
  exact ((A.localComplex sX p i).mem_boundaries_succ_iff 1 _).mpr
    (φ.localize_exact_of_le z i h)

end PairRefinement

namespace Cocycle

variable [X.IsSeparated] (z : Cocycle sX A p) (hs : A.Separating)
  {ι : Type} (t : Finset ι) {D : ι → Charts X}
  (φ : ∀ a, PairRefinement (D a) A) (y : ∀ a, Cocycle sX (D a) p)

include hs in
/-- The comparison uses the original local residues of the different
point-supported cocycles. No agreement between their two label choices is needed. -/
theorem supported_eq_sum
    (h : ∀ i, A.residueMap sX p i z.supported =
      ∑ a ∈ t, (A.localComplex sX p i).mkH 2 ((φ a).localize (y a) i)
        ((φ a).localize_closed (y a) i)) :
    z.supported = ∑ a ∈ t, ((φ a).transport (y a)).supported := by
  apply A.eq_sum_of_residueMap sX p hs
  intro i
  rw [h]
  exact Finset.sum_congr rfl fun a _ ↦ ((φ a).residueMap_transport (y a) i).symm

include hs in
/-- After forgetting support we obtain the sum of the ordinary coherent classes
on the common ambient refinement. -/
theorem ambientClass_eq_sum
    (h : ∀ i, A.residueMap sX p i z.supported =
      ∑ a ∈ t, (A.localComplex sX p i).mkH 2 ((φ a).localize (y a) i)
        ((φ a).localize_closed (y a) i)) :
    z.ambientClass =
      ∑ a ∈ t, ((φ a).ambient.formComplexMap (sX := sX) p).mapH 3 (y a).ambientClass := by
  let π := (KComplex.fibProj (formComplexMap sX A.U.open_ A.V A.r A.le p)).mapH 3
  have he := congrArg π (z.supported_eq_sum hs t φ y h)
  rw [map_sum] at he
  exact he

end Cocycle
end CycleQ2IncidencePointSupport

#print axioms CycleQ2IncidencePointSupport.PairRefinement.residueMap_transport
#print axioms CycleQ2IncidencePointSupport.Cocycle.ambientClass_eq_sum
end

end

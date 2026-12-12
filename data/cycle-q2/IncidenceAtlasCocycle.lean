import Proposal.IncidenceAtlasExtension
import Proposal.GeometricMarkedFilteredPullback
import HodgeComputer.Constructions.CechDeRham.CurveTrace
import HodgeComputer.Constructions.CechDeRham.Support
import HodgeComputer.Constructions.CechDeRham.KunnethScheme
import HodgeComputer.Constructions.CechDeRham.RegularImmersionCharts
import HodgeComputer.Constructions.CechDeRham.SupportPairGlobal

/-!
# The complement cover of the incidence atlas

Each ambient chart gives two affine opens of the complement by inverting one
of its two equations. Keeping both indices records which equation is a unit
on each factor of an intersection.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceSupported.Atlas

open CategoryTheory AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham

variable {K : Type} [Field K] {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of K)}
    (F : Atlas sX)

theorem domain_iSup (i : Fin F.V.m) : ⨆ a, F.domain i a = F.W ⊓ F.V.open_ i :=
  (atlasGenerators_complement sX F.I F.V F.W F.chart F.complement i).symm

theorem domain_le_W (i : Fin F.V.m) (a : Fin 2) : F.domain i a ≤ F.W :=
  (le_iSup (F.domain i) a).trans ((F.domain_iSup i).le.trans inf_le_left)

/-- The affine cover of the complement indexed by chart and equation. -/
def cover : FinAffineCover F.W.toScheme :=
  FinAffineCover.ofOpensFamily
    (fun l : Fin (F.V.m * 2) ↦ F.domain (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2)
    (fun _ ↦ F.domain_le_W _ _) (fun _ ↦ (F.V.isAffine _).basicOpen _) (by
      refine le_antisymm (iSup_le fun _ ↦ F.domain_le_W _ _) ?_
      intro x hx
      have hv : x ∈ ⨆ i, F.V.open_ i := by rw [F.V.covers]; trivial
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hv
      have hd : x ∈ ⨆ a, F.domain i a := by rw [F.domain_iSup]; exact ⟨hx, hi⟩
      obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hd
      exact Opens.mem_iSup.mpr ⟨finProdFinEquiv (i, a), by
        simpa only [Equiv.symm_apply_apply] using ha⟩)

def index (l : Fin F.cover.m) : Fin F.V.m := (finProdFinEquiv.symm l).1

def choice (l : Fin F.cover.m) : Fin 2 := (finProdFinEquiv.symm l).2

def idx (i : Fin F.V.m) (a : Fin 2) : Fin F.cover.m := finProdFinEquiv (i, a)

@[simp] theorem index_idx (i : Fin F.V.m) (a : Fin 2) : F.index (F.idx i a) = i :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, a))

@[simp] theorem choice_idx (i : Fin F.V.m) (a : Fin 2) : F.choice (F.idx i a) = a :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i, a))

theorem cover_open (l : Fin F.cover.m) :
    F.cover.open_ l = F.W.ι ⁻¹ᵁ F.domain (F.index l) (F.choice l) := rfl

theorem subordinate (l : Fin F.cover.m) :
    F.cover.open_ l ≤ F.W.ι ⁻¹ᵁ F.V.open_ (F.index l) :=
  fun _ hx ↦ F.domain_le (F.index l) (F.choice l) hx

variable {q : ℕ} (α : Fin (q + 1) → Fin F.cover.m)

/-- The intersection on the ambient scheme before restriction to the complement. -/
def ambient : X.Opens := ⨅ i, F.domain (F.index (α i)) (F.choice (α i))

theorem cover_inter : F.cover.inter α = F.W.ι ⁻¹ᵁ F.ambient α := by
  ext x
  exact (mem_opensInter F.cover.open_ α x).trans
    (mem_opensInter (fun l ↦ F.domain (F.index l) (F.choice l)) α (F.W.ι x)).symm

theorem ambient_le (i : Fin (q + 1)) :
    F.ambient α ≤ F.domain (F.index (α i)) (F.choice (α i)) :=
  iInf_le _ i

theorem ambient_le_inter : F.ambient α ≤ F.V.inter (F.index ∘ α) :=
  le_iInf fun i ↦ (F.ambient_le α i).trans (F.domain_le _ _)

theorem ambient_le_W : F.ambient α ≤ F.W :=
  (F.ambient_le α 0).trans (F.domain_le_W _ _)

end CycleQ2IncidenceSupported.Atlas
end

#print axioms CycleQ2IncidenceSupported.Atlas.cover_inter
#print axioms CycleQ2IncidenceSupported.Atlas.ambient_le_inter

/-!
## A primitive for the ambient surface cocycle on the complement

Each chart of the punctured cover records which equation is a unit.
Pulling the mixed transition edge to that cover gives a two-form on
each overlap. Its Čech difference and its exterior derivative are the
pullbacks of the two ambient rows, with no change of representatives.
-/

noncomputable section

namespace CycleQ2IncidenceSupported.Atlas

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2MarkedFilteredPullback (pullRow)

variable {K : Type} [Field K] {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of K)}
  (F : Atlas sX)
local notation "sW" => F.W.ι ≫ sX

/-- Pull an ambient form to the corresponding intersection of complement charts. -/
def pullAmbient {q : ℕ} (α : Fin (q + 1) → Fin F.cover.m) (p : ℕ) :
    deRhamSec sX (F.ambient α) p →ₗ[K] deRhamSec (sW) (F.cover.inter α) p :=
  deRhamMap (secPullback (f := F.W.ι) (sY := sX) rfl (F.cover_inter α).le) p

/-- The cover pullback factors through the ambient intersection where the
chosen equations are invertible. -/
theorem pullRow_apply {p q : ℕ} (w : cechObj sX F.V.open_ p q)
    (α : Fin (q + 1) → Fin F.cover.m) :
    pullRow (f := F.W.ι) (s := sW) (t := sX) rfl F.cover F.V F.index F.subordinate p q w α =
      F.pullAmbient α p (deRhamSecRes sX (F.ambient_le_inter α) p (w (F.index ∘ α))) := by
  have he := deRhamSecRes_secPullback (f := F.W.ι) (sX := sX) rfl
    (F.ambient_le_inter α) (le_refl (F.cover.inter α)) (F.cover_inter α).le
    (CycleQ2RelativeHodgePullback.inter_le F.cover.open_ F.V.open_ F.index F.subordinate α)
    p (w (F.index ∘ α))
  rw [deRhamSecRes_id] at he
  exact he

variable [X.IsSeparated]

/-- The mixed edge, using the same chart choice at every occurrence of an index. -/
def primitive : cechObj (sW) F.cover.open_ 2 1 := fun α =>
  F.pullAmbient α 2 (F.edge (F.ambient_le α 0) (F.ambient_le α 1))

/-- Restricting an edge to a triple overlap just omits the corresponding vertex. -/
theorem primitive_face (α : Fin 3 → Fin F.cover.m) (i : Fin 3) :
    deRhamSecRes (sW) (opensInter_le_face F.cover.open_ α i) 2 (F.primitive (α ∘ i.succAbove)) =
      F.pullAmbient α 2 (F.edge (F.ambient_le α (i.succAbove 0)) (F.ambient_le α (i.succAbove 1))) := by
  have h : F.ambient α ≤ F.ambient (α ∘ i.succAbove) :=
    le_iInf fun j => F.ambient_le α (i.succAbove j)
  refine (deRhamSecRes_secPullback (f := F.W.ι) (sX := sX) rfl h
    (opensInter_le_face F.cover.open_ α i) (F.cover_inter α).le (F.cover_inter (α ∘ i.succAbove)).le
    2 (F.edge (F.ambient_le (α ∘ i.succAbove) 0) (F.ambient_le (α ∘ i.succAbove) 1))).trans ?_
  rw [F.edge_res]
  rfl

variable [CharZero K] [IsLocallyNoetherian X]

/-- The Čech difference is exactly the pullback of the ambient two-form row. -/
theorem primitive_vertical :
    cechDiff (sW) F.cover.open_ 2 1 F.primitive =
      pullRow (f := F.W.ι) (s := sW) (t := sX) rfl F.cover F.V F.index F.subordinate
        2 2 F.twoForms := by
  funext α
  rw [F.pullRow_apply, F.resTwo (F.index ∘ α) (F.ambient_le_inter α)
    (F.ambient_le α 0) (F.ambient_le α 1) (F.ambient_le α 2)]
  change (∑ i : Fin 3, (-1 : ℤ)^i.val • deRhamSecRes (sW)
    (opensInter_le_face F.cover.open_ α i) 2 (F.primitive (α ∘ i.succAbove))) = _
  rw [Fin.sum_univ_three, F.primitive_face, F.primitive_face, F.primitive_face, map_add, map_sub]
  change (1 : ℤ) • _ + (-1 : ℤ) • _ + (1 : ℤ) • _ = _
  rw [one_zsmul, neg_one_zsmul, one_zsmul, ← sub_eq_add_neg]
  rfl

/-- The exterior derivative is exactly the pullback of the ambient three-form row. -/
theorem primitive_horizontal :
    cechDeRhamDH (sW) F.cover 2 1 F.primitive =
      pullRow (f := F.W.ι) (s := sW) (t := sX) rfl F.cover F.V F.index F.subordinate
        3 1 F.threeForms := by
  funext α
  rw [F.pullRow_apply, F.resThree (F.index ∘ α) (F.ambient_le_inter α)
    (F.ambient_le α 0) (F.ambient_le α 1)]
  exact (deRhamMap_diff (secPullback (f := F.W.ι) (sY := sX) rfl (F.cover_inter α).le)
    2 (F.edge (F.ambient_le α 0) (F.ambient_le α 1))).symm

end CycleQ2IncidenceSupported.Atlas

/-!
## The two-row cocycle with support on the incidence surface

The complement primitive has bidegree (2,1). Its total differential
has positive signs on both nonzero rows. Pairing this primitive with
the ambient cocycle gives a closed element of the mapping fiber.
Forgetting support retains the filtered ambient representative.
-/

noncomputable section

namespace CycleQ2IncidenceSupported.Atlas

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham

variable {K : Type} [Field K]

private theorem single_d (B : KBicomplex.{0, 0} K) (b : B.obj 2 1) (z : B.totObj 4)
    (hv : B.dV 2 1 b = z 2 2 ⟨rfl⟩) (hh : B.dH 2 1 b = z 3 1 ⟨rfl⟩)
    (ho : ∀ p q h, p ≠ 2 → p ≠ 3 → z p q h = 0) :
    B.totD 3 (B.totSingle (rfl : 2 + 1 = 3) b) = z := by
  funext p q h
  have hd := h.down
  have hp : p < 2 ∨ p = 2 ∨ p = 3 ∨ p = 4 := by omega
  rcases hp with hp | rfl | rfl | rfl
  · exact (B.totD_totSingle_lt _ _ h hp).trans (ho p q h hp.ne (by omega)).symm
  · obtain rfl : q = 2 := by omega
    rw [KBicomplex.totD_totSingle_self]
    exact (one_zsmul _).trans hv
  · obtain rfl : q = 1 := by omega
    change B.dH 2 1 b + (-1 : ℤ) • B.dV 3 0 0 = _
    rw [map_zero, smul_zero, add_zero, hh]
  · obtain rfl : q = 0 := by omega
    rw [KBicomplex.totD_succ_zero B 3 3, ho _ _ _ (by decide) (by decide)]
    exact map_zero (B.dH 3 0)

variable {X : Scheme.{0}} [X.IsSeparated] {sX : X ⟶ Spec (CommRingCat.of K)} (F : Atlas sX)

local notation "sW" => F.W.ι ≫ sX
local notation "B" => cechDeRhamBicomplex (sW) F.cover
local notation "P" => pullbackChainMap (f := F.W.ι) (sY := sX) rfl F.cover F.V F.index F.subordinate
local notation "S" => supportComplex (j := F.W.ι) (sX := sX) rfl F.V F.cover F.index F.subordinate

/-- The complement cochain in total degree three. -/
def totalPrimitive : (B).totObj 3 :=
  (B).totSingle (rfl : 2 + 1 = 3) F.primitive

theorem totalPrimitive_two : F.totalPrimitive 2 1 ⟨rfl⟩ = F.primitive := rfl

theorem totalPrimitive_other (p q : ℕ) (h : PLift (p + q = 3)) (hp : p ≠ 2) :
    F.totalPrimitive p q h = 0 :=
  (B).totSingle_ne_p _ _ h hp

variable [CharZero K] [IsLocallyNoetherian X]

/-- The ambient cocycle pulls back to the differential of this specific primitive. -/
theorem totalPrimitive_d : (B).totD 3 F.totalPrimitive = (P).f 4 F.total := by
  refine single_d (B) F.primitive _ F.primitive_vertical F.primitive_horizontal ?_
  intro p q h h₂ h₃
  change CycleQ2RelativeHodgePullback.pull (f := F.W.ι) (t := sX) rfl F.cover.open_ F.V.open_
    F.index F.subordinate p q (F.total p q h) = 0
  erw [F.total_other p q h h₂ h₃, map_zero]

/-- The concrete cocycle before quotienting by supported boundaries. -/
def pair : (S).obj 4 := (F.total, F.totalPrimitive)

theorem pair_closed : (S).d 4 F.pair = 0 :=
  Prod.ext F.total_closed (sub_eq_zero.mpr F.totalPrimitive_d.symm)

/-- The supported class on the atlas and its punctured refinement. -/
def pairClass : (S).H 4 := (S).mkH 4 F.pair F.pair_closed

theorem forget_pairClass :
    (KComplex.fibProj (P)).mapH 4 F.pairClass =
      (cechDeRhamComplex sX F.V).mkH 4 F.total F.total_closed := rfl

variable (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover F.W.toScheme))

/-- The same supported class in the cover-independent group. -/
def globalClass : H_dR_support (j := F.W.ι) (sX := sX) rfl hX hW 4 :=
  H_dR_support_equiv (j := F.W.ι) (sX := sX) rfl hX hW F.V F.cover F.index F.subordinate 4
    F.pairClass

/-- Its ordinary image has the original filtered representative on the ambient cover. -/
theorem forget_globalClass :
    H_dR_support_to_H_dR (j := F.W.ι) (sX := sX) rfl hX hW 4 (F.globalClass hX hW) =
      H_dR_equiv sX hX F.V 4 ((cechDeRhamComplex sX F.V).mkH 4 F.total F.total_closed) :=
  H_dR_support_to_H_dR_equiv (j := F.W.ι) (sX := sX) rfl hX hW F.V F.cover
    F.index F.subordinate 4 F.pairClass

end CycleQ2IncidenceSupported.Atlas

/-!
## The primitive on each punctured chart

Restricting the complement cochain to the two principal opens in a
chart gives the ordered logarithmic symbol. The two paths of restriction
send the ambient equations to the same sections on each intersection.
-/

noncomputable section

namespace CycleQ2IncidenceSupported.Atlas

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2MarkedFilteredPullback (pullRow)

variable {K : Type} [Field K] {X : Scheme.{0}} [X.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} (F : Atlas sX) (CW : FinAffineCover F.W.toScheme)

local notation "D" => affineIntersectionCoverSystem F.V
local notation "E" => AffineOpenCoverSystem.complementSystem (D) F.W CW
local notation "J" => finiteAffineSupportInclusion F.V F.W CW
local notation "sW" => F.W.ι ≫ sX

variable (U : LowerSet (AffineIntersectionIndex.{0} F.V.m))
local notation "sU" => Scheme.Opens.ι (AffineOpenCoverSystem.open_ (D) U) ≫ sX
local notation "sE" => Scheme.Opens.ι (AffineOpenCoverSystem.open_ (E) U) ≫ sX

theorem chart_le_W : (E).open_ U ≤ F.W := inf_le_left

local notation "g" => X.homOfLE (F.chart_le_W CW U)
local notation "j" => X.homOfLE (AffineOpenCoverSystem.Inclusion.open_le (J) U)

theorem chart_over : (g) ≫ (sW) = (sE) := by
  rw [← Category.assoc, Scheme.homOfLE_ι]

variable {U} {i : Fin F.V.m} (hi : U ≤ affineChartLabel F.V i)
    (hU : IsAffineOpen ((affineIntersectionCoverSystem F.V).open_ U))

local notation "C" => principalCover sX F.I F.V F.W CW F.chart F.complement hi hU
local notation "G" => atlasGenerators sX F.I F.V F.W F.chart i
local notation "eqns" => equations sX F.I F.V F.W F.chart hi
local notation "hj" => inclusion_over sX F.V F.W CW (U := U)
local notation "ht" => equations_range sX F.I F.V F.W CW F.chart F.complement hi
local notation "hT" => regularImmersion_isAffineOpen_top hU

theorem chart_cover_le (a : Fin 2) :
    (C).open_ a ≤ (g) ⁻¹ᵁ F.cover.open_ (F.idx i a) := by
  rw [cover_open, index_idx, choice_idx]
  intro x hx
  change (j) x ∈ ((D).open_ U).toScheme.basicOpen (secToΓ (sU) ⊤ ((eqns) a)) at hx
  rw [equations, atlasModelGenerators_restrict, Function.comp_apply, openTopSectionMap_basicOpen] at hx
  change ((D).open_ U).ι ((j) x) ∈ F.domain i a at hx
  change F.W.ι ((g) x) ∈ F.domain i a
  rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι] at hx ⊢
  exact hx

private theorem chart_section {M : X.Opens} {N : F.W.toScheme.Opens}
    {P : ((E).open_ U).toScheme.Opens} (h : M ≤ F.V.open_ i)
    (hN : N ≤ F.W.ι ⁻¹ᵁ M) (hP : P ≤ (g) ⁻¹ᵁ N) (a : Fin 2) :
    secPullback (F.chart_over CW U) hP
        (secPullback (f := F.W.ι) (sY := sX) rfl hN (secRes sX h ((G) a))) =
      secRes (sE) (le_top : P ≤ ⊤) (regularImmersionPairGenerators (hj) (eqns) a) := by
  rw [equations, atlasModelGenerators_restrict, regularImmersionPairGenerators,
    Function.comp_apply]
  change (X.presheaf.map (homOfLE h).op ≫ F.W.ι.appLE M N hN ≫ (g).appLE N P hP).hom ((G) a) =
    (((D).open_ U).ι.appLE (F.V.open_ i) ⊤ _ ≫ (j).appLE ⊤ ⊤ _ ≫
      ((E).open_ U).toScheme.presheaf.map (homOfLE (le_top : P ≤ ⊤)).op).hom ((G) a)
  rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
  let hUV := (OrderHomClass.mono (D).open_ hi).trans (affineIntersection_open_chart F.V i).le
  have he := Scheme.Hom.appLE_comp_appLE (j) ((D).open_ U).ι (F.V.open_ i) ⊤ P
    (fun x _ ↦ hUV x.property) (le_preimage_top _ P)
  exact congrArg (fun φ ↦ φ.hom ((G) a)) ((appLE_of_hom_eq (Scheme.homOfLE_ι X (F.chart_le_W CW U))
    (F.V.open_ i) P _).trans (he.trans (appLE_of_hom_eq
      (Scheme.homOfLE_ι X ((J).open_le U)) (F.V.open_ i) P _)).symm)

private theorem edge_chart {M : X.Opens} {a b : Fin 2} (ha : M ≤ F.domain i a)
    (hb : M ≤ F.domain i b) {l k : Fin F.cover.m}
    (hl : M ≤ F.domain (F.index l) (F.choice l))
    (hk : M ≤ F.domain (F.index k) (F.choice k))
    (el : l = F.idx i a) (ek : k = F.idx i b) :
    F.edge hl hk = regularImmersionTheta (K := K)
      ![inverseChoice sX (t := G) ha, inverseChoice sX (t := G) hb] := by
  subst l k
  simp only [index_idx, choice_idx]
  exact F.edge_same ha hb

variable [CharZero K]

/-- Restriction along the two principal opens preserves the order and
normalization of the logarithmic symbol on every chart intersection. -/
theorem primitive_symbol :
    pullRow (F.chart_over CW U) (C) F.cover (F.idx i) (F.chart_cover_le CW hi hU)
        2 1 F.primitive =
      (symbol (hj) (hT) (eqns) (ht)).val := by
  apply funext
  intro (α : Fin 2 → Fin 2)
  let β := F.idx i ∘ α
  have ha (k : Fin 2) : F.ambient β ≤ F.domain i (α k) := by
    have h : F.ambient β ≤ F.domain (F.index (F.idx i (α k))) (F.choice (F.idx i (α k))) :=
      F.ambient_le β k
    rwa [index_idx, choice_idx] at h
  let H := CycleQ2RelativeHodgePullback.inter_le (C).open_ F.cover.open_ (F.idx i)
    (F.chart_cover_le CW hi hU) α
  let u := logarithmicCechUnit (sE) (C) (regularImmersionPairGenerators (hj) (eqns))
    (regularImmersionPairGenerators_isUnit (hj) (hT) (eqns) (ht)) α
  change deRhamMap (secPullback (F.chart_over CW U) H) 2
    (deRhamMap (secPullback (f := F.W.ι) (sY := sX) rfl (F.cover_inter β).le) 2
      (F.edge (F.ambient_le β 0) (F.ambient_le β 1))) = regularImmersionTheta (K := K) u
  let f := secPullback (f := F.W.ι) (sY := sX) rfl (F.cover_inter β).le
  let d := secPullback (F.chart_over CW U) H
  refine (congrArg (fun x ↦ deRhamMap d 2 (deRhamMap f 2 x))
    (F.edge_chart (ha 0) (ha 1) (F.ambient_le β 0) (F.ambient_le β 1) rfl rfl)).trans ?_
  refine (congrArg (deRhamMap d 2) (regularImmersionTheta_map f _)).trans ?_
  refine (regularImmersionTheta_map d _).trans ?_
  apply congrArg (regularImmersionTheta (K := K))
  funext k
  have he : ![inverseChoice sX (t := G) (ha 0), inverseChoice sX (t := G) (ha 1)] k =
      inverseChoice sX (t := G) (ha k) := by fin_cases k <;> rfl
  refine (congrArg (fun x ↦ Units.map d.toMonoidHom (Units.map f.toMonoidHom x)) he).trans ?_
  apply Units.ext
  change secPullback (F.chart_over CW U) H
      (secPullback (f := F.W.ι) (sY := sX) rfl (F.cover_inter β).le
        (inverseChoice sX (t := G) (ha k) : Sec sX _)) = (u k : Sec (sE) _)
  refine (congrArg (fun x ↦ d (f x)) (inverseChoice_val sX (t := G) (ha k)
    ((ha k).trans (F.domain_le i (α k))))).trans ?_
  refine (F.chart_section CW hi _ _ _ _).trans ?_
  exact (logarithmicCechUnit_val (sE) (C) _ _ α k).symm

end CycleQ2IncidenceSupported.Atlas
end

#print axioms CycleQ2IncidenceSupported.Atlas.primitive_symbol

/-!
## Restricting the supported representative to an atlas chart

Use the single affine open and its two principal complement opens as
the target pair of covers. The ambient component of the representative
pulls back to zero there. Its complement component pulls back to the
ordered symbol, giving the positive normalized supported class.
-/

noncomputable section

namespace CycleQ2IncidenceSupported.Atlas

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2MarkedFilteredPullback (pullRow)

variable {K : Type} [Field K]

section Support

variable {X Y X' Y' : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated]
    [X'.IsSeparated] [Y'.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sX' : X' ⟶ Spec (CommRingCat.of K)} {sY' : Y' ⟶ Spec (CommRingCat.of K)}
    {j : Y ⟶ X} {j' : Y' ⟶ X'} (hj : j ≫ sX = sY) (hj' : j' ≫ sX' = sY')
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hX' : Nonempty (FinAffineCover X')) (hY' : Nonempty (FinAffineCover Y'))
    (A : FinAffineCover X) (B : FinAffineCover Y)
    (A' : FinAffineCover X') (B' : FinAffineCover Y')
    (ρ : Fin B.m → Fin A.m) (hρ : ∀ i, B.open_ i ≤ j ⁻¹ᵁ A.open_ (ρ i))
    (σ : Fin B'.m → Fin A'.m) (hσ : ∀ i, B'.open_ i ≤ j' ⁻¹ᵁ A'.open_ (σ i))
    (f : KChainMap (cechDeRhamComplex sX A) (cechDeRhamComplex sX' A'))
    (g : KChainMap (cechDeRhamComplex sY B) (cechDeRhamComplex sY' B'))
    (hsq : (pullbackChainMap hj' B' A' σ hσ).comp f = g.comp (pullbackChainMap hj B A ρ hρ))

private theorem supportMap_symbol
    (x : (cechDeRhamComplex sX A).obj 4) (y : (cechDeRhamComplex sY B).obj 3)
    (hc : (supportComplex hj A B ρ hρ).d 4 (x, y) = 0)
    (θ : ClosedCech sY' B' 2 1) (hx : f.f 4 x = 0) (hy : g.f 3 y = θ.toTotal) :
    supportMapOfCovers hj hj' hX hY hX' hY' A B A' B' ρ hρ σ hσ f g hsq 4
      (H_dR_support_equiv hj hX hY A B ρ hρ 4
        ((supportComplex hj A B ρ hρ).mkH 4 (x, y) hc)) =
      θ.toSupportClass hj' hX' hY' A' B' σ hσ (n := 4) rfl := by
  refine Eq.trans ?_ (θ.toSupportClass_eq hj' hX' hY' A' B' σ hσ (n := 4) rfl).symm
  change H_dR_support_equiv hj' hX' hY' A' B' σ hσ 4
    ((KComplex.fibMap f g hsq).mapH 4
      ((H_dR_support_equiv hj hX hY A B ρ hρ 4).symm
        (H_dR_support_equiv hj hX hY A B ρ hρ 4 _))) = _
  rw [LinearEquiv.symm_apply_apply]
  apply congrArg (H_dR_support_equiv hj' hX' hY' A' B' σ hσ 4)
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1
  apply Subtype.ext
  exact Prod.ext hx hy

omit [Y.IsSeparated] [Y'.IsSeparated] in
private theorem pullback_single {φ : Y' ⟶ Y} (hφ : φ ≫ sY = sY')
    (r : Fin B'.m → Fin B.m) (hr : ∀ i, B'.open_ i ≤ φ ⁻¹ᵁ B.open_ (r i))
    (w : cechObj sY B.open_ 2 1) (θ : ClosedCech sY' B' 2 1)
    (hw : pullRow hφ B' B r hr 2 1 w = θ.val) :
    (pullbackChainMap hφ B' B r hr).f 3
      ((cechDeRhamBicomplex sY B).totSingle (rfl : 2 + 1 = 3) w) = θ.toTotal := by
  funext p q h α
  change deRhamMap _ p ((cechDeRhamBicomplex sY B).totSingle (rfl : 2 + 1 = 3) w
    p q h (r ∘ α)) = (cechDeRhamBicomplex sY' B').totSingle (rfl : 2 + 1 = 3) θ.val p q h α
  have hd : p + q = 3 := h.down
  by_cases hp : p = 2
  · subst p
    obtain rfl : q = 1 := by omega
    exact congrFun hw α
  · simp only [KBicomplex.totSingle, dite_eq_right_iff.mpr (fun h ↦ (hp h).elim)]
    exact map_zero _

end Support

variable {X : Scheme.{0}} [X.IsSeparated] {sX : X ⟶ Spec (CommRingCat.of K)}
    (F : Atlas sX) (CW : FinAffineCover F.W.toScheme)
    (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover F.W.toScheme))
    (i : Fin F.V.m)

local notation "D" => affineIntersectionCoverSystem F.V
local notation "E" => AffineOpenCoverSystem.complementSystem (D) F.W CW
local notation "J" => finiteAffineSupportInclusion F.V F.W CW
local notation "label" => affineChartLabel F.V i
local notation "sU" => Scheme.Opens.ι (AffineOpenCoverSystem.open_ (D) (label)) ≫ sX
local notation "sE" => Scheme.Opens.ι (AffineOpenCoverSystem.open_ (E) (label)) ≫ sX
local notation "sW" => F.W.ι ≫ sX
local notation "A" => singleOpenCover (affineChartLabel_isAffine_top F.V i)

theorem chartAmbient_le (a : Fin (A).m) :
    (A).open_ a ≤ ((D).open_ (label)).ι ⁻¹ᵁ F.V.open_ i :=
  fun x _ ↦ (affineIntersection_open_chart F.V i).le x.property

def chartAmbientMap :
    KChainMap (cechDeRhamComplex sX F.V) (cechDeRhamComplex (sU) (A)) :=
  pullbackChainMap (f := ((D).open_ (label)).ι) (sY := sX) rfl (A) F.V (fun _ ↦ i)
    (F.chartAmbient_le i)

private theorem total_const [CharZero K] [IsLocallyNoetherian X]
    (p q : ℕ) (h : PLift (p + q = 4)) : F.total p q h (fun _ ↦ i) = 0 := by
  have hd := h.down
  by_cases hp : p = 2
  · subst p
    obtain rfl : q = 2 := by omega
    exact F.twoForms_const i
  by_cases hp' : p = 3
  · subst p
    obtain rfl : q = 1 := by omega
    exact F.threeForms_const i
  exact congrFun (F.total_other p q h hp hp') _

theorem chartAmbientMap_total [CharZero K] [IsLocallyNoetherian X] :
    (F.chartAmbientMap i).f 4 F.total = 0 := by
  funext p q h α
  change deRhamMap _ p (F.total p q h (fun _ ↦ i)) = 0
  rw [F.total_const]
  exact map_zero _

theorem chartAffine : IsAffineOpen ((D).open_ (label)) := by
  change IsAffineOpen (finiteBasisOpen (affineIntersectionHom F.V) (label))
  rw [affineIntersection_open_chart]
  exact F.V.isAffine i

local notation "hi" => (le_rfl : (label) ≤ (label))
local notation "hT" => affineChartLabel_isAffine_top F.V i
local notation "B" => principalCover sX F.I F.V F.W CW F.chart F.complement (hi) (F.chartAffine i)
local notation "ιEU" => X.homOfLE (AffineOpenCoverSystem.Inclusion.open_le (J) (label))
local notation "hιEU" => inclusion_over sX F.V F.W CW (U := (label))
local notation "hιW" => (rfl : F.W.ι ≫ sX = (sW))
local notation "t" => equations sX F.I F.V F.W F.chart (hi)
local notation "ht" => equations_range sX F.I F.V F.W CW F.chart F.complement (hi)

def chartComplementMap :
    KChainMap (cechDeRhamComplex (sW) F.cover) (cechDeRhamComplex (sE) (B)) :=
  pullbackChainMap (F.chart_over CW (label)) (B) F.cover (F.idx i)
    (F.chart_cover_le CW (hi) (F.chartAffine i))

theorem chart_square :
    (pullbackChainMap (hιEU) (B) (A) (fun _ ↦ 0) (fun _ ↦ le_preimage_top (ιEU) _)).comp
        (F.chartAmbientMap i) =
      (F.chartComplementMap CW i).comp
        (pullbackChainMap (f := F.W.ι) (sY := sX) (hιW) F.cover F.V F.index F.subordinate) := by
  unfold chartAmbientMap chartComplementMap
  erw [pullbackChainMap_comp, pullbackChainMap_comp]
  refine pullbackChainMap_congr ?_ _ _ _ _ ?_ _ _
  · rw [Scheme.homOfLE_ι, Scheme.homOfLE_ι]
  · funext a
    exact (F.index_idx i a).symm

variable [CharZero K] [IsLocallyNoetherian X]

omit [IsLocallyNoetherian X] in
theorem chartComplementMap_totalPrimitive :
    (F.chartComplementMap CW i).f 3 F.totalPrimitive =
      (symbol (hιEU) (hT) (t) (ht)).toTotal :=
  pullback_single F.cover (B) (F.chart_over CW (label)) (F.idx i)
    (F.chart_cover_le CW (hi) (F.chartAffine i)) F.primitive _
    (F.primitive_symbol CW (hi) (F.chartAffine i))

attribute [local irreducible] H_dR H_dR_equiv H_dR_support H_dR_support_equiv

/-- On the singleton ambient chart and the principal cover of its complement,
the explicit pullback of the supported representative recovers the normalized
chart class of the original atlas. -/
theorem localRestriction :
    supportMapOfCovers (j₁ := F.W.ι) (sX₁ := sX) (hιW) (hιEU) hX hW
      ⟨(D).cover (label)⟩ ⟨(E).cover (label)⟩ F.V F.cover (A) (B)
      F.index F.subordinate (fun _ ↦ 0) (fun _ ↦ le_preimage_top (ιEU) _)
      (F.chartAmbientMap i) (F.chartComplementMap CW i) (F.chart_square CW i) 4
      (F.globalClass hX hW) =
      atlasLocalClass sX F.I F.V F.W CW F.chart F.complement i := by
  refine (supportMap_symbol (j := F.W.ι) (sX := sX) (hιW) (hιEU) hX hW
    ⟨(D).cover (label)⟩ ⟨(E).cover (label)⟩ F.V F.cover (A) (B)
    F.index F.subordinate (fun _ ↦ 0) (fun _ ↦ le_preimage_top (ιEU) _)
    (F.chartAmbientMap i) (F.chartComplementMap CW i) (F.chart_square CW i)
    F.total F.totalPrimitive F.pair_closed (symbol (hιEU) (hT) (t) (ht))
    (F.chartAmbientMap_total i) (F.chartComplementMap_totalPrimitive CW i)).trans ?_
  exact localRegularImmersionClassOn_congr (hιEU) (hT) (t)
    (atlasModelGenerators sX F.I F.V F.W F.chart i) (ht)
    (atlasModelGenerators_complement sX F.I F.V F.W CW F.chart F.complement i)
    ⟨(D).cover (label)⟩ ⟨(E).cover (label)⟩
    (atlasModelGenerators_restrict sX F.I F.V F.W F.chart i (hi))

end CycleQ2IncidenceSupported.Atlas
end

#print axioms CycleQ2IncidenceSupported.Atlas.localRestriction

/-!
## Detecting the supported atlas class on its affine charts

Purity below degree four gives uniqueness of the glued supported class.
Consequently the normalized restrictions identify the entire pair, and
the ordinary image is represented by its two filtered rows.
-/

noncomputable section

namespace CycleQ2IncidenceSupported.Atlas

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2FilteredCup (FiltrationTwo)

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [X.IsSeparated]
  [IsLocallyNoetherian X] {sX : X ⟶ Spec (CommRingCat.of K)} (F : Atlas sX)
  (CW : FinAffineCover F.W.toScheme)
  (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover F.W.toScheme))
  (h : ∀ i, finiteAffineSupportRestrict F.V F.W CW sX hX hW 4 i (F.globalClass hX hW) =
    atlasLocalClass sX F.I F.V F.W CW F.chart F.complement i)

include h

/-- Local normalization detects the supported class before forgetting support. -/
theorem globalClass_eq :
    F.globalClass hX hW = atlasFundamentalClass sX F.I F.V F.W CW F.chart F.complement hX hW :=
  (existsUnique_gluedSupportClass sX F.V F.W CW hX hW 4
    (atlas_purity sX F.I F.V F.W CW F.chart F.complement)
    (atlasLocalClass sX F.I F.V F.W CW F.chart F.complement)
    (atlasLocalClass_compatible sX F.I F.V F.W CW F.chart F.complement)).unique h
      (atlasFundamentalClass_restrict sX F.I F.V F.W CW F.chart F.complement hX hW)

/-- The actual atlas class has the explicit two-row representative. -/
theorem forget_atlasFundamentalClass :
    H_dR_support_to_H_dR (j := F.W.ι) (sX := sX) rfl hX hW 4
        (atlasFundamentalClass sX F.I F.V F.W CW F.chart F.complement hX hW) =
      H_dR_equiv sX hX F.V 4 ((cechDeRhamComplex sX F.V).mkH 4 F.total F.total_closed) := by
  erw [← F.globalClass_eq CW hX hW h]
  exact F.forget_globalClass hX hW

/-- A filtered lift in the form used by the ordinary cup calculation. -/
theorem filtered_atlasFundamentalClass :
    ∃ (z : (cechDeRhamBicomplex sX F.V).totObj 4)
      (hz : (cechDeRhamBicomplex sX F.V).totD 4 z = 0),
      FiltrationTwo sX F.V z ∧ H_dR_equiv sX hX F.V 4
        ((cechDeRhamComplex sX F.V).mkH 4 z hz) =
      H_dR_support_to_H_dR (j := F.W.ι) (sX := sX) rfl hX hW 4
        (atlasFundamentalClass sX F.I F.V F.W CW F.chart F.complement hX hW) :=
  ⟨F.total, F.total_closed, F.total_filtered, (F.forget_atlasFundamentalClass CW hX hW h).symm⟩

end CycleQ2IncidenceSupported.Atlas

/-!
## Binding the normalized supported cocycle to the atlas

Choose the two principal opens over each ambient chart. The supported
map computed on these covers is the restriction in the finite gluing
construction. Thus the normalized formula identifies the actual class
on every chart of the chosen atlas.
-/

noncomputable section

namespace CycleQ2IncidenceSupported.Atlas

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham

variable {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [X.IsSeparated] [IsLocallyNoetherian X]
    {sX : X ⟶ Spec (CommRingCat.of K)}
    (F : Atlas sX) (CW : FinAffineCover F.W.toScheme)
    (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover F.W.toScheme))
    (i : Fin F.V.m)

local notation "D" => affineIntersectionCoverSystem F.V
local notation "E" => AffineOpenCoverSystem.complementSystem (D) F.W CW
local notation "J" => finiteAffineSupportInclusion F.V F.W CW
local notation "label" => affineChartLabel F.V i
local notation "A" => singleOpenCover (affineChartLabel_isAffine_top F.V i)
local notation "hi" => (le_rfl : (label) ≤ (label))
local notation "B" => principalCover sX F.I F.V F.W CW F.chart F.complement (hi) (F.chartAffine i)
local notation "ιEU" => X.homOfLE (AffineOpenCoverSystem.Inclusion.open_le (J) (label))

def chartPair : PairCover (ιEU) :=
  ⟨(A), (B), fun _ ↦ 0, fun _ ↦ le_preimage_top (ιEU) _⟩

def fullPair : PairCover F.W.ι :=
  ⟨F.V, F.cover, F.index, F.subordinate⟩

def chartMap : PairCover.Map (F.chartPair CW i) F.fullPair ((D).open_ (label)).ι
    (X.homOfLE (F.chart_le_W CW (label))) :=
  ⟨fun _ ↦ i, F.idx i, F.chartAmbient_le i, F.chart_cover_le CW (hi) (F.chartAffine i),
    funext fun a ↦ (F.index_idx i a).symm⟩

/-- The normalized symbol is the canonical restriction of the global pair. -/
theorem chart_restriction :
    finiteAffineSupportRestrict F.V F.W CW sX hX hW 4 i (F.globalClass hX hW) =
      atlasLocalClass sX F.I F.V F.W CW F.chart F.complement i := by
  have hD : (D).open_ ⊤ = ⊤ := affineIntersection_open_top F.V
  have hE : (E).open_ ⊤ = F.W := by
    change F.W ⊓ (D).open_ ⊤ = F.W
    rw [hD, inf_top_eq]
  have h := (J).global_restrict_eq_map sX (le_top : (label) ≤ ⊤) F.W hD hE hX hW
    (F.chart_le_W CW (label)) (F.chartMap CW i) 4
  have ht := LinearMap.congr_fun h (F.globalClass hX hW)
  have hl := F.localRestriction CW hX hW i
  unfold finiteAffineSupportRestrict finiteAffineGlobalSupportEquiv
  unfold PairCover.Map.map PairCover.equiv PairCover.Map.chain chartMap fullPair chartPair at ht
  unfold supportMapOfCovers chartAmbientMap chartComplementMap at hl
  exact ht.trans hl

end CycleQ2IncidenceSupported.Atlas
end
#print axioms CycleQ2IncidenceSupported.Atlas.chart_restriction

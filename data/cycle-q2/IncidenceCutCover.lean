import Proposal.IncidenceCutLocal

/-!
# A common cover for a cut and its point classes

On the complement intersect all the prescribed families. On the ambient
scheme choose small affine neighborhoods which separate the finitely
many exceptional points. Each point class uses its central chart whenever
that chart contains the neighborhood.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham

namespace CycleQ2IncidencePointSupport

variable {X : Scheme.{0}} {ι : Type} [Fintype ι] [Nonempty ι]
  (T : Charts X) (D : ι → Charts X) (d : ∀ i, Fin (D i).U.m) (W : X.Opens)
  (ht : W ≤ ⨆ a, T.V a) (hd : ∀ i, W ≤ ⨆ a, (D i).V a)

private theorem inter_mem {J : Type} [Finite J] {x : X}
    (V : J → X.Opens) (h : ∀ j, x ∈ V j) : x ∈ ⨅ j, V j := by
  let P : X.Opens := ⟨⋂ j, (V j : Set X), isOpen_iInter_of_finite fun j ↦ (V j).isOpen⟩
  have hP : P ≤ ⨅ j, V j := le_iInf fun j _ hy ↦ Set.mem_iInter.mp hy j
  exact hP (Set.mem_iInter.mpr h)

private theorem choose_central (U : FinAffineCover X) (j : Fin U.m) (P : X.Opens)
    (hp : ∃ a, P ≤ U.open_ a) :
    ∃ a, P ≤ U.open_ a ∧ (P ≤ U.open_ j → a = j) := by
  by_cases h : P ≤ U.open_ j
  · exact ⟨j, h, fun _ ↦ rfl⟩
  obtain ⟨a, ha⟩ := hp
  exact ⟨a, ha, fun e ↦ (h e).elim⟩

include ht hd in
/-- Subordinate the ambient refinement to any local condition which
persists on small enough opens. The excluded set may contain other
points of the same projection fibers. -/
theorem common_cover [X.IsSeparated] (hfin : {x : X | x ∉ W}.Finite)
    (hcl : ∀ x : X, x ∉ W → IsClosed ({x} : Set X))
    (C : ∀ a : Fin T.U.m, ∀ P : X.Opens, P ≤ T.U.open_ a → Prop)
    (hl : ∀ x : X, ∃ a, x ∈ T.U.open_ a ∧ ∃ N : X.Opens, x ∈ N ∧
      ∀ P : X.Opens, P ≤ N → ∀ h : P ≤ T.U.open_ a, C a P h) :
    ∃ (B : Charts X) (r : PairRefinement T B) (σ : ∀ i, PairRefinement (D i) B),
      B.Separating ∧
      (∀ j, C (r.ambient.index j) (B.U.open_ j) (r.ambient.le_open j)) ∧
      (∀ i j, B.U.open_ j ≤ (D i).U.open_ (d i) → (σ i).ambient.index j = d i) := by
  classical
  choose a ha h using hl
  choose N hN hn using h
  have hD (x : X) (i : ι) : ∃ b, x ∈ (D i).U.open_ b :=
    Opens.mem_iSup.mp (by rw [(D i).U.covers]; trivial)
  choose b hb using hD
  let M (x : X) := N x ⊓ ⨅ i, (D i).U.open_ (b x i)
  obtain ⟨P, he, hP⟩ := PointCover.exists_subordinate T.U W hfin hcl a ha M
    (fun x ↦ ⟨hN x, inter_mem _ (hb x)⟩)
  let U := P.cover
  have hp (i : ι) (j : Fin U.m) : ∃ l, U.open_ j ≤ (D i).U.open_ l :=
    ⟨b (P.center j) i, (hP j).trans (inf_le_right.trans (iInf_le _ i))⟩
  choose l hl heq using fun i j ↦ choose_central (D i).U (d i) (U.open_ j) (hp i j)
  let L := Fin U.m × Fin T.n × (∀ i, Fin (D i).n)
  let e := (Fintype.equivFin L).symm
  let V (k : Fin (Fintype.card L)) :=
    U.open_ (e k).1 ⊓ T.V (e k).2.1 ⊓ ⨅ i, (D i).V ((e k).2.2 i)
  let B : Charts X := {
    U := U
    n := Fintype.card L
    V := V
    affine k := ((U.isAffine _).inf (T.affine _)).inf (IsAffineOpen.iInf
      fun i ↦ (D i).affine _)
    r := fun k ↦ (e k).1
    le _ := inf_le_left.trans inf_le_left }
  let r : PairRefinement T B :=
    ⟨P.refines, fun k ↦ (e k).2.1, fun _ ↦ inf_le_left.trans inf_le_right⟩
  let σ (i) : PairRefinement (D i) B :=
    ⟨⟨l i, hl i⟩, fun k ↦ (e k).2.2 i, fun _ ↦ inf_le_right.trans (iInf_le _ i)⟩
  have hW : W ≤ ⨆ k, V k := by
    intro x hx
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (show x ∈ ⨆ j, U.open_ j by rw [U.covers]; trivial)
    obtain ⟨u, hu⟩ := Opens.mem_iSup.mp (ht hx)
    choose v hv using fun i ↦ Opens.mem_iSup.mp (hd i hx)
    refine Opens.mem_iSup.mpr ⟨e.symm (j, u, v), ?_⟩
    unfold V
    rw [Equiv.apply_symm_apply]
    exact ⟨⟨hj, hu⟩, inter_mem _ hv⟩
  refine ⟨B, r, σ, fun i j hij ↦ (P.overlap i j hij).trans hW, ?_, heq⟩
  intro j
  change C (P.refines.index j) (P.cover.open_ j) _
  generalize_proofs hle
  revert hle
  rw [he]
  exact hn _ _ ((hP j).trans inf_le_left)

end CycleQ2IncidencePointSupport

namespace CycleQ2IncidencePointSupport

open CycleQ2IncidenceSupported.Triple (Labels)
open CycleQ2IncidenceSupported.Triple.Labels (prefixForm)

variable {K : Type} [Field K] {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of K)}
  {D B : Charts X} {ω : deRhamSec sX ⊤ 1} {y : Cocycle sX D 4}

/-- The presentation of the negative point residue on one chosen chart. -/
structure Sheet (ω : deRhamSec sX ⊤ 1) (y : Cocycle sX D 4) where
  d : Fin D.U.m
  t : Fin 3 → Sec sX (D.U.open_ d)
  w : Sec sX (D.U.open_ d)
  ρ : Labels (W := D.pieces (D.U.open_ d)) (fun _ ↦ inf_le_left) t
  eq : D.residue y.w y.v d =
    -prefixForm (deRhamSecRes sX le_top 1 ω) (fun _ ↦ inf_le_left) (ρ.symbol w)

namespace Sheet

variable (g : Sheet ω y) (P : X.Opens)

def misses : Prop :=
  P ≤ ⨆ j, D.V j ∨ ∃ h : P ≤ D.U.open_ g.d,
    secRes sX h g.w ∈ Ideal.span (Set.range (secRes sX h ∘ g.t))

def selects (I : Ideal (Sec sX P)) : Prop :=
  ∃ h : P ≤ D.U.open_ g.d, I = Ideal.span (Set.range (secRes sX h ∘ g.t)) ∧
    secRes sX h g.w - 1 ∈ I

variable (σ : PairRefinement D B) (j : Fin B.U.m)

theorem vanishes [X.IsSeparated]
    (hd : B.U.open_ j ≤ D.U.open_ g.d → σ.ambient.index j = g.d)
    (h : g.misses (B.U.open_ j)) :
    (B.localComplex sX 4 j).mkH 2 (σ.localize y j) (σ.localize_closed y j) = 0 := by
  rcases h with h | ⟨hle, h⟩
  · rw [← σ.residueMap_transport]
    exact σ.residueMap_zero_of_le y j h
  specialize hd hle
  rcases g with ⟨d, t, w, ρ, e⟩
  change σ.ambient.index j = d at hd
  subst d
  exact σ.zero_of_weight y j ω ρ w e h

end Sheet
end CycleQ2IncidencePointSupport

namespace CycleQ2IncidenceSupported.Hyperplane

open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold)
open CycleQ2HodgeBoundaryPencil (linearOpen)
open CycleQ2IncidencePointSupport

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [X.IsSeparated]
  [IsLocallyNoetherian X] {sX : X ⟶ Spec (CommRingCat.of K)}
  {U : FinAffineCover X} (F : Atlas sX) (ν : Refinement F.V U)
  {φ : CoeffRing →+* K} (q : X ⟶ threefold φ) (ω : deRhamSec sX ⊤ 1)
  (A : Fin U.m → Fin 4 → K) (hA : ∀ i, U.open_ i ≤ q ⁻¹ᵁ linearOpen φ (A i))
  (b : Fin 4 → K)

local notation "G" => ofLinear q ω U A hA b
local notation "T" => charts (G) F ν
local notation "z" => cupCocycle (G) F ν

def cutIdeal (a : Fin U.m) (P : X.Opens) (h : P ≤ U.open_ a) : Ideal (Sec sX P) :=
  Ideal.span (Set.range (secRes sX h ∘ cutTuple q A hA b F ν a))

theorem residue_of_selects {B D : Charts X} {y : Cocycle sX D 4}
    (r : PairRefinement (T) B) (σ : PairRefinement D B) (g : Sheet ω y) (j : Fin B.U.m)
    (hd : B.U.open_ j ≤ D.U.open_ g.d → σ.ambient.index j = g.d)
    (h : g.selects (B.U.open_ j)
      (cutIdeal F ν q A hA b (r.ambient.index j) _ (r.ambient.le_open j))) :
    -B.residueMap sX 4 j (r.transport (z)).supported =
      (B.localComplex sX 4 j).mkH 2 (σ.localize y j) (σ.localize_closed y j) := by
  obtain ⟨hle, e, hw⟩ := h
  specialize hd hle
  rw [e] at hw
  rcases g with ⟨d, t, w, ρ, he⟩
  change σ.ambient.index j = d at hd
  subst d
  exact residue_at_cut F ν q ω A hA b r σ y j ρ w he e hw

variable {ι : Type} [Fintype ι] [Nonempty ι] {D : ι → Charts X}
  {y : ∀ i, Cocycle sX (D i) 4} (g : ∀ i, Sheet ω (y i)) (pt : ι ↪ X)

/-- A neighborhood criterion for the sum of the point residues.
Only the equations near each selected point enter the comparison. -/
theorem exists_residue_cover (W : X.Opens)
    (hfin : {x : X | x ∉ W}.Finite)
    (hcl : ∀ x : X, x ∉ W → IsClosed ({x} : Set X))
    (ht : W ≤ ⨆ a, (T).V a) (hd : ∀ i, W ≤ ⨆ a, (D i).V a)
    (hsupp : ∀ x : X, x ∉ ⨆ a, (T).V a → ∃ i, pt i = x)
    (hoff : ∀ i (x : X), x ≠ pt i → ∃ N : X.Opens, x ∈ N ∧
      ∀ P : X.Opens, P ≤ N → (g i).misses P)
    (hon : ∀ i, ∃ a, pt i ∈ U.open_ a ∧ ∃ N : X.Opens, pt i ∈ N ∧
      ∀ P : X.Opens, P ≤ N → ∀ h : P ≤ U.open_ a,
        (g i).selects P (cutIdeal F ν q A hA b a P h)) :
    ∃ (B : Charts X) (r : PairRefinement (T) B) (σ : ∀ i, PairRefinement (D i) B),
      B.Separating ∧ ∀ j, -B.residueMap sX 4 j (r.transport (z)).supported =
        ∑ i, (B.localComplex sX 4 j).mkH 2 ((σ i).localize (y i) j)
          ((σ i).localize_closed (y i) j) := by
  classical
  let C := fun (a : Fin U.m) (P : X.Opens) (h : P ≤ U.open_ a) ↦
    (P ≤ ⨆ k, (T).V k) ∧ (∀ i, (g i).misses P) ∨
      ∃ i, (g i).selects P (cutIdeal F ν q A hA b a P h) ∧
        ∀ k, k ≠ i → (g k).misses P
  have localC (x : X) : ∃ a, x ∈ U.open_ a ∧ ∃ N : X.Opens, x ∈ N ∧
      ∀ P : X.Opens, P ≤ N → ∀ h : P ≤ U.open_ a, C a P h := by
    have aux (i) : ∃ N : X.Opens, x ∈ N ∧
        ∀ P : X.Opens, P ≤ N → x ≠ pt i → (g i).misses P := by
      by_cases hi : x = pt i
      · exact ⟨⊤, trivial, fun _ _ h ↦ (h hi).elim⟩
      obtain ⟨N, hx, hm⟩ := hoff i x hi
      exact ⟨N, hx, fun P h _ ↦ hm P h⟩
    choose M hm he using aux
    by_cases hi : ∃ i, pt i = x
    · obtain ⟨i, rfl⟩ := hi
      obtain ⟨a, ha, N, hn, hN⟩ := hon i
      refine ⟨a, ha, N ⊓ ⨅ k, M k, ⟨hn, inter_mem M hm⟩, fun P hP h ↦
        Or.inr ⟨i, hN P (hP.trans inf_le_left) h, fun k hk ↦ ?_⟩⟩
      exact he k P (hP.trans (inf_le_right.trans (iInf_le M k)))
        (fun hki ↦ hk (pt.injective hki.symm))
    have hx : x ∈ ⨆ a, (T).V a := Classical.byContradiction fun h ↦ hi (hsupp x h)
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp (show x ∈ ⨆ a, U.open_ a by rw [U.covers]; trivial)
    refine ⟨a, ha, (⨆ k, (T).V k) ⊓ ⨅ k, M k, ⟨hx, inter_mem M hm⟩, fun P hP _ ↦
      Or.inl ⟨hP.trans inf_le_left, fun i ↦ ?_⟩⟩
    exact he i P (hP.trans (inf_le_right.trans (iInf_le M i))) (fun h ↦ hi ⟨i, h.symm⟩)
  obtain ⟨B, r, σ, hs, h, he⟩ :=
    common_cover (T) D (fun i ↦ (g i).d) W ht hd hfin hcl C localC
  refine ⟨B, r, σ, hs, fun j ↦ ?_⟩
  rcases h j with ⟨hc, h₀⟩ | ⟨i, hi, hm⟩
  · rw [r.residueMap_zero_of_le (z) j hc, neg_zero]
    exact (Finset.sum_eq_zero fun i _ ↦ (g i).vanishes (σ i) j (he i j) (h₀ i)).symm
  · rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      (fun k _ hk ↦ (g k).vanishes (σ k) j (he k j) (hm k hk))]
    exact residue_of_selects F ν q ω A hA b r (σ i) (g i) j (he i j) hi

end CycleQ2IncidenceSupported.Hyperplane
end

#print axioms CycleQ2IncidencePointSupport.common_cover
#print axioms CycleQ2IncidenceSupported.Hyperplane.exists_residue_cover

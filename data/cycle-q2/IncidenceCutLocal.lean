import Proposal.IncidenceCupHyperplaneSelected

/-!
# The comparison on a punctured affine chart

The cut and the sheet selector can use different charts and unrelated
labels on their complements. Compute both residues on their intersections
and descend the resulting boundary to the punctured chart.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2IncidencePointRefinement (cochainMap cochainMap_diff exact_of_refinement)

namespace CycleQ2IncidencePointSupport

variable {K : Type} [Field K] {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of K)}
  {m n p : ℕ} {U : Fin m → X.Opens} {V : Fin n → X.Opens}
  (a b : Fin n → Fin m) (ha : ∀ i, V i ≤ U (a i)) (hb : ∀ i, V i ≤ U (b i))
  (z : cechObj sX U p 2)

private def above {O : X.Opens} (i : Label V O) : Label U O :=
  ⟨a i.val, i.property.trans (ha i.val)⟩

local notation "r" => above a ha
local notation "s" => above b hb

private theorem reindexed_value {O : X.Opens} (i j k : Label V O) :
    value (cochainMap sX U V a ha p 2 z) ![i,j,k] = value z ![r i,r j,r k] := by
  unfold value
  refine (deRhamSecRes_comp_apply sX _ _ p (z _)).trans ?_
  apply deRhamSecRes_cech_congr sX _ z
  funext l; fin_cases l <;> rfl

private def strip : cechObj sX V p 1 := fun α ↦
  let i := labels V α 0
  let j := labels V α 1
  value z ![r i,s i,s j] - value z ![r i,r j,s j]

private theorem strip_value {O : X.Opens} (i j : Label V O) :
    value (strip a b ha hb z) ![i,j] =
      value z ![r i,s i,s j] - value z ![r i,r j,s j] := by
  unfold value
  unfold strip
  rw [map_sub]
  refine congrArg₂ (· - ·) ?_ ?_
  · exact value_res_eq z (β := ![r i,s i,s j]) (by intro l; fin_cases l <;> rfl)
  · exact value_res_eq z (β := ![r i,r j,s j]) (by intro l; fin_cases l <;> rfl)

/-- Two restrictions of a closed two-cochain to the same smaller
family differ by a boundary, even if neither family covers the scheme. -/
theorem relabel (hz : cechDiff sX U p 2 z = 0) :
    ∃ d, cechDiff sX V p 1 d =
      cochainMap sX U V b hb p 2 z - cochainMap sX U V a ha p 2 z := by
  refine ⟨strip a b ha hb z, value_ext2 ?_⟩
  intro O i j k
  have e (x y u v : Label U O) :
      value z ![y,u,v] - value z ![x,u,v] + value z ![x,y,v] - value z ![x,y,u] = 0 := by
    rw [← value_diff2, hz, value_zero]
  rw [value_diff1, strip_value, strip_value, strip_value, value_sub, reindexed_value,
    reindexed_value]
  linear_combination (norm := abel)
    -e (r i) (s i) (s j) (s k) + e (r i) (r j) (s j) (s k) - e (r i) (r j) (r k) (s k)

end CycleQ2IncidencePointSupport

namespace CycleQ2IncidenceSupported.Triple.Labels

variable {K : Type} [Field K] {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of K)}
  {m n : ℕ} {O P : X.Opens} {U : Fin m → X.Opens} {V : Fin n → X.Opens}
  {hU : ∀ i, U i ≤ O} {t : Fin 3 → Sec sX O}
  (ρ : Labels hU t) (hP : P ≤ O) (hV : ∀ i, V i ≤ P)
  (a : Fin n → Fin m) (ha : ∀ i, V i ≤ U (a i))

/-- Restrict both the equations and their unit witnesses. -/
def shrink : Labels hV (secRes sX hP ∘ t) where
  index := ρ.index ∘ a
  unit i := Units.map (secRes sX (ha i)).toMonoidHom (ρ.unit (a i))
  eq i := by
    change secRes sX (ha i) (ρ.unit (a i) : Sec sX _) =
      secRes sX (hV i) (secRes sX hP (t (ρ.index (a i))))
    rw [ρ.eq, ← AlgHom.comp_apply, ← AlgHom.comp_apply, secRes_comp, secRes_comp]

theorem prefix_shrink (ω : deRhamSec sX ⊤ 1) (w : Sec sX O) :
    cochainMap sX U V a ha 4 2
      (prefixForm (deRhamSecRes sX le_top 1 ω) hU (ρ.symbol w)) =
    prefixForm (deRhamSecRes sX le_top 1 ω) hV
      ((ρ.shrink hP hV a ha).symbol (secRes sX hP w)) := by
  funext α
  let h := inter_le hV α
  let σ := ρ.shrink hP hV a ha
  have e (j : Fin 3) : (σ.units α j : Sec sX _) =
      secRes sX (h.trans hP) (t (ρ.index ((a ∘ α) j))) := by
    rw [σ.units_val]
    exact AlgHom.congr_fun (secRes_comp sX h hP) _
  refine (deRhamMap_wedge (secRes sX (CycleQ2IncidencePointRefinement.inter_le U V a ha α))
    1 3 _ _).trans ?_
  change deRhamWedge K _ 1 3 (deRhamSecRes sX _ 1 (deRhamSecRes sX _ 1
    (deRhamSecRes sX _ 1 ω))) (deRhamSecRes sX _ 3 (ρ.symbol w (a ∘ α))) = _
  rw [ρ.symbol_res w _ _ (h.trans hP) _ e]
  unfold prefixForm symbol
  rw [deRhamSecRes_comp_apply, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]
  rw [← AlgHom.comp_apply, secRes_comp]

end CycleQ2IncidenceSupported.Triple.Labels

namespace CycleQ2IncidencePointSupport

variable {K : Type} [Field K] {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of K)}
  {m n l p : ℕ} {U : Fin m → X.Opens} {V : Fin n → X.Opens} {W : Fin l → X.Opens}

theorem restrict_twice (a : Fin n → Fin m) (ha : ∀ i, V i ≤ U (a i))
    (b : Fin l → Fin n) (hb : ∀ i, W i ≤ V (b i)) (z : cechObj sX U p 2) :
    cochainMap sX V W b hb p 2 (cochainMap sX U V a ha p 2 z) =
      cochainMap sX U W (a ∘ b) (fun i ↦ (hb i).trans (ha _)) p 2 z := by
  funext α
  exact deRhamSecRes_comp_apply sX _ _ p _

/-- Test a comparison over the intersections with any auxiliary affine
family covering the punctured chart. -/
theorem compare_on_intersections [X.IsSeparated]
    (a : Fin n → Fin m) (ha : ∀ i, V i ≤ U (a i))
    (c : Fin l → Fin m) (hc : ∀ i, W i ≤ U (c i))
    (hV : ∀ i, IsAffineOpen (V i)) (hW : ∀ i, IsAffineOpen (W i))
    (hcov : ⨆ i, V i ≤ ⨆ i, W i)
    (z : cechObj sX U p 2) (hz : cechDiff sX U p 2 z = 0)
    (x : cechObj sX V p 2) (hx : cechDiff sX V p 2 x = 0)
    (h : ∀ (Z : Fin (n * l) → X.Opens) (b : Fin (n * l) → Fin n) (d : Fin (n * l) → Fin l)
      (hb : ∀ i, Z i ≤ V (b i)) (hd : ∀ i, Z i ≤ W (d i)),
      ∃ e, cechDiff sX Z p 1 e =
        cochainMap sX W Z d hd p 2 (cochainMap sX U W c hc p 2 z) +
          cochainMap sX V Z b hb p 2 x) :
    -(cechCohomComplex sX V p).mkH 2 (cochainMap sX U V a ha p 2 z)
      (by change cechDiff sX V p 2 _ = 0; rw [cochainMap_diff, hz, map_zero]) =
    (cechCohomComplex sX V p).mkH 2 x hx := by
  let b (i : Fin (n * l)) := (finProdFinEquiv.symm i).1
  let d (i : Fin (n * l)) := (finProdFinEquiv.symm i).2
  let Z (i : Fin (n * l)) := V (b i) ⊓ W (d i)
  have hb (i) : Z i ≤ V (b i) := inf_le_left
  have hd (i) : Z i ≤ W (d i) := inf_le_right
  have e : ⨆ i, Z i = ⨆ i, V i := by
    refine le_antisymm (iSup_le fun i ↦ (hb i).trans (le_iSup V _)) ?_
    intro t ht
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcov ht)
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp ht
    apply TopologicalSpace.Opens.mem_iSup.mpr
    exact ⟨finProdFinEquiv (i,j), by simpa only [Z, b, d, Equiv.symm_apply_apply] using
      (show t ∈ V i ⊓ W j from ⟨hi, hj⟩)⟩
  let y := cochainMap sX U V a ha p 2 z + x
  have hy : cechDiff sX V p 2 y = 0 := by
    unfold y
    rw [map_add, cochainMap_diff, hz, hx, map_zero, add_zero]
  rw [neg_eq_iff_add_eq_zero]
  change (cechCohomComplex sX V p).mkH 2 y hy = 0
  apply ((cechCohomComplex sX V p).mkH_eq_zero_iff 2 _ _).mpr
  apply ((cechCohomComplex sX V p).mem_boundaries_succ_iff 1 _).mpr
  apply exact_of_refinement sX V Z b hb p hV (fun i ↦ (hV _).inf (hW _)) e y hy
  obtain ⟨f, hf⟩ := h Z b d hb hd
  obtain ⟨g, hg⟩ := relabel (c ∘ d) (a ∘ b)
    (fun i ↦ (hd i).trans (hc _)) (fun i ↦ (hb i).trans (ha _)) z hz
  refine ⟨f + g, ?_⟩
  unfold y
  rw [map_add, hf, hg, map_add, restrict_twice, restrict_twice]
  abel

end CycleQ2IncidencePointSupport

namespace CycleQ2IncidencePointSupport.PairRefinement

open CycleQ2IncidenceSupported.Triple (Labels)
open CycleQ2IncidenceSupported.Triple.Labels (prefixForm prefixForm_diff)

variable {K : Type} [Field K] {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of K)}
  {D B : Charts X} (σ : PairRefinement D B) (y : Cocycle sX D 4) (i : Fin B.U.m)

local notation "P" => B.U.open_ i
local notation "d" => σ.ambient.index i
local notation "O" => D.U.open_ (d)
local notation "V" => B.pieces (P)
local notation "C" => B.localComplex sX 4 i

/-- The sheet selector vanishes in the quotient by the coordinate ideal
on a chart meeting the projection fiber only in other sheets. -/
theorem zero_of_weight (ω : deRhamSec sX ⊤ 1) {t : Fin 3 → Sec sX (O)}
    {hD : ∀ j, D.pieces (O) j ≤ (O)} (ρ : Labels hD t) (w : Sec sX (O))
    (he : D.residue y.w y.v (d) = -prefixForm (deRhamSecRes sX le_top 1 ω) hD (ρ.symbol w))
    (hw : secRes sX (σ.ambient.le_open i) w ∈
      Ideal.span (Set.range (secRes sX (σ.ambient.le_open i) ∘ t))) :
    (C).mkH 2 (σ.localize y i) (σ.localize_closed y i) = 0 := by
  have hV (a) : (V) a ≤ P := inf_le_left
  let ρ' := ρ.shrink (σ.ambient.le_open i) hV σ.selection (σ.piece_le i)
  obtain ⟨b, hb⟩ := ρ'.symbol_zero hw
  apply ((C).mkH_eq_zero_iff 2 _ _).mpr
  apply ((C).mem_boundaries_succ_iff 1 _).mpr
  refine ⟨-prefixForm (deRhamSecRes sX le_top 1 ω) hV b, ?_⟩
  change cechDiff sX (V) 4 1 (-prefixForm _ _ b) = σ.localize y i
  rw [map_neg, prefixForm_diff, hb, localize, he, map_neg, ρ.prefix_shrink
    (σ.ambient.le_open i) hV]

end CycleQ2IncidencePointSupport.PairRefinement

namespace CycleQ2IncidenceSupported.Hyperplane

open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold)
open CycleQ2HodgeBoundaryPencil (linearOpen)
open CycleQ2IncidencePointSupport
open Triple (Labels)
open Triple.Labels (prefixForm)

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [X.IsSeparated]
  [IsLocallyNoetherian X] {sX : X ⟶ Spec (CommRingCat.of K)}
  {U : FinAffineCover X} (H : Hyperplane sX U) (F : Atlas sX) (ν : Refinement F.V U)

/-- The supported cocycle with the specified hyperplane primitive. -/
def cupCocycle : Cocycle sX (H.charts F ν) 4 where
  w := cechCupTerm sX U 2 2 2 1 (ν.cochainMap 2 2 F.twoForms) H.z
  v := H.primitive F ν
  hw := H.cup_closed F ν
  hv := H.primitive_diff F ν

variable {φ : CoeffRing →+* K} (q : X ⟶ threefold φ) (ω : deRhamSec sX ⊤ 1)
  (A : Fin U.m → Fin 4 → K) (hA : ∀ i, U.open_ i ≤ q ⁻¹ᵁ linearOpen φ (A i))
  (b : Fin 4 → K) {B D : Charts X}

local notation "G" => ofLinear q ω U A hA b
local notation "T" => charts (G) F ν
local notation "z" => cupCocycle (G) F ν

/-- The full supported comparison at a simple point. The equation ideals
and the weight are compared only after restriction to the common chart. -/
theorem residue_at_cut
    (r : PairRefinement (T) B) (σ : PairRefinement D B) (y : Cocycle sX D 4) (i : Fin B.U.m)
    {t : Fin 3 → Sec sX (D.U.open_ (σ.ambient.index i))}
    {hD : ∀ j, D.pieces (D.U.open_ (σ.ambient.index i)) j ≤ D.U.open_ (σ.ambient.index i)}
    (ρ : Labels hD t) (w : Sec sX (D.U.open_ (σ.ambient.index i)))
    (he : D.residue y.w y.v (σ.ambient.index i) =
      -prefixForm (deRhamSecRes sX le_top 1 ω) hD (ρ.symbol w))
    (hs : Ideal.span (Set.range (secRes sX (r.ambient.le_open i) ∘
        cutTuple q A hA b F ν (r.ambient.index i))) =
      Ideal.span (Set.range (secRes sX (σ.ambient.le_open i) ∘ t)))
    (hw : secRes sX (σ.ambient.le_open i) w - 1 ∈
      Ideal.span (Set.range (secRes sX (σ.ambient.le_open i) ∘ t))) :
    -B.residueMap sX 4 i (r.transport (z)).supported =
      (B.localComplex sX 4 i).mkH 2 (σ.localize y i) (σ.localize_closed y i) := by
  let a := r.ambient.index i
  let R := (T).pieces (U.open_ a)
  let W := (G).opens F ν ∘ idx a
  let P := B.U.open_ i
  let V := B.pieces P
  have hcov : ⨆ k, V k ≤ ⨆ k, W k := by
    rw [show ⨆ k, W k = ⨆ k, R k from (G).local_cover F ν a]
    exact iSup_le fun k ↦ (r.piece_le i k).trans (le_iSup R (r.selection k))
  rw [r.residueMap_transport]
  refine compare_on_intersections r.selection (r.piece_le i)
    (idx a) ((T).selected_le a (idx a) (chart_idx a))
    (fun k ↦ (B.U.isAffine i).inf (B.affine k)) (fun k ↦ (T).affine (idx a k)) hcov
    ((T).residue (z).w (z).v a) ((T).residue_closed _ _ (z).hw (z).hv a)
    _ (σ.localize_closed y i) ?_
  intro Z c j hc hj
  have hZ (k) : Z k ≤ P := (hc k).trans inf_le_left
  let τ := ρ.shrink (σ.ambient.le_open i) hZ (σ.selection ∘ c)
    (fun k ↦ (hc k).trans (σ.piece_le i _))
  have eq : cochainMap sX ((T).pieces ((T).U.open_ (r.ambient.index i)))
      ((T).V ∘ idx a) (idx a) ((T).selected_le a (idx a) (chart_idx a)) 4 2
      ((T).residue (z).w (z).v a) =
      cochainMap sX (T).V ((T).V ∘ idx a) (idx a) (fun _ ↦ le_rfl) 4 2 (z).v :=
    (G).residue_refine F ν a
  have e : cochainMap sX V Z c hc 4 2 (σ.localize y i) =
      -prefixForm (deRhamSecRes sX (le_top : P ≤ ⊤) 1 ω) hZ
        (τ.symbol (secRes sX (σ.ambient.le_open i) w)) := by
    unfold PairRefinement.localize
    rw [restrict_twice, he, map_neg, ρ.prefix_shrink (σ.ambient.le_open i) hZ]
  rw [eq, e, ← sub_eq_add_neg]
  exact cut_weighted_near q ω A hA b F ν a (r.ambient.le_open i) j hj hZ τ hs _ hw

end CycleQ2IncidenceSupported.Hyperplane
end

#print axioms CycleQ2IncidencePointSupport.PairRefinement.zero_of_weight
#print axioms CycleQ2IncidenceSupported.Hyperplane.residue_at_cut

import Proposal.IncidenceSplitTrace
import Proposal.IncidenceCutLocal

/-!
# Pullback of the incidence hyperplane cup

The incidence two-forms need only agree up to a Čech coboundary after
base change. Pull the logarithmic hyperplane edge through the spatial
map, then cup the discrepancy of the atlas rows with this closed edge
to get the required boundary of four-forms.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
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

#print axioms CycleQ2IncidenceSupported.pull_term
#print axioms CycleQ2IncidenceSupported.left_term_boundary
#print axioms CycleQ2IncidenceSupported.Hyperplane.pull_hyperplane_class

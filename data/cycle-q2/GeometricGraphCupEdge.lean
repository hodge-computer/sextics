import Proposal.GeometricMarkedFilteredPullback

/-! A normalized coherent graph edge can be used in the ordinary graph cup
on a smooth fourfold, including when the normalization changes its Čech representative.
Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/
noncomputable section

namespace CycleQ2GraphCupEdge
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2FilteredCup

universe u
variable {K : Type u} [Field K] {X : Scheme.{u}}
    (s : X ⟶ Spec (CommRingCat.of K)) (U : FinAffineCover X)
local notation "B" => cechDeRhamBicomplex s U
local notation "T" => cechDeRhamComplex s U
local notation "R" => cechCohomComplex s U.open_ 2

/-- The leading two-form of a closed filtered cochain is a coherent cocycle. -/
theorem edge_closed (j : ℕ) (z : (B).totObj (2+j))
    (hz : (B).totD (2+j) z = 0) (hf : FiltrationTwo s U z) :
    cechDiff s U.open_ 2 j (z 2 j ⟨rfl⟩) = 0 := by
  have h := congrFun (congrFun (congrFun hz 2) (j+1)) ⟨rfl⟩
  rw [KBicomplex.totD_succ_succ, hf _ _ _ (by decide), map_zero, zero_add] at h
  change (1 : ℤ) • (cechDiff s U.open_ 2 j) (z 2 j ⟨rfl⟩) = 0 at h
  simpa only [one_zsmul] using h

/-- Lift a prescribed representative of the coherent edge to a representative
of the same total class by correcting with a single Čech cochain of two-forms. -/
theorem lift_edge (j : ℕ) (z : (B).totObj (2+j+1)) (hz : (B).totD _ z = 0)
    (hf : FiltrationTwo s U z) (a : cechObj s U.open_ 2 (j+1))
    (ha : cechDiff s U.open_ 2 (j+1) a = 0)
    (he : (R).mkH (j+1 : ℕ) (z 2 (j+1) ⟨rfl⟩) (edge_closed s U (j+1) z hz hf) =
      (R).mkH (j+1 : ℕ) a ha) :
    ∃ (v : (B).totObj (2+j+1)) (hv : (B).totD _ v = 0),
      (T).mkH (2+j+1 : ℕ) v hv = (T).mkH (2+j+1 : ℕ) z hz ∧
        FiltrationTwo s U v ∧ v 2 (j+1) ⟨rfl⟩ = a := by
  obtain ⟨b, hb⟩ := ((R).mem_boundaries_succ_iff (j : ℤ) _).mp
    (((R).mkH_eq_mkH_iff _ _ _ _ _).mp he)
  let w := (B).totSingle (rfl : 2+j = 2+j) b
  let v := z - (B).totD (2+j) w
  have hd : (B).totD (2+j+1) ((B).totD (2+j) w) = 0 :=
    LinearMap.congr_fun ((B).totD_comp_totD (2+j)) w
  have hv : (B).totD _ v = 0 := by rw [show v = _ from rfl, map_sub, hz, hd, sub_zero]
  refine ⟨v, hv, ?_, ?_, ?_⟩
  · symm
    apply ((T).mkH_eq_mkH_iff _ _ _ _ _).mpr
    apply ((T).mem_boundaries_succ_iff ((2+j : ℕ) : ℤ) _).mpr
    exact ⟨w, by change (B).totD _ w = z - (z - (B).totD _ w); abel⟩
  · intro p q h hp
    change z p q h - (B).totD _ w p q h = 0
    rw [hf _ _ _ hp, (B).totD_totSingle_lt rfl b h hp, sub_zero]
  · change z 2 (j+1) _ - (B).totD _ w 2 (j+1) _ = a
    rw [(B).totD_totSingle_self rfl b]
    let x : cechObj s U.open_ 2 (j+1) := z 2 (j+1) ⟨rfl⟩
    change cechDiff s U.open_ 2 j b = x - a at hb
    change x - (1 : ℤ) • (cechDiff s U.open_ 2 j b) = a
    rw [one_zsmul, hb]; abel

variable [X.IsSeparated] [SmoothOfRelativeDimension 4 s]

/-- Compute the ordinary cup from any representatives of the two coherent edge classes. -/
theorem cup_of_edge_classes (cov : Nonempty (FinAffineCover X))
    (z : (B).totObj 4) (hz : (B).totD 4 z = 0) (fz : FiltrationTwo s U z)
    (y : (B).totObj 3) (hy : (B).totD 3 y = 0) (fy : FiltrationTwo s U y)
    (a : cechObj s U.open_ 2 2) (ha : cechDiff s U.open_ 2 2 a = 0)
    (b : cechObj s U.open_ 2 1) (hb : cechDiff s U.open_ 2 1 b = 0)
    (ea : (R).mkH 2 (z 2 2 ⟨rfl⟩) (edge_closed s U 2 z hz fz) = (R).mkH 2 a ha)
    (eb : (R).mkH 1 (y 2 1 ⟨rfl⟩) (edge_closed s U 1 y hy fy) = (R).mkH 1 b hb) :
    let t := (B).totSingle (rfl : 4+3=7) (cechCupTerm s U 2 2 2 1 a b)
    ∃ ht : (B).totD 7 t = 0,
      H_dR_cup s cov 4 3 (H_dR_equiv s cov U 4 ((T).mkH 4 z hz))
        (H_dR_equiv s cov U 3 ((T).mkH 3 y hy)) =
        H_dR_equiv s cov U 7 ((T).mkH 7 t ht) := by
  obtain ⟨v, hv, ev, fv, av⟩ := lift_edge s U 1 z hz fz a ha ea
  obtain ⟨w, hw, ew, fw, bw⟩ := lift_edge s U 0 y hy fy b hb eb
  have et := cup_eq_single s U v w fv fw (fun _ q hp => cech_forms_vanish s U hp q)
  rw [av, bw] at et
  have hclosed : (B).totD 7 (cechCup s U 4 3 v w) = 0 := by
    simpa only [hv, hw, map_zero, LinearMap.zero_apply, smul_zero, add_zero]
      using cechCup_totD s U 4 3 v w
  refine ⟨et ▸ hclosed, ?_⟩
  change (T).mkH 4 v hv = (T).mkH 4 z hz at ev
  change (T).mkH 3 w hw = (T).mkH 3 y hy at ew
  rw [← ev, ← ew, H_dR_cup_eq_cechCupH s cov U 4 3]
  apply congrArg (H_dR_equiv s cov U 7)
  change cechCupH s U 4 3
    ((H_dR_equiv s cov U 4).symm ((H_dR_equiv s cov U 4) ((T).mkH 4 v hv)))
    ((H_dR_equiv s cov U 3).symm ((H_dR_equiv s cov U 3) ((T).mkH 3 w hw))) = _
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  change (T).mkH 7 (cechCup s U 4 3 v w) _ = (T).mkH 7 _ _
  apply ((T).mkH_eq_mkH_iff _ _ _ _ _).mpr
  exact (sub_eq_zero.mpr et).symm ▸ Submodule.zero_mem _

end CycleQ2GraphCupEdge
#print axioms CycleQ2GraphCupEdge.cup_of_edge_classes

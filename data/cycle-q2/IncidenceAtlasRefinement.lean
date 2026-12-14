import Proposal.IncidenceCupRestriction
import HodgeComputer.Constructions.CechDeRham.CechRefinement

/-!
# Descent of the spatial edge to the incidence atlas

Use the Čech isomorphism for two-forms to descend the gradient edge to the
atlas. The discrepancy of the two cup representatives is then the explicit
Čech coboundary obtained by pairing the atlas cocycle with the discrepancy
of the edges in degree zero.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceSupported

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham

variable {K : Type} [Field K] {X Y : Scheme.{0}}
  {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
  {V U : FinAffineCover X} (ν : Refinement V U)

/-- Refinement commutes with each bidegree of the ordered cup. -/
theorem refine_term {p q r s : ℕ} (x : cechObj sX V.open_ p q) (y : cechObj sX V.open_ r s) :
    ν.cochainMap (p + r) (q + s) (cechCupTerm sX V p q r s x y) =
      cechCupTerm sX U p q r s (ν.cochainMap p q x) (ν.cochainMap r s y) := by
  funext α
  change deRhamSecRes sX (ν.inter_le α) (p + r) ((-1 : ℤ) ^ (q * r) •
    deRhamWedge K _ p r _ _) = _
  rw [map_zsmul, deRhamMap_wedge, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]
  symm
  change (-1 : ℤ) ^ (q * r) • deRhamWedge K _ p r
    (deRhamSecRes sX (opensInter_le_awFront U.open_ α) p
      (deRhamSecRes sX (ν.inter_le (α ∘ awFront q s)) p _))
    (deRhamSecRes sX (opensInter_le_awBack U.open_ α) r
      (deRhamSecRes sX (ν.inter_le (α ∘ awBack q s)) r _)) = _
  rw [deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]
  rfl

private theorem sub_term (x : cechObj sX U.open_ 2 2) (y z : cechObj sX U.open_ 2 1) :
    cechCupTerm sX U 2 2 2 1 x y - cechCupTerm sX U 2 2 2 1 x z =
      cechCupTerm sX U 2 2 2 1 x (y - z) := by
  funext α
  unfold cechCupTerm
  have h (β) : (y - z) β = y β - z β := rfl
  rw [h, map_sub, map_sub, smul_sub]
  rfl

theorem refine_term_boundary (x : cechObj sX V.open_ 2 2) (hx : cechDiff sX V.open_ 2 2 x = 0)
    (z : cechObj sX V.open_ 2 1) (y : cechObj sX U.open_ 2 1)
    (b : cechObj sX U.open_ 2 0) (hb : ν.cochainMap 2 1 z - y = cechDiff sX U.open_ 2 0 b) :
    ν.cochainMap 4 3 (cechCupTerm sX V 2 2 2 1 x z) -
        cechCupTerm sX U 2 2 2 1 (ν.cochainMap 2 2 x) y =
      cechDiff sX U.open_ 4 2 (cechCupTerm sX U 2 2 2 0 (ν.cochainMap 2 2 x) b) := by
  have h : cechDiff sX U.open_ 2 2 (ν.cochainMap 2 2 x) = 0 := by
    rw [ν.cochainMap_diff, hx, map_zero]
  erw [refine_term ν x z, sub_term, hb, cechDiff_cechCupTerm_of_closed_left sX U _ h b]
  rw [show (-1 : ℤ) ^ 2 = 1 by decide, one_zsmul]

/-- A spatial edge on the refinement can be replaced by a cocycle on the
atlas without changing the coherent top class. -/
theorem Atlas.descend_edge [CharZero K] [X.IsSeparated] [IsLocallyNoetherian X]
    (F : Atlas sX) (ν : Refinement F.V U) (y : cechObj sX U.open_ 2 1)
    (hy : cechDiff sX U.open_ 2 1 y = 0) :
    ∃ z : cechObj sX F.V.open_ 2 1, cechDiff sX F.V.open_ 2 1 z = 0 ∧
      ∃ b : cechObj sX U.open_ 2 0,
        ν.cochainMap 2 1 z - y = cechDiff sX U.open_ 2 0 b ∧
        ν.cochainMap 4 3 (cechCupTerm sX F.V 2 2 2 1 F.twoForms z) -
            cechCupTerm sX U 2 2 2 1 (ν.cochainMap 2 2 F.twoForms) y =
          cechDiff sX U.open_ 4 2 (cechCupTerm sX U 2 2 2 0 (ν.cochainMap 2 2 F.twoForms) b) := by
  obtain ⟨z, hz, b, hb⟩ := ν.exists_descent sX 2 0 y hy
  exact ⟨z, hz, b, hb, refine_term_boundary ν F.twoForms F.twoForms_closed z y b hb⟩

section Restriction

variable {g : Y ⟶ X} [IsClosedImmersion g] (hg : g ≫ sX = sY)

/-- A closed immersion pulls back a refinement of affine covers. -/
def restrictedRefinement (g : Y ⟶ X) [IsClosedImmersion g] :
    Refinement (V.pullbackOfAffine g fun i => (V.isAffine i).preimage g)
      (U.pullbackOfAffine g fun i => (U.isAffine i).preimage g) :=
  ⟨ν.index, fun i ↦ g.preimage_mono (ν.le_open i)⟩

local notation "PV" => cechPullback hg (W := FinAffineCover.open_ V) (V := inverseOpens g V)
  (fun _ => le_rfl)
local notation "PU" => cechPullback hg (W := FinAffineCover.open_ U) (V := inverseOpens g U)
  (fun _ => le_rfl)

theorem restrict_refine (p q : ℕ) (z : cechObj sX V.open_ p q) :
    (restrictedRefinement ν g).cochainMap p q ((PV) p q z) =
      (PU) p q (ν.cochainMap p q z) := by
  funext α
  exact deRhamSecRes_secPullback hg (ν.inter_le α) ((restrictedRefinement ν g).inter_le α)
    (opensInter_preimage_le g (V := inverseOpens g U) (W := U.open_) (fun _ => le_rfl) α)
    (opensInter_preimage_le g (V := inverseOpens g V) (W := V.open_) (fun _ => le_rfl)
      (ν.index ∘ α)) p (z (ν.index ∘ α))

/-- Coherent class of a two-form edge on the closed subscheme. -/
def restrictedClass (V : FinAffineCover X) (z : cechObj sX V.open_ 2 1)
    (hz : cechDiff sX V.open_ 2 1 z = 0) :
    H_cech sY (V.pullbackOfAffine g fun i => (V.isAffine i).preimage g) 2 1 :=
  (cechFormComplex sY (V.pullbackOfAffine g fun i => (V.isAffine i).preimage g) 2).mkH 1 _
    (pull_one_closed hg V 2 z hz)

variable [Y.IsSeparated]

/-- Descent preserves the class restricted to the closed subscheme. -/
theorem restrict_descent (z : cechObj sX V.open_ 2 1) (hz : cechDiff sX V.open_ 2 1 z = 0)
    (y : cechObj sX U.open_ 2 1) (hy : cechDiff sX U.open_ 2 1 y = 0)
    (b : cechObj sX U.open_ 2 0) (hb : ν.cochainMap 2 1 z - y = cechDiff sX U.open_ 2 0 b) :
    (restrictedRefinement ν g).formEquiv sY 2 1 (restrictedClass hg V z hz) =
      restrictedClass hg U y hy := by
  let D := cechFormComplex sY (U.pullbackOfAffine g fun i => (U.isAffine i).preimage g) 2
  have hd : cechDiff sY (inverseOpens g U) 2 1
      ((restrictedRefinement ν g).cochainMap 2 1 ((PV) 2 1 z)) = 0 := by
    rw [restrict_refine, cechDiff_cechPullback, ν.cochainMap_diff, hz, map_zero, map_zero]
  change D.mkH 1 _ hd = D.mkH 1 _ (pull_one_closed hg U 2 y hy)
  apply (D.mkH_eq_mkH_iff _ _ _ _ _).mpr
  refine (D.mem_boundaries_succ_iff 0 _).mpr ⟨(PU) 2 0 b, ?_⟩
  have he : cechDiff sY (inverseOpens g U) 2 0 ((PU) 2 0 b) =
      (PU) 2 1 (ν.cochainMap 2 1 z) - (PU) 2 1 y := by
    rw [← map_sub, hb, cechDiff_cechPullback]
  exact he.trans (congrArg (fun x : cechObj sY (inverseOpens g U) 2 1 ↦ x - (PU) 2 1 y)
    (restrict_refine ν hg 2 1 z).symm)

/-- A vanishing restricted class upstairs also vanishes on the atlas. -/
theorem restrict_descent_zero (z : cechObj sX V.open_ 2 1) (hz : cechDiff sX V.open_ 2 1 z = 0)
    (y : cechObj sX U.open_ 2 1) (hy : cechDiff sX U.open_ 2 1 y = 0)
    (b : cechObj sX U.open_ 2 0) (hb : ν.cochainMap 2 1 z - y = cechDiff sX U.open_ 2 0 b)
    (hzero : restrictedClass hg U y hy = 0) :
    restrictedClass hg V z hz = 0 := by
  apply ((restrictedRefinement ν g).formEquiv sY 2 1).injective
  rw [map_zero, restrict_descent ν hg z hz y hy b hb, hzero]

variable [X.IsSeparated] [CharZero K] [IsLocallyNoetherian X]
  (F : Atlas sX) (hI : g.ker = F.I)

include hI in
/-- The restriction test applies directly on a refinement carrying the
spatial edge, without requiring a gradient chart on every atlas open. -/
theorem Atlas.cup_boundary_refined (ν : Refinement F.V U)
    (y : cechObj sX U.open_ 2 1) (hy : cechDiff sX U.open_ 2 1 y = 0)
    (hzero : restrictedClass hg U y hy = 0) :
    ∃ w, cechDiff sX U.open_ 4 2 w =
      cechCupTerm sX U 2 2 2 1 (ν.cochainMap 2 2 F.twoForms) y := by
  obtain ⟨z, hz, b, hb, he⟩ := F.descend_edge ν y hy
  obtain ⟨a, ha⟩ := F.cup_boundary_of_restriction hg hI z hz
    (restrict_descent_zero ν hg z hz y hy b hb hzero)
  refine ⟨ν.cochainMap 4 2 a - cechCupTerm sX U 2 2 2 0 (ν.cochainMap 2 2 F.twoForms) b, ?_⟩
  rw [map_sub, ν.cochainMap_diff, ha, ← he, sub_sub_cancel]

include hI in
/-- The coherent cup on the refinement depends only on the restricted
edge class on the closed surface. -/
theorem Atlas.cup_compare_refined (ν : Refinement F.V U)
    (y y' : cechObj sX U.open_ 2 1) (hy : cechDiff sX U.open_ 2 1 y = 0)
    (hy' : cechDiff sX U.open_ 2 1 y' = 0)
    (heq : restrictedClass hg U y hy = restrictedClass hg U y' hy') :
    ∃ w, cechDiff sX U.open_ 4 2 w =
      cechCupTerm sX U 2 2 2 1 (ν.cochainMap 2 2 F.twoForms) y -
        cechCupTerm sX U 2 2 2 1 (ν.cochainMap 2 2 F.twoForms) y' := by
  obtain ⟨z, hz, b, hb, he⟩ := F.descend_edge ν y hy
  obtain ⟨z', hz', b', hb', he'⟩ := F.descend_edge ν y' hy'
  have eq : restrictedClass hg F.V z hz = restrictedClass hg F.V z' hz' := by
    apply ((restrictedRefinement ν g).formEquiv sY 2 1).injective
    rw [restrict_descent ν hg z hz y hy b hb, restrict_descent ν hg z' hz' y' hy' b' hb', heq]
  obtain ⟨a, ha⟩ := F.cup_compare hg hI z z' hz hz' eq
  refine ⟨ν.cochainMap 4 2 a - cechCupTerm sX U 2 2 2 0 (ν.cochainMap 2 2 F.twoForms) b +
    cechCupTerm sX U 2 2 2 0 (ν.cochainMap 2 2 F.twoForms) b', ?_⟩
  rw [map_add, map_sub, ν.cochainMap_diff, ha, map_sub, ← he, ← he']
  abel

end Restriction

end CycleQ2IncidenceSupported
end

import Proposal.GeometricOrderedFaceDescent
import Proposal.GeometricRelativeHodgePullback

/-! Realization of an ordered two-cocycle in sheaf cohomology on its cover.
Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2CechTwoRealization
open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham
open CycleQ2InjectiveCech CycleQ2FiniteInjectiveCech CycleQ2GeometricSheafLocalIso
variable {K : Type} [CommRing K] {X : Scheme} (s : X ⟶ Spec (CommRingCat.of K))
    {n : ℕ} (U : Fin n → X.Opens) (p : ℕ) (F : AbSheaf X)
    (realize : ∀ V : X.Opens, deRhamSec s V p →+ Sections F V)
    (natural : ∀ {V W : X.Opens} (h : W ≤ V) (z : deRhamSec s V p),
      res F h (realize V z) = realize W (deRhamSecRes s h p z))
    (c : cechObj s U p 2) (hc : cechDiff s U p 2 c = 0)

private theorem triple_le {W : X.Opens} (i j k : Fin n) (hi : W ≤ U i) (hj : W ≤ U j) (hk : W ≤ U k) :
    W ≤ opensInter U ![i,j,k] := by
  apply le_iInf
  intro a
  fin_cases a
  · exact hi
  · exact hj
  · exact hk

private def value (i j k : Fin n) {W : X.Opens} (hi : W ≤ U i) (hj : W ≤ U j) (hk : W ≤ U k) :=
  deRhamSecRes s (triple_le U i j k hi hj hk) p (c ![i,j,k])

def raw : Two F U := fun i j k => realize _ (value s U p c i j k
  (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) inf_le_right)

include natural in
private theorem raw_value (i j k : Fin n) {W : X.Opens} (hi : W ≤ U i) (hj : W ≤ U j) (hk : W ≤ U k) :
    faceValue F U (raw s U p F realize c) i j k W hi hj hk = realize W (value s U p c i j k hi hj hk) := by
  unfold faceValue raw value
  rw [natural, deRhamSecRes_comp_apply]

include natural hc in
theorem raw_closed : IsTwoCocycle F U (raw s U p F realize c) := by
  intro i j k l W hi hj hk hl
  simp only [raw_value s U p F realize natural c, ← map_sub, ← map_add]
  apply (congrArg (realize W) ?_).trans (map_zero _)
  let α : Fin 4 → Fin n := ![i,j,k,l]
  have h : W ≤ opensInter U α := by
    apply le_iInf
    intro a
    fin_cases a
    · exact hi
    · exact hj
    · exact hk
    · exact hl
  have hz := congrArg (fun t : cechObj s U p 3 => deRhamSecRes s h p (t α)) hc
  change deRhamSecRes s h p (∑ a : Fin 4, (-1 : ℤ)^a.val •
    deRhamSecRes s (opensInter_le_face U α a) p (c (α ∘ a.succAbove))) = deRhamSecRes s h p 0 at hz
  rw [Fin.sum_univ_four] at hz
  simp only [map_add, map_zsmul, deRhamSecRes_comp_apply, map_zero] at hz
  have reduce (a : Fin 4) (x y z : Fin n) (hx : W ≤ U x) (hy : W ≤ U y) (hz : W ≤ U z)
      (e : α ∘ a.succAbove = ![x,y,z]) :
      deRhamSecRes s (h.trans (opensInter_le_face U α a)) p (c (α ∘ a.succAbove)) =
        value s U p c x y z hx hy hz := deRhamSecRes_cech_congr _ _ _ e _ _
  rw [reduce 0 j k l hj hk hl (by funext x; fin_cases x <;> rfl),
    reduce 1 i k l hi hk hl (by funext x; fin_cases x <;> rfl),
    reduce 2 i j l hi hj hl (by funext x; fin_cases x <;> rfl),
    reduce 3 i j k hi hj hk (by funext x; fin_cases x <;> rfl)] at hz
  change (1 : ℤ) • _ + (-1 : ℤ) • _ + (1 : ℤ) • _ + (-1 : ℤ) • _ = 0 at hz
  simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz

local instance : HasExt.{1} (AbSheaf X) := HasExt.standard _

def sheafClass (cover : iSup U = ⊤) : F.H' 2 ⊤ :=
  CycleQ2OrderedFaceDescent.sheafClass F U (raw s U p F realize c) (raw_closed s U p F realize natural c hc) cover

private theorem pair_le {W : X.Opens} (i j : Fin n) (hi : W ≤ U i) (hj : W ≤ U j) :
    W ≤ opensInter U ![i,j] := by
  apply le_iInf
  intro a
  fin_cases a
  · exact hi
  · exact hj

private def edge (b : cechObj s U p 1) (i j : Fin n) {W : X.Opens} (hi : W ≤ U i) (hj : W ≤ U j) :=
  deRhamSecRes s (pair_le U i j hi hj) p (b ![i,j])

private def rawOne (b : cechObj s U p 1) : One F U :=
  fun i j => realize _ (edge s U p b i j inf_le_left inf_le_right)

include natural in
private theorem rawOne_value (b : cechObj s U p 1) (i j : Fin n) {W : X.Opens} (hi : W ≤ U i) (hj : W ≤ U j) :
    edgeValue F U (rawOne s U p F realize b) i j W hi hj = realize W (edge s U p b i j hi hj) := by
  unfold edgeValue rawOne edge
  rw [natural, deRhamSecRes_comp_apply]

/-- A Čech primitive on the ordered atlas gives a primitive in the derived realization. -/
theorem sheafClass_zero_of_boundary (cover : iSup U = ⊤) (b : cechObj s U p 1)
    (hb : cechDiff s U p 1 b = c) : sheafClass s U p F realize natural c hc cover = 0 := by
  have hbound : ∀ i j k W hi hj hk, boundaryValue F U (rawOne s U p F realize b) i j k W hi hj hk =
      faceValue F U (raw s U p F realize c) i j k W hi hj hk := by
    intro i j k W hi hj hk
    simp only [boundaryValue, rawOne_value s U p F realize natural b, raw_value s U p F realize natural c,
      ← map_add, ← map_sub]
    apply congrArg (realize W)
    let α : Fin 3 → Fin n := ![i,j,k]
    let h := triple_le U i j k hi hj hk
    have hz := congrArg (fun t : cechObj s U p 2 => deRhamSecRes s h p (t α)) hb
    change deRhamSecRes s h p (∑ a : Fin 3, (-1 : ℤ)^a.val •
      deRhamSecRes s (opensInter_le_face U α a) p (b (α ∘ a.succAbove))) = value s U p c i j k hi hj hk at hz
    rw [Fin.sum_univ_three] at hz
    simp only [map_add, map_zsmul, deRhamSecRes_comp_apply] at hz
    have restrict (a : Fin 3) (x y : Fin n) (hx : W ≤ U x) (hy : W ≤ U y) (e : α ∘ a.succAbove = ![x,y]) :
        deRhamSecRes s (h.trans (opensInter_le_face U α a)) p (b (α ∘ a.succAbove)) =
          edge s U p b x y hx hy := deRhamSecRes_cech_congr _ _ _ e _ _
    rw [restrict 0 j k hj hk (by funext x; fin_cases x <;> rfl),
      restrict 1 i k hi hk (by funext x; fin_cases x <;> rfl),
      restrict 2 i j hi hj (by funext x; fin_cases x <;> rfl)] at hz
    change (1 : ℤ) • _ + (-1 : ℤ) • _ + (1 : ℤ) • _ = _ at hz
    simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hz
  exact (CycleQ2OrderedFaceDescent.sheafClass_eq_descentClass F U _ _ cover
    (CycleQ2FiniteCechDescent.boundaryDescent U _ hbound)).trans (CycleQ2FiniteCechDescent.boundaryDescent_class U _ hbound)

theorem zero_of_cechClass_zero (cover : iSup U = ⊤)
    (h : (cechCohomComplex s U p).mkH 2 c hc = 0) : sheafClass s U p F realize natural c hc cover = 0 := by
  let Kc := cechCohomComplex s U p
  have hm := (Kc.mkH_eq_zero_iff 2 c hc).mp h
  obtain ⟨b,hb⟩ := (Kc.mem_boundaries_succ_iff 1 c).mp hm
  exact sheafClass_zero_of_boundary s U p F realize natural c hc cover b hb

end CycleQ2CechTwoRealization
end
#print axioms CycleQ2CechTwoRealization.sheafClass
#print axioms CycleQ2CechTwoRealization.zero_of_cechClass_zero

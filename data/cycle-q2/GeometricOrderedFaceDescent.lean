import Proposal.GeometricFiniteCechConnecting

/-! Descent of a degree-two cocycle from the ordered Čech complex.
Subtracting an explicit coboundary makes the cocycle alternating, including
on repeated vertices. Prepared for fqlx with OpenAI ChatGPT assistance. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2OrderedFaceDescent
open CategoryTheory TopologicalSpace CycleQ2InjectiveCech CycleQ2FiniteInjectiveCech
  CycleQ2FiniteCechDescent CycleQ2GeometricSheafLocalIso
variable {X : TopCat} {ι : Type} [LinearOrder ι] (F : AbSheaf X) (U : ι → Opens X) (c : Two F U)

private def correction : One F U := fun i j =>
  if j < i then faceValue F U c i j i _ inf_le_left inf_le_right inf_le_left +
    faceValue F U c i i i _ inf_le_left inf_le_left inf_le_left
  else if i = j then faceValue F U c i i i _ inf_le_left inf_le_left inf_le_left else 0

private def adjusted : Two F U := fun i j k =>
  c i j k - boundaryValue F U (correction F U c) i j k _
    (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) inf_le_right

private theorem corr_value (i j : ι) (W : Opens X) (hi : W ≤ U i) (hj : W ≤ U j) :
    edgeValue F U (correction F U c) i j W hi hj =
      if j < i then faceValue F U c i j i W hi hj hi + faceValue F U c i i i W hi hi hi
      else if i = j then faceValue F U c i i i W hi hi hi else 0 := by
  simp only [edgeValue, correction]
  split_ifs <;> simp only [faceValue, map_add, map_zero, res_comp]

private theorem adjusted_value (i j k : ι) (W : Opens X) (hi : W ≤ U i) (hj : W ≤ U j) (hk : W ≤ U k) :
    faceValue F U (adjusted F U c) i j k W hi hj hk =
      faceValue F U c i j k W hi hj hk - boundaryValue F U (correction F U c) i j k W hi hj hk := by
  simp only [adjusted, faceValue, boundaryValue, edgeValue, map_sub, map_add, res_comp]

variable (hc : IsTwoCocycle F U c)

include hc in
private theorem adjusted_closed : IsTwoCocycle F U (adjusted F U c) := by
  intro i j k l W hi hj hk hl
  simp only [adjusted_value, boundaryValue]
  have h := hc i j k l W hi hj hk hl
  abel_nf at h ⊢
  exact h

include hc in
private theorem repeats (i j : ι) (W : Opens X) (hi : W ≤ U i) (hj : W ≤ U j) :
    faceValue F U (adjusted F U c) i i j W hi hi hj = 0 ∧
    faceValue F U (adjusted F U c) i j j W hi hj hj = 0 ∧
    faceValue F U (adjusted F U c) i j i W hi hj hi = 0 := by
  have h₁ := hc i i i j W hi hi hi hj
  have h₂ := hc i j j j W hi hj hj hj
  have h₃ := hc i j i j W hi hj hi hj
  have hleft : faceValue F U c i i j W hi hi hj = faceValue F U c i i i W hi hi hi := by
    apply sub_eq_zero.mp
    simpa only [sub_self, zero_add] using h₁
  have hright : faceValue F U c i j j W hi hj hj = faceValue F U c j j j W hj hj hj := by
    apply eq_of_sub_eq_zero
    rw [show faceValue F U c i j j W hi hj hj - faceValue F U c j j j W hj hj hj =
      -(faceValue F U c j j j W hj hj hj - faceValue F U c i j j W hi hj hj +
        faceValue F U c i j j W hi hj hj - faceValue F U c i j j W hi hj hj) by abel, h₂, neg_zero]
  rw [hleft, hright] at h₃
  simp only [adjusted_value, boundaryValue, corr_value, lt_irrefl, ite_false, ite_true, hleft, hright]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp only [hij, not_lt_of_gt hij, ne_of_lt hij, ne_of_gt hij, ite_false, ite_true]
    constructor
    · abel
    constructor
    · abel
    · have hz := congrArg Neg.neg h₃
      abel_nf at hz ⊢
      exact hz
  · simp
  · simp only [hji, not_lt_of_gt hji, ne_of_lt hji, ne_of_gt hji, ite_false, ite_true]
    exact ⟨by abel, by abel, by abel⟩

include hc in
private theorem alternating : NormalizedTwo F U (adjusted F U c) where
  repeat12 i k W hi hk := (repeats F U c hc i k W hi hk).1
  repeat23 i j W hi hj := (repeats F U c hc i j W hi hj).2.1
  swap12 i j k W hi hj hk := by
    have h := adjusted_closed F U c hc i j i k W hi hj hi hk
    rw [(repeats F U c hc i k W hi hk).1, (repeats F U c hc i j W hi hj).2.2] at h
    apply eq_neg_of_add_eq_zero_left
    simpa only [sub_zero, add_comm] using h
  swap23 i j k W hi hj hk := by
    have h := adjusted_closed F U c hc i j k j W hi hj hk hj
    rw [(repeats F U c hc j k W hj hk).2.2, (repeats F U c hc i j W hi hj).2.1] at h
    apply eq_neg_of_add_eq_zero_left
    rw [show faceValue F U (adjusted F U c) i j k W hi hj hk +
      faceValue F U (adjusted F U c) i k j W hi hk hj =
        -(0 - faceValue F U (adjusted F U c) i k j W hi hk hj + 0 -
          faceValue F U (adjusted F U c) i j k W hi hj hk) by abel, h, neg_zero]

local instance : HasExt.{1} (AbSheaf X) := HasExt.standard _

def sheafClass [Fintype ι] (cover : iSup U = ⊤) : F.H' 2 ⊤ :=
  cechTwoClass U cover (adjusted F U c) (alternating F U c hc) (adjusted_closed F U c hc)

private def coboundary (b : One F U) : Two F U := fun i j k =>
  boundaryValue F U b i j k _ (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) inf_le_right

omit [LinearOrder ι] in
private theorem coboundary_value (b : One F U) (i j k : ι) (W : Opens X)
    (hi : W ≤ U i) (hj : W ≤ U j) (hk : W ≤ U k) :
    faceValue F U (coboundary F U b) i j k W hi hj hk = boundaryValue F U b i j k W hi hj hk := by
  simp only [coboundary, faceValue, boundaryValue, edgeValue, map_sub, map_add, res_comp]

/-- Normalizing the ordered faces preserves the derived class of any descent
of the original cocycle, even when it has nonzero repeated faces. -/
theorem sheafClass_eq_descentClass [Fintype ι] (cover : iSup U = ⊤) (d : TwoDescent U c) :
    sheafClass F U c hc cover = descentClass U d := by
  let b := correction F U c
  let e := boundaryDescent U b (fun i j k W hi hj hk => (coboundary_value F U b i j k W hi hj hk).symm)
  let d' := subtractDescents U d e
  have h := cechTwoClass_eq_descentClass U cover (adjusted F U c) (alternating F U c hc)
    (adjusted_closed F U c hc) d'
  refine h.trans ?_
  rw [show descentClass U d' = descentClass U d - descentClass U e from descentClass_sub U d e,
    boundaryDescent_class, sub_zero]

include hc in
private theorem raw_descent [Fintype ι] (cover : iSup U = ⊤) : Nonempty (TwoDescent U c) := by
  let a := correction F U c
  let e := Classical.choice (twoDescent_nonempty U cover _ (alternating F U c hc) (adjusted_closed F U c hc))
  let d := boundaryDescent U (-a) (fun i j k W hi hj hk => (coboundary_value F U (-a) i j k W hi hj hk).symm)
  have h : adjusted F U c - coboundary F U (-a) = c := by
    funext i j k
    simp only [adjusted, coboundary, boundaryValue, edgeValue, Pi.neg_apply, Pi.sub_apply, map_neg, a]
    abel
  exact ⟨h ▸ subtractDescents U e d⟩

/-- Restricting the original ordered cocycle to a genuine refinement preserves
its derived class for any vertex map, including maps that reverse order. -/
theorem sheafClass_refinement [Fintype ι] {κ : Type} [Fintype κ] [LinearOrder κ] (V : κ → Opens X)
    (ρ : κ → ι) (h : ∀ j, V j ≤ U (ρ j)) (cover : iSup U = ⊤) (cover' : iSup V = ⊤) :
    sheafClass F V (CycleQ2FiniteCechRefinement.restrictTwo U V ρ h c)
      (CycleQ2FiniteCechRefinement.restrictTwo_closed U V ρ h c hc) cover' = sheafClass F U c hc cover := by
  let d := Classical.choice (raw_descent F U c hc cover)
  exact (sheafClass_eq_descentClass F V _ _ cover'
    (CycleQ2FiniteCechRefinement.restrictDescent U V ρ h d)).trans
    (sheafClass_eq_descentClass F U c hc cover d).symm

/-- A regular edge correction on all the common opens suffices to identify
two raw ordered representatives in derived cohomology. -/
theorem eq_of_boundary [Fintype ι] (cover : iSup U = ⊤) (c' : Two F U)
    (hc' : IsTwoCocycle F U c') (b : One F U)
    (hb : ∀ i j k W hi hj hk, boundaryValue F U b i j k W hi hj hk =
      faceValue F U c i j k W hi hj hk - faceValue F U c' i j k W hi hj hk) :
    sheafClass F U c hc cover = sheafClass F U c' hc' cover := by
  apply cechTwoClass_eq_of_difference_boundary U cover _ _ _ _ _ _
    (b - (correction F U c - correction F U c'))
  intro i j k W hi hj hk
  rw [faceValue_sub, adjusted_value, adjusted_value, boundaryValue_sub, boundaryValue_sub, hb]
  abel

/-- On the unnormalized ordered cover the pole boundary gives the Ext
connecting image of the residue of the same pole cochain. -/
theorem sheafClass_connecting [Fintype ι] {S : CategoryTheory.ShortComplex (AbSheaf X)}
    (exactSeq : S.ShortExact) (cover : iSup U = ⊤) (b : One S.X₂ U) (z : Two S.X₁ U)
    (hz : IsTwoCocycle S.X₁ U z)
    (h : ∀ i j k W hi hj hk, boundaryValue S.X₂ U b i j k W hi hj hk =
      CycleQ2CechTwoToDerived.app S.f W (faceValue S.X₁ U z i j k W hi hj hk)) :
    (CycleQ2FiniteCechHOne.cechOneClass U cover (mapOne U S.g b)
      (primitive_image_closed U S z b h)).comp exactSeq.extClass rfl = sheafClass S.X₁ U z hz cover := by
  obtain ⟨d,hd⟩ := CycleQ2FiniteCechConnecting.exists_descent_of_lift U exactSeq cover b z h
  exact hd.trans (sheafClass_eq_descentClass S.X₁ U z hz cover d).symm

omit [LinearOrder ι] in
include hc in
theorem neg_closed : IsTwoCocycle F U (-c) := by
  intro i j k l W hi hj hk hl
  have h := hc i j k l W hi hj hk hl
  simp only [faceValue, Pi.neg_apply, map_neg] at h ⊢
  linear_combination (norm := abel) -h

/-- Reversing the sign of the ordered representative reverses its derived class. -/
theorem sheafClass_neg [Fintype ι] (cover : iSup U = ⊤) :
    sheafClass F U (-c) (neg_closed F U c hc) cover = -sheafClass F U c hc cover := by
  let d := Classical.choice (raw_descent F U c hc cover)
  have z : TwoDescent U (0 : Two F U) := sub_self c ▸ subtractDescents U d d
  have h {a : Two F U} (ha : IsTwoCocycle F U a) (e : a = 0 - c) :
      sheafClass F U a ha cover = -sheafClass F U c hc cover := by
    subst a
    rw [sheafClass_eq_descentClass _ _ _ _ cover (subtractDescents U z d), descentClass_sub,
      descentClass_zero_of_underlying_zero U cover z rfl, zero_sub,
      sheafClass_eq_descentClass _ _ _ _ cover d]
  exact h _ (zero_sub c).symm

end CycleQ2OrderedFaceDescent
end
#print axioms CycleQ2OrderedFaceDescent.sheafClass
#print axioms CycleQ2OrderedFaceDescent.sheafClass_connecting
#print axioms CycleQ2OrderedFaceDescent.sheafClass_refinement

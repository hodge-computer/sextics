import Proposal.NativeModuleCech
import Proposal.GenericTwistLaurentSections

/-!
# Explicit primitives on the actual ordered twist Čech rows

SOURCE-ONLY: elaboration and independent kernel replay are pending.

The published Laurent primitives apply to all ordered pairs and triples,
including repeated vertices. The following maps only identify their actual
intersection opens with the shared tuple-indexed opens. They prove H¹ and
H² vanish on the genuine coefficient-linear module rows, without passing
through a separate derived-cohomology comparison.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2NativeTwistCechVanishing

open AlgebraicGeometry CategoryTheory Opposite
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase coordinateOpen vertexCoefficient)
open CycleQ2HodgeThreefoldTwist (twist)
open CycleQ2GeometricModuleLocalIso (addSheaf)
open CycleQ2InjectiveCech (Sections)
open CycleQ2FiniteInjectiveCech (One Two IsOneCocycle IsTwoCocycle edgeValue faceValue boundaryValue)
open CycleQ2SeedSectionSheafLocal (moduleRes moduleRes_comp moduleRes_refl)
open CycleQ2NativeConormalCech

attribute [local instance] CycleQ2SharedNativeConormalFaces.structuralModule

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)

private theorem pair_le {W : (threefold φ).Opens} (i j : Fin 4)
    (hi : W ≤ coordinateOpen φ i) (hj : W ≤ coordinateOpen φ j) :
    W ≤ opensInter (coordinateOpen φ) ![i,j] := by
  apply le_iInf
  intro a
  fin_cases a
  · exact hi
  · exact hj

private theorem triple_le {W : (threefold φ).Opens} (i j k : Fin 4)
    (hi : W ≤ coordinateOpen φ i) (hj : W ≤ coordinateOpen φ j)
    (hk : W ≤ coordinateOpen φ k) :
    W ≤ opensInter (coordinateOpen φ) ![i,j,k] := by
  apply le_iInf
  intro a
  fin_cases a
  · exact hi
  · exact hj
  · exact hk

private theorem cochain_restrict_congr (M : (threefold φ).Modules) {q : ℕ}
    (c : moduleCochains φ M q) {W : (threefold φ).Opens}
    {α β : Fin (q + 1) → Fin 4} (e : α = β)
    (hα : W ≤ opensInter (coordinateOpen φ) α)
    (hβ : W ≤ opensInter (coordinateOpen φ) β) :
    moduleRes M hα (c α) = moduleRes M hβ (c β) := by
  subst β
  rfl

private def rawOne (M : (threefold φ).Modules) (c : moduleCochains φ M 1) :
    One (addSheaf M) (coordinateOpen φ) := fun i j =>
  moduleRes M (pair_le φ i j inf_le_left inf_le_right) (c ![i,j])

private theorem rawOne_value (M : (threefold φ).Modules) (c : moduleCochains φ M 1)
    (i j : Fin 4) (W : (threefold φ).Opens)
    (hi : W ≤ coordinateOpen φ i) (hj : W ≤ coordinateOpen φ j) :
    edgeValue (addSheaf M) (coordinateOpen φ) (rawOne φ M c) i j W hi hj =
      moduleRes M (pair_le φ i j hi hj) (c ![i,j]) := by
  change moduleRes M (le_inf hi hj)
    (moduleRes M (pair_le φ i j inf_le_left inf_le_right) (c ![i,j])) = _
  exact moduleRes_comp M (pair_le φ i j inf_le_left inf_le_right)
    (le_inf hi hj) (c ![i,j])

private def rawTwo (M : (threefold φ).Modules) (c : moduleCochains φ M 2) :
    Two (addSheaf M) (coordinateOpen φ) := fun i j k =>
  moduleRes M (triple_le φ i j k (inf_le_left.trans inf_le_left)
    (inf_le_left.trans inf_le_right) inf_le_right) (c ![i,j,k])

private theorem rawTwo_value (M : (threefold φ).Modules) (c : moduleCochains φ M 2)
    (i j k : Fin 4) (W : (threefold φ).Opens)
    (hi : W ≤ coordinateOpen φ i) (hj : W ≤ coordinateOpen φ j)
    (hk : W ≤ coordinateOpen φ k) :
    faceValue (addSheaf M) (coordinateOpen φ) (rawTwo φ M c) i j k W hi hj hk =
      moduleRes M (triple_le φ i j k hi hj hk) (c ![i,j,k]) := by
  change moduleRes M (le_inf (le_inf hi hj) hk)
    (moduleRes M (triple_le φ i j k (inf_le_left.trans inf_le_left)
      (inf_le_left.trans inf_le_right) inf_le_right) (c ![i,j,k])) = _
  exact moduleRes_comp M (triple_le φ i j k
    (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) inf_le_right)
    (le_inf (le_inf hi hj) hk) (c ![i,j,k])

private theorem rawOne_closed (M : (threefold φ).Modules) (c : moduleCochains φ M 1)
    (hc : moduleDiff φ M 1 c = 0) :
    IsOneCocycle (addSheaf M) (coordinateOpen φ) (rawOne φ M c) := by
  change (α : Fin 2 → Fin 4) → Γ(M,opensInter (coordinateOpen φ) α) at c
  intro i j k W hi hj hk
  change edgeValue _ _ _ i k W hi hk =
    edgeValue _ _ _ i j W hi hj + edgeValue _ _ _ j k W hj hk
  rw [rawOne_value φ M c i k W hi hk, rawOne_value φ M c i j W hi hj,
    rawOne_value φ M c j k W hj hk]
  let α : Fin 3 → Fin 4 := ![i,j,k]
  let h := triple_le φ i j k hi hj hk
  have hz := congrArg (fun t : moduleCochains φ M 2 => moduleRes M h (t α)) hc
  change moduleRes M h (∑ a : Fin 3, (-1 : ℤ)^a.val •
    moduleRes M (opensInter_le_face (coordinateOpen φ) α a)
      (c (α ∘ a.succAbove))) = moduleRes M h 0 at hz
  rw [Fin.sum_univ_three] at hz
  simp only [map_add, map_zsmul, moduleRes_comp, map_zero] at hz
  have reduce (a : Fin 3) (x y : Fin 4) (hx : W ≤ coordinateOpen φ x)
      (hy : W ≤ coordinateOpen φ y) (e : α ∘ a.succAbove = ![x,y]) :
      moduleRes M (h.trans (opensInter_le_face (coordinateOpen φ) α a))
        (c (α ∘ a.succAbove)) = moduleRes M (pair_le φ x y hx hy) (c ![x,y]) :=
    cochain_restrict_congr φ M c e _ _
  rw [reduce 0 j k hj hk (by funext x; fin_cases x <;> rfl),
    reduce 1 i k hi hk (by funext x; fin_cases x <;> rfl),
    reduce 2 i j hi hj (by funext x; fin_cases x <;> rfl)] at hz
  change (1 : ℤ) • _ + (-1 : ℤ) • _ + (1 : ℤ) • _ = 0 at hz
  simp only [one_zsmul, neg_one_zsmul] at hz
  linear_combination (norm := abel) -hz

private theorem rawTwo_closed (M : (threefold φ).Modules) (c : moduleCochains φ M 2)
    (hc : moduleDiff φ M 2 c = 0) :
    IsTwoCocycle (addSheaf M) (coordinateOpen φ) (rawTwo φ M c) := by
  change (α : Fin 3 → Fin 4) → Γ(M,opensInter (coordinateOpen φ) α) at c
  intro i j k l W hi hj hk hl
  rw [rawTwo_value φ M c j k l W hj hk hl, rawTwo_value φ M c i k l W hi hk hl,
    rawTwo_value φ M c i j l W hi hj hl, rawTwo_value φ M c i j k W hi hj hk]
  let α : Fin 4 → Fin 4 := ![i,j,k,l]
  have h : W ≤ opensInter (coordinateOpen φ) α := by
    apply le_iInf
    intro a
    fin_cases a
    · exact hi
    · exact hj
    · exact hk
    · exact hl
  have hz := congrArg (fun t : moduleCochains φ M 3 => moduleRes M h (t α)) hc
  change moduleRes M h (∑ a : Fin 4, (-1 : ℤ)^a.val •
    moduleRes M (opensInter_le_face (coordinateOpen φ) α a)
      (c (α ∘ a.succAbove))) = moduleRes M h 0 at hz
  rw [Fin.sum_univ_four] at hz
  simp only [map_add, map_zsmul, moduleRes_comp, map_zero] at hz
  have reduce (a : Fin 4) (x y z : Fin 4) (hx : W ≤ coordinateOpen φ x)
      (hy : W ≤ coordinateOpen φ y) (hz : W ≤ coordinateOpen φ z)
      (e : α ∘ a.succAbove = ![x,y,z]) :
      moduleRes M (h.trans (opensInter_le_face (coordinateOpen φ) α a))
        (c (α ∘ a.succAbove)) =
          moduleRes M (triple_le φ x y z hx hy hz) (c ![x,y,z]) :=
    cochain_restrict_congr φ M c e _ _
  rw [reduce 0 j k l hj hk hl (by funext x; fin_cases x <;> rfl),
    reduce 1 i k l hi hk hl (by funext x; fin_cases x <;> rfl),
    reduce 2 i j l hi hj hl (by funext x; fin_cases x <;> rfl),
    reduce 3 i j k hi hj hk (by funext x; fin_cases x <;> rfl)] at hz
  change (1 : ℤ) • _ + (-1 : ℤ) • _ + (1 : ℤ) • _ + (-1 : ℤ) • _ = 0 at hz
  change (moduleRes M (triple_le φ j k l hj hk hl) (c ![j,k,l]) : Γ(M,W)) -
    moduleRes M (triple_le φ i k l hi hk hl) (c ![i,k,l]) +
    moduleRes M (triple_le φ i j l hi hj hl) (c ![i,j,l]) -
    moduleRes M (triple_le φ i j k hi hj hk) (c ![i,j,k]) = 0
  simpa only [sub_eq_add_neg, one_zsmul, neg_one_zsmul] using hz

variable (h : IsUnit (φ vertexCoefficient)) (k : ℤ)

include h in
/-- Every actual ordered degree-one twist cocycle has an original vertex primitive. -/
theorem one_primitive (c : moduleCochains φ (twist φ k) 1)
    (hc : moduleDiff φ (twist φ k) 1 c = 0) :
    ∃ b : moduleCochains φ (twist φ k) 0, moduleDiff φ (twist φ k) 0 b = c := by
  change (α : Fin 2 → Fin 4) → Γ(twist φ k,opensInter (coordinateOpen φ) α) at c
  let M := twist φ k
  obtain ⟨p, hp⟩ := CycleQ2HodgeTwistCoordinates.one_primitive
    (CycleQ2HodgeTwistTorusChart.nativeLaurentSections φ h k)
    (rawOne φ M c) (rawOne_closed φ M c hc)
  change (i : Fin 4) → Γ(M,coordinateOpen φ i) at p
  let b : moduleCochains φ M 0 := fun α =>
    moduleRes M (opensInter_le (coordinateOpen φ) α 0) (p (α 0))
  refine ⟨b, ?_⟩
  funext α
  have he := hp (α 0) (α 1) (opensInter (coordinateOpen φ) α)
    (opensInter_le (coordinateOpen φ) α 0) (opensInter_le (coordinateOpen φ) α 1)
  have hev := rawOne_value φ M c (α 0) (α 1) (opensInter (coordinateOpen φ) α)
    (opensInter_le (coordinateOpen φ) α 0) (opensInter_le (coordinateOpen φ) α 1)
  have he := he.trans hev
  have eh : ![α 0,α 1] = α := by funext j; fin_cases j <;> rfl
  have hr := cochain_restrict_congr φ M c eh
    (pair_le φ (α 0) (α 1) (opensInter_le _ α 0) (opensInter_le _ α 1)) le_rfl
  have hr' := hr.trans (moduleRes_refl M (opensInter (coordinateOpen φ) α) (c α))
  have he' := he.trans hr' 
  change (∑ a : Fin 2, (-1 : ℤ)^a.val •
    moduleRes M (opensInter_le_face (coordinateOpen φ) α a) (b (α ∘ a.succAbove))) = c α
  rw [Fin.sum_univ_two]
  dsimp only [b]
  rw [moduleRes_comp, moduleRes_comp]
  change (1 : ℤ) • moduleRes M _ (p (α 1)) +
    (-1 : ℤ) • moduleRes M _ (p (α 0)) = c α
  have hs : (moduleRes M (opensInter_le (coordinateOpen φ) α 1) (p (α 1)) :
      Γ(M,opensInter (coordinateOpen φ) α)) -
      moduleRes M (opensInter_le (coordinateOpen φ) α 0) (p (α 0)) = c α := he'
  simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hs

include h in
/-- Every actual ordered degree-two twist cocycle has an original edge primitive. -/
theorem two_primitive (c : moduleCochains φ (twist φ k) 2)
    (hc : moduleDiff φ (twist φ k) 2 c = 0) :
    ∃ b : moduleCochains φ (twist φ k) 1, moduleDiff φ (twist φ k) 1 b = c := by
  change (α : Fin 3 → Fin 4) → Γ(twist φ k,opensInter (coordinateOpen φ) α) at c
  let M := twist φ k
  obtain ⟨p, hp⟩ := CycleQ2HodgeTwistCoordinates.two_primitive
    (CycleQ2HodgeTwistTorusChart.nativeLaurentSections φ h k)
    (rawTwo φ M c) (rawTwo_closed φ M c hc)
  change (i j : Fin 4) → Γ(M,coordinateOpen φ i ⊓ coordinateOpen φ j) at p
  let b : moduleCochains φ M 1 := fun α =>
    moduleRes M (le_inf (opensInter_le (coordinateOpen φ) α 0)
      (opensInter_le (coordinateOpen φ) α 1)) (p (α 0) (α 1))
  refine ⟨b, ?_⟩
  funext α
  have he := hp (α 0) (α 1) (α 2) (opensInter (coordinateOpen φ) α)
    (opensInter_le (coordinateOpen φ) α 0) (opensInter_le (coordinateOpen φ) α 1)
    (opensInter_le (coordinateOpen φ) α 2)
  have hev := rawTwo_value φ M c (α 0) (α 1) (α 2) (opensInter (coordinateOpen φ) α)
    (opensInter_le (coordinateOpen φ) α 0) (opensInter_le (coordinateOpen φ) α 1)
    (opensInter_le (coordinateOpen φ) α 2)
  have he := he.trans hev
  have eh : ![α 0,α 1,α 2] = α := by funext j; fin_cases j <;> rfl
  have hr := cochain_restrict_congr φ M c eh
    (triple_le φ (α 0) (α 1) (α 2) (opensInter_le _ α 0)
      (opensInter_le _ α 1) (opensInter_le _ α 2)) le_rfl
  have hr' := hr.trans (moduleRes_refl M (opensInter (coordinateOpen φ) α) (c α))
  have he' := he.trans hr' 
  change (∑ a : Fin 3, (-1 : ℤ)^a.val •
    moduleRes M (opensInter_le_face (coordinateOpen φ) α a) (b (α ∘ a.succAbove))) = c α
  rw [Fin.sum_univ_three]
  dsimp only [b]
  rw [moduleRes_comp, moduleRes_comp, moduleRes_comp]
  change (1 : ℤ) • moduleRes M _ (p (α 1) (α 2)) +
    (-1 : ℤ) • moduleRes M _ (p (α 0) (α 2)) +
    (1 : ℤ) • moduleRes M _ (p (α 0) (α 1)) = c α
  have hs : (moduleRes M (le_inf (opensInter_le (coordinateOpen φ) α 1)
      (opensInter_le (coordinateOpen φ) α 2)) (p (α 1) (α 2)) :
      Γ(M,opensInter (coordinateOpen φ) α)) -
    moduleRes M (le_inf (opensInter_le (coordinateOpen φ) α 0)
      (opensInter_le (coordinateOpen φ) α 2)) (p (α 0) (α 2)) +
    moduleRes M (le_inf (opensInter_le (coordinateOpen φ) α 0)
      (opensInter_le (coordinateOpen φ) α 1)) (p (α 0) (α 1)) = c α := he'
  simpa only [one_zsmul, neg_one_zsmul, sub_eq_add_neg] using hs

include h in
theorem hOne : Subsingleton ((moduleComplex φ (twist φ k)).H 1) := by
  apply subsingleton_of_forall_eq 0
  intro x
  induction x using Submodule.Quotient.induction_on with
  | H c =>
    have hc : moduleDiff φ (twist φ k) 1 c.val = 0 := c.property
    change (moduleComplex φ (twist φ k)).mkH 1 c.val hc = 0
    obtain ⟨b,hb⟩ := one_primitive φ h k c.val hc
    exact ((moduleComplex φ (twist φ k)).mkH_eq_zero_iff 1 c.val hc).mpr
      (((moduleComplex φ (twist φ k)).mem_boundaries_succ_iff 0 c.val).mpr ⟨b,hb⟩)

include h in
theorem hTwo : Subsingleton ((moduleComplex φ (twist φ k)).H 2) := by
  apply subsingleton_of_forall_eq 0
  intro x
  induction x using Submodule.Quotient.induction_on with
  | H c =>
    have hc : moduleDiff φ (twist φ k) 2 c.val = 0 := c.property
    change (moduleComplex φ (twist φ k)).mkH 2 c.val hc = 0
    obtain ⟨b,hb⟩ := two_primitive φ h k c.val hc
    exact ((moduleComplex φ (twist φ k)).mkH_eq_zero_iff 2 c.val hc).mpr
      (((moduleComplex φ (twist φ k)).mem_boundaries_succ_iff 1 c.val).mpr ⟨b,hb⟩)

end CycleQ2NativeTwistCechVanishing

#print axioms CycleQ2NativeTwistCechVanishing.one_primitive
#print axioms CycleQ2NativeTwistCechVanishing.two_primitive
#print axioms CycleQ2NativeTwistCechVanishing.hOne
#print axioms CycleQ2NativeTwistCechVanishing.hTwo

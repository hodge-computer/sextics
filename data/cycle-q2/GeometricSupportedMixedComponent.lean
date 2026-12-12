import Proposal.GeometricSupportedUpperRank

/-! # Detecting a native residue relation from a coefficient of the mixed graph class -/

noncomputable section
open scoped TensorProduct
namespace CycleQ2SupportedFrame
variable {K C V W : Type*} [Field K]
    [AddCommGroup C] [Module K C] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

/-- Evaluate the curve factor of a mixed tensor against a linear functional. -/
def curveCoefficient (l : C →ₗ[K] K) (t : C ⊗[K] V) : V :=
  (TensorProduct.lid K V) (l.rTensor V t)

theorem map_curveCoefficient (l : C →ₗ[K] K) (f : V →ₗ[K] W) (t : C ⊗[K] V) :
    f (curveCoefficient l t) = curveCoefficient l (f.lTensor C t) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b => simp [curveCoefficient]
  | add a b ha hb => simpa only [curveCoefficient, map_add] using congrArg₂ (· + ·) ha hb

/-- Apply a curve functional before or after the spatial pairing. -/
theorem pair_curveCoefficient (l : C →ₗ[K] K) (pair : V →ₗ[K] K) (t : C ⊗[K] V) :
    pair (curveCoefficient l t) = l ((TensorProduct.rid K C) (pair.lTensor C t)) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b => simp [curveCoefficient, mul_comm]
  | add a b ha hb => simpa only [curveCoefficient, map_add] using congrArg₂ (· + ·) ha hb

section Product
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HodgeComputer.CechDeRham
variable {k : Type} [Field k] {X Y : Scheme} [X.IsSeparated] [Y.IsSeparated]
    (c : X ⟶ Spec (CommRingCat.of k)) (s : Y ⟶ Spec (CommRingCat.of k))
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
local notation "D" => KProdData.ofPullback c s
local notation "q" => pullback.fst c s ≫ c
local notation "covP" => Nonempty.intro (KProdData.cover D (Classical.choice hX) (Classical.choice hY))

/-- The degree-(1,3) part of the ordinary class on the actual product. -/
def mixedComponent (z : H_dR q covP 4) : H_dR c hX 1 ⊗[k] H_dR s hY 3 :=
  HdRTensor.proj c hX s hY 1 3 rfl ((H_dR_kunnethEquiv D hX hY covP 4).symm z)

/-- For a fixed test class, orbit averaging commutes with cupping by that test.
It can be applied before any choice of top-degree linear functional. -/
theorem average_cup_fixed (g : Y ⟶ Y) (hg : g ≫ s = s) (test : H_dR s hY 3)
    (hfixed : H_dR_pullback hg hY hY 3 test = test) (x : H_dR s hY 3) :
    orderThreeAverage (H_dR_pullback hg hY hY 6) (H_dR_cup s hY 3 3 x test) =
      H_dR_cup s hY 3 3 (orderThreeAverage (H_dR_pullback hg hY hY 3) x) test := by
  let cup := (H_dR_cup s hY 3 3).flip test
  let a := H_dR_pullback hg hY hY 3
  let b := H_dR_pullback hg hY hY 6
  have he (v : H_dR s hY 3) : b (cup v) = cup (a v) := by
    change H_dR_pullback hg hY hY 6 (H_dR_cup s hY 3 3 v test) = _
    have h := H_dR_pullback_cup s hg hY hY 3 3 v test
    exact h.trans (congrArg (H_dR_cup s hY 3 3 (a v)) hfixed)
  change (3 : k)⁻¹ • (cup x + b (cup x) + b (b (cup x))) = cup ((3 : k)⁻¹ • (x + a x + a (a x)))
  rw [map_smul, map_add, map_add, he, he]

/-- The pushforward of the graph cup with an averaged top-degree functional is
the pairing of the very same averaged mixed tensor with the fixed test. -/
theorem averaged_cup_pushforward (g : Y ⟶ Y) (hg : g ≫ s = s) (z : H_dR q covP 4)
    (test : H_dR s hY 3) (hfixed : H_dR_pullback hg hY hY 3 test = test)
    (tr : H_dR s hY 6 →ₗ[k] k) :
    kunnethPushforward D hX hY covP 1 6 (tr.comp (orderThreeAverage (H_dR_pullback hg hY hY 6)))
        (H_dR_cup q covP 4 3 z (H_dR_pullback (D).h₂ covP hY 3 test)) =
      (TensorProduct.rid k _) ((tr.comp ((H_dR_cup s hY 3 3).flip test)).lTensor (H_dR c hX 1)
        ((orderThreeAverage (H_dR_pullback hg hY hY 3)).lTensor (H_dR c hX 1) (mixedComponent c s hX hY z))) := by
  let a₃ := orderThreeAverage (H_dR_pullback hg hY hY 3)
  let a₆ := orderThreeAverage (H_dR_pullback hg hY hY 6)
  let cup := (H_dR_cup s hY 3 3).flip test
  have h : (tr.comp a₆).comp cup = (tr.comp cup).comp a₃ :=
    LinearMap.ext fun x => congrArg tr (average_cup_fixed s hY g hg test hfixed x)
  have eq := kunnethPushforward_cup_pullback_eq D hX hY covP 1 3 3 6 rfl (tr.comp a₆) z test
  simp only [H_dR_cast_refl, LinearEquiv.refl_apply, LinearEquiv.refl_toLinearMap, LinearMap.id_comp] at eq
  refine eq.trans ?_
  change _ = (TensorProduct.rid k _) (((tr.comp cup).lTensor _) ((a₃.lTensor _) (mixedComponent c s hX hY z)))
  rw [← LinearMap.comp_apply ((tr.comp cup).lTensor _) (a₃.lTensor _), ← LinearMap.lTensor_comp, ← h]
  rfl

/-- Evaluating the curve-valued graph cup against a given functional pairs
the corresponding spatial coefficient with the same fixed test. -/
theorem coefficient_of_averaged_cup (g : Y ⟶ Y) (hg : g ≫ s = s) (z : H_dR q covP 4)
    (test : H_dR s hY 3) (hfixed : H_dR_pullback hg hY hY 3 test = test)
    (tr : H_dR s hY 6 →ₗ[k] k) (l : H_dR c hX 1 →ₗ[k] k) :
    l (kunnethPushforward D hX hY covP 1 6 (tr.comp (orderThreeAverage (H_dR_pullback hg hY hY 6)))
      (H_dR_cup q covP 4 3 z (H_dR_pullback (D).h₂ covP hY 3 test))) =
    tr (H_dR_cup s hY 3 3 (orderThreeAverage (H_dR_pullback hg hY hY 3)
      (curveCoefficient l (mixedComponent c s hX hY z))) test) := by
  rw [averaged_cup_pushforward c s hX hY g hg z test hfixed tr, ← pair_curveCoefficient, ← map_curveCoefficient]
  rfl

/-- A single nonzero spatial coefficient in the frame suffices. Restriction of
that coefficient is zero on the common orbit patch by support of the graph. -/
theorem ker_ne_bot_of_mixed_coefficient {E R : Type} [AddCommGroup E] [Module k E]
    [AddCommGroup R] [Module k R] (U W : Y.Opens) (hU : IsAffineOpen U)
    (hW : Nonempty (FinAffineCover W.toScheme)) (g : Y ⟶ Y) (hg : g ≫ s = s)
    (h₀ : W ≤ U) (h₁ : W ≤ g ⁻¹ᵁ U) (h₂ : W ≤ (g ≫ g) ⁻¹ᵁ U)
    (toField : H_dR (W.ι ≫ s) hW 3 →ₗ[k] R) (frame : E →ₗ[k] H_dR s hY 3)
    (native : E →ₗ[k] R) (z : H_dR q covP 4)
    (hz : H_dR_pullback (KProdHom.ofRestrictRight D U).hP
      ⟨((D).restrictRight U).cover (Classical.choice hX) (FinAffineCover.ofIsAffineOpen hU)⟩ covP 4 z = 0)
    (hframe : (toField.comp (H_dR_pullback (f := W.ι) (sY := s) rfl hW hY 3)).comp frame = native)
    (ht : ∃ l : H_dR c hX 1 →ₗ[k] k,
      let x := orderThreeAverage (H_dR_pullback hg hY hY 3) (curveCoefficient l (mixedComponent c s hX hY z))
      x ≠ 0 ∧ x ∈ LinearMap.range frame) : LinearMap.ker native ≠ ⊥ := by
  obtain ⟨l, hne, u, hu⟩ := ht
  let x := curveCoefficient l (mixedComponent c s hX hY z)
  let covU := Nonempty.intro (FinAffineCover.ofIsAffineOpen hU)
  let res := H_dR_pullback (f := U.ι) (sY := s) rfl covU hY 3
  have hz' : res.lTensor (H_dR c hX 1) (mixedComponent c s hX hY z) = 0 :=
    mixed_restrict_zero (hC := hX) (hT := hY) (hU := hU) z hz
  have hx : res x = 0 := by
    change res (curveCoefficient l _) = 0
    rw [map_curveCoefficient, hz']
    simp [curveCoefficient]
  have hw := averagedPullback_zero_on_subopen s hY g hg U W h₀ h₁ h₂ covU hW 3 x hx
  have hn : native u = 0 := by
    rw [← hframe, LinearMap.comp_apply, LinearMap.comp_apply, hu]
    exact (congrArg toField hw).trans (map_zero _)
  intro hker
  have hu0 : u = 0 := (LinearMap.ker_eq_bot.mp hker) (hn.trans (map_zero _).symm)
  exact hne (hu.symm.trans (hu0 ▸ map_zero _))

end Product

end CycleQ2SupportedFrame
end

#print axioms CycleQ2SupportedFrame.averaged_cup_pushforward

#print axioms CycleQ2SupportedFrame.coefficient_of_averaged_cup
#print axioms CycleQ2SupportedFrame.ker_ne_bot_of_mixed_coefficient

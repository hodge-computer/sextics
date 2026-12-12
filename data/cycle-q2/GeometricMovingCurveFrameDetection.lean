import Proposal.GeometricFixedCoordinateLocus
import Proposal.GeometricSupportedMixedComponent

/-! Detecting a relation among fixed residue columns by cupping the supported graph. -/

noncomputable section
namespace CycleQ2SupportedFrame

/-- An injective family of fixed columns spans the fixed space as soon as its
dimension is bounded by the number of columns. -/
theorem fixed_mem_frame {k V E : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup E] [Module k E] [Module.Finite k E]
    (a : V →ₗ[k] V) (frame : E →ₗ[k] V) (hfixed : a.comp frame = frame)
    (hinj : Function.Injective frame) [Module.Finite k (LinearMap.ker (a - LinearMap.id))]
    (hdim : Module.finrank k (LinearMap.ker (a - LinearMap.id)) ≤ Module.finrank k E)
    (x : V) (hx : a x = x) : x ∈ LinearMap.range frame := by
  let S := LinearMap.ker (a - LinearMap.id)
  have hs (v : E) : frame v ∈ S := sub_eq_zero.mpr (LinearMap.congr_fun hfixed v)
  let L := frame.codRestrict S hs
  have hi : Function.Injective L := fun _ _ h => hinj (congrArg Subtype.val h)
  have hr : Module.finrank k (LinearMap.range L) = Module.finrank k E :=
    LinearMap.finrank_range_of_inj hi
  have hall : LinearMap.range L = ⊤ :=
    Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (hdim.trans hr.ge))
  obtain ⟨v,hv⟩ := (LinearMap.range_eq_top.mp hall) (⟨x,sub_eq_zero.mpr hx⟩ : S)
  exact ⟨v,congrArg Subtype.val hv⟩

/-- Lefschetz trace identities for the generator and its square on a sextic
with nine fixed coordinate orbits give the rank used by the cup criterion. -/
theorem fixed_rank_of_lefschetz {k L V : Type} [Field k] [CharZero k] [Field L]
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    (z : L) (F : MvPolynomial (Fin 5) L) (hpoints : CycleQ2FixedCoordinateLocus.NineFixedOrbits z F)
    (g : V →ₗ[k] V) (h3 : ∀ x, g (g (g x)) = x) (hb : Module.finrank k V = 208)
    (hg : 4 - LinearMap.trace k V g = (Nat.card (CycleQ2FixedCoordinateLocus.RootLabel F) : k))
    (hgg : 4 - LinearMap.trace k V (g.comp g) = (Nat.card (CycleQ2FixedCoordinateLocus.RootLabel F) : k)) :
    Module.finrank k (LinearMap.ker (g - LinearMap.id)) = 66 := by
  rw [hpoints.1] at hg hgg
  apply weighted_sextic_fixed_finrank g h3 hb
  · linear_combination -hg
  · linear_combination -hgg

section Product
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HodgeComputer.CechDeRham
variable {k : Type} [Field k] {X Y : Scheme} [X.IsSeparated] [Y.IsSeparated]
    (c : X ⟶ Spec (CommRingCat.of k)) (s : Y ⟶ Spec (CommRingCat.of k))
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
local notation "D" => KProdData.ofPullback c s
local notation "q" => pullback.fst c s ≫ c
local notation "covP" => Nonempty.intro (KProdData.cover D (Classical.choice hX) (Classical.choice hY))

/-- A nonzero curve-valued cup produces a native kernel vector when the fixed
space has dimension at most the number of independent input coordinates. -/
theorem ker_ne_bot_of_fixed_frame_cup {E R : Type} [AddCommGroup E] [Module k E] [Module.Finite k E]
    [AddCommGroup R] [Module k R] (U W : Y.Opens) (hU : IsAffineOpen U)
    (hW : Nonempty (FinAffineCover W.toScheme)) (g : Y ⟶ Y) (hg : g ≫ s = s)
    (h₀ : W ≤ U) (h₁ : W ≤ g ⁻¹ᵁ U) (h₂ : W ≤ (g ≫ g) ⁻¹ᵁ U)
    (toField : H_dR (W.ι ≫ s) hW 3 →ₗ[k] R) (frame : E →ₗ[k] H_dR s hY 3)
    (native : E →ₗ[k] R) (z : H_dR q covP 4)
    (hz : H_dR_pullback (KProdHom.ofRestrictRight D U).hP
      ⟨((D).restrictRight U).cover (Classical.choice hX) (FinAffineCover.ofIsAffineOpen hU)⟩ covP 4 z = 0)
    (hframe : (toField.comp (H_dR_pullback (f := W.ι) (sY := s) rfl hW hY 3)).comp frame = native)
    (hcube : (g ≫ g) ≫ g = 𝟙 Y)
    (hfixed : (H_dR_pullback hg hY hY 3).comp frame = frame)
    [Module.Finite k (LinearMap.ker (H_dR_pullback hg hY hY 3 - LinearMap.id))]
    (hdim : Module.finrank k (LinearMap.ker (H_dR_pullback hg hY hY 3 - LinearMap.id)) ≤
      Module.finrank k E)
    (test : H_dR s hY 3) (hTest : H_dR_pullback hg hY hY 3 test = test)
    (tr : H_dR s hY 6 →ₗ[k] k)
    (hcup : kunnethPushforward D hX hY covP 1 6
      (tr.comp (orderThreeAverage (H_dR_pullback hg hY hY 6)))
      (H_dR_cup q covP 4 3 z (H_dR_pullback (D).h₂ covP hY 3 test)) ≠ 0) :
    LinearMap.ker native ≠ ⊥ := by
  by_cases hinj : Function.Injective frame
  · obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero k hcup
    let a := H_dR_pullback hg hY hY 3
    let y := curveCoefficient l (mixedComponent c s hX hY z)
    let x := orderThreeAverage a y
    have hx : x ≠ 0 := by
      intro hz
      have he := coefficient_of_averaged_cup c s hX hY g hg z test hTest tr l
      change _ = tr (H_dR_cup s hY 3 3 x test) at he
      rw [hz, map_zero, LinearMap.zero_apply, map_zero] at he
      exact hl he
    have ha : a x = x := by
      have hc := cohomologyPullback_cube s hY g hg hcube 3 y
      change a (a (a y)) = y at hc
      change a ((3 : k)⁻¹ • (y + a y + a (a y))) = (3 : k)⁻¹ • (y + a y + a (a y))
      rw [map_smul, map_add, map_add, hc]
      abel_nf
    exact ker_ne_bot_of_mixed_coefficient c s hX hY U W hU hW g hg h₀ h₁ h₂ toField frame
      native z hz hframe ⟨l, hx, fixed_mem_frame a frame hfixed hinj hdim x ha⟩
  · intro hker
    apply hinj
    have h := LinearMap.ker_eq_bot.mp hker
    rw [← hframe] at h
    exact fun x y hxy => h (congrArg (toField.comp (H_dR_pullback (f := W.ι) (sY := s) rfl hW hY 3)) hxy)

end Product
end CycleQ2SupportedFrame
end

#print axioms CycleQ2SupportedFrame.ker_ne_bot_of_fixed_frame_cup
#print axioms CycleQ2SupportedFrame.fixed_rank_of_lefschetz

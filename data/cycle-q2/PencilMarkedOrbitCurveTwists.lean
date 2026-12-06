import Proposal.PencilMarkedOrbitCurveKernel

/-! Signed hyperplane twists on the original orbit curve, in the same
three frames as the marked surface. All transition units are restrictions
of the original projective-coordinate units under the curve immersion. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2PencilMarkedOrbitCurveTwists
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace CycleQ2SeedProjectiveImageCocycle
  CycleQ2PencilMarkedOrbitCurveKernel CycleQ2HodgeAtlasLine CycleQ2GeometricProjectiveCurve
abbrev C₀ := projectiveCurve 57 1
abbrev U (i : Fin 3) := original ⁻¹ᵁ Patch i
def pull {V : Surface.Opens} {W : C₀.Opens} (h : W ≤ original ⁻¹ᵁ V) := (original.appLE V W h).hom
abbrev pullU {V : Surface.Opens} {W : C₀.Opens} (h : W ≤ original ⁻¹ᵁ V) :=
  Units.map (pull h).toMonoidHom

theorem pull_res {D V : Surface.Opens} {W : C₀.Opens} (a : V ≤ D) (b : W ≤ original ⁻¹ᵁ V) (s : Γ(Surface,D)ˣ) :
    pullU b (Units.map (Surface.presheaf.map (homOfLE a).op).hom.toMonoidHom s) =
      pullU (b.trans (original.preimage_mono a)) s :=
  Units.ext (ConcreteCategory.congr_hom (original.map_appLE b (homOfLE a).op) s.val)

theorem res_pull {D : Surface.Opens} {W V : C₀.Opens} (a : W ≤ V) (b : V ≤ original ⁻¹ᵁ D) (s : Γ(Surface,D)ˣ) :
    Units.map (C₀.presheaf.map (homOfLE a).op).hom.toMonoidHom (pullU b s) = pullU (a.trans b) s :=
  Units.ext (ConcreteCategory.congr_hom (original.appLE_map b (homOfLE a).op) s.val)

def unit (i j : Fin 3) (W : C₀.Opens) (hi : W ≤ U i) (hj : W ≤ U j) : Γ(C₀,W)ˣ :=
  pullU (V := Patch i ⊓ Patch j) (le_inf hi hj) (transitionUnit i j _ inf_le_left inf_le_right)

theorem unit_on (i j : Fin 3) (V : Surface.Opens) (a : V ≤ Patch i) (b : V ≤ Patch j)
    (W : C₀.Opens) (h : W ≤ original ⁻¹ᵁ V) :
    unit i j W (h.trans (original.preimage_mono a)) (h.trans (original.preimage_mono b)) =
      pullU h (transitionUnit i j V a b) := by
  have eq := transitionUnit_restrict i j (Patch i ⊓ Patch j) V (le_inf a b) inf_le_left inf_le_right
  exact (pull_res (le_inf a b) h _).symm.trans (congrArg (pullU h) eq)

theorem unit_self (i : Fin 3) (W : C₀.Opens) (a : W ≤ U i) : unit i i W a a = 1 := by
  exact (unit_on i i (Patch i) le_rfl le_rfl W a).trans
    ((congrArg (pullU a) (transitionUnit_self _ _ _)).trans (map_one _))

theorem unit_comp (i j k : Fin 3) (W : C₀.Opens) (a : W ≤ U i) (b : W ≤ U j) (c : W ≤ U k) :
    unit j k W b c * unit i j W a b = unit i k W a c := by
  let V := Patch i ⊓ (Patch j ⊓ Patch k)
  have hi : V ≤ Patch i := inf_le_left
  have hj : V ≤ Patch j := inf_le_right.trans inf_le_left
  have hk : V ≤ Patch k := inf_le_right.trans inf_le_right
  have h : W ≤ original ⁻¹ᵁ V := le_inf a (le_inf b c)
  exact (congrArg₂ (· * ·) (unit_on j k V hj hk W h) (unit_on i j V hi hj W h)).trans
    (((map_mul (pullU h) _ _).symm.trans (congrArg (pullU h) (transitionUnit_cocycle i j k V hi hj hk))).trans
      (unit_on i k V hi hk W h).symm)

theorem unit_res (i j : Fin 3) {W V : C₀.Opens} (a : W ≤ V) (hi : V ≤ U i) (hj : V ≤ U j) :
    Units.map (C₀.presheaf.map (homOfLE a).op).hom.toMonoidHom (unit i j V hi hj) =
      unit i j W (a.trans hi) (a.trans hj) :=
  res_pull a (V := V) (D := Patch i ⊓ Patch j) (le_inf hi hj) _

def twist (d : ℤ) : Transition U where
  unit i j W hi hj := unit j i W hj hi ^ d
  self i W hi := by rw [unit_self,one_zpow]
  compose i j k W hi hj hk := (mul_zpow _ _ _).symm.trans (congrArg (· ^ d) (unit_comp k j i W hk hj hi))
  restrict i j V W hi hj a := (map_zpow _ _ d).trans (congrArg (· ^ d) (unit_res j i a hj hi))

abbrev lineSheaf (d : ℤ) := CycleQ2GeometricModuleLocalIso.addSheaf (line (twist d))
abbrev frameAt (d : ℤ) (i : Fin 3) (V : C₀.Opens) (h : V ≤ U i) := frame (twist d) i V h

end CycleQ2PencilMarkedOrbitCurveTwists
#print axioms CycleQ2PencilMarkedOrbitCurveTwists.twist

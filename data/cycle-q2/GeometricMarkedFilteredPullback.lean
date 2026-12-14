import Proposal.GeometricRelativeHodgePullback
import Proposal.GeometricFilteredCup
import Proposal.GeometricDoublePoleCechAssembly

/-! The degree-seven cup on a smooth fourfold is represented by the ordered two-form edge
of the double-pole test on the spatial factor.

Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2MarkedFilteredPullback
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham CycleQ2DoublePoleCech CycleQ2FilteredCup
universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}}
  {s : X ⟶ Spec (CommRingCat.of K)} {t : Y ⟶ Spec (CommRingCat.of K)}
  {f : X ⟶ Y} (hf : f ≫ t = s) (U : FinAffineCover X) (V : FinAffineCover Y)
  (ρ : Fin U.m → Fin V.m) (hρ : ∀ i, U.open_ i ≤ f ⁻¹ᵁ V.open_ (ρ i))
def pullRow (p q : ℕ) (a : cechObj t V.open_ p q) : cechObj s U.open_ p q :=
  CycleQ2RelativeHodgePullback.pull hf U.open_ V.open_ ρ hρ p q a

theorem pull_cochain (r : cechObj t V.open_ 3 0) (q : cechObj t V.open_ 2 1) :
    (pullbackChainMap hf U V ρ hρ).f 3 (cochain t V r q) =
      cochain s U (pullRow hf U V ρ hρ 3 0 r) (pullRow hf U V ρ hρ 2 1 q) := by
  funext p k h α
  have hh : p+k=3 := h.down
  have cases : (p=0 ∧ k=3) ∨ (p=1 ∧ k=2) ∨ (p=2 ∧ k=1) ∨ (p=3 ∧ k=0) := by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · change deRhamMap _ 0 (0+0) = 0+0; simp
  · change deRhamMap _ 1 (0+0) = 0+0; simp
  · change deRhamMap _ 2 (0+q (ρ ∘ α)) = 0+deRhamMap _ 2 (q (ρ ∘ α)); simp
  · change deRhamMap _ 3 (r (ρ ∘ α)+0) = deRhamMap _ 3 (r (ρ ∘ α))+0; simp

/-- On a smooth surface, the ordinary pullback is represented by the coherent
two-form edge alone. The equality holds on every subordinate finite affine cover. -/
theorem surface_pullback [X.IsSeparated] [Y.IsSeparated] [SmoothOfRelativeDimension 2 s]
    (covX : Nonempty (FinAffineCover X)) (covY : Nonempty (FinAffineCover Y))
    (R : ResidueSections t V) :
    let a := cochain s U 0 (pullRow hf U V ρ hρ 2 1 R.edges)
    ∃ ha : (cechDeRhamComplex s U).d 3 a = 0,
      H_dR_pullback hf covX covY 3 (R.cohomologyClass covY) =
        H_dR_equiv s covX U 3 ((cechDeRhamComplex s U).mkH 3 a ha) := by
  let m := pullbackChainMap hf U V ρ hρ
  let c := cochain t V R.vertices R.edges
  have hc : (cechDeRhamComplex t V).d 3 c = 0 :=
    closed t V _ _ R.d_vertices R.d_edges R.δ_edges
  have hp : (cechDeRhamComplex s U).d 3 (m.f 3 c) = 0 :=
    (m.comm_apply 3 c).trans ((congrArg (m.f (3+1)) hc).trans (map_zero _))
  have e : m.f 3 c = cochain s U 0 (pullRow hf U V ρ hρ 2 1 R.edges) := by
    rw [show m.f 3 c = _ from pull_cochain hf U V ρ hρ R.vertices R.edges]
    rw [(cech_forms_vanish s U (n := 2) (p := 3) (by decide) 0).elim
      (pullRow hf U V ρ hρ 3 0 R.vertices) 0]
  refine ⟨e ▸ hp, ?_⟩
  rw [H_dR_pullback_eq_pullbackChainMap hf covX covY U V ρ hρ]
  simp only [ResidueSections.cohomologyClass, globalClass, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, KChainMap.mapH_mkH]
  apply congrArg (H_dR_equiv s covX U 3)
  have same {x y : (cechDeRhamComplex s U).obj 3} (hx hy) (h : x = y) :
      (cechDeRhamComplex s U).mkH 3 x hx = (cechDeRhamComplex s U).mkH 3 y hy := by
    subst y
    rfl
  exact same _ _ e

variable [X.IsSeparated] [Y.IsSeparated] [SmoothOfRelativeDimension 4 s]
  (covX : Nonempty (FinAffineCover X)) (covY : Nonempty (FinAffineCover Y))
  (R : ResidueSections t V) (z : (cechDeRhamBicomplex s U).totObj 4)
  (hz : (cechDeRhamBicomplex s U).totD 4 z = 0) (hfil : FiltrationTwo s U z)

def topRow : (cechDeRhamBicomplex s U).totObj 7 :=
  (cechDeRhamBicomplex s U).totSingle (rfl : 4+3=7)
    (cechCupTerm s U 2 2 2 1 (z 2 2 ⟨rfl⟩) (pullRow hf U V ρ hρ 2 1 R.edges))

omit [Y.IsSeparated] in
include hfil in
theorem cup_cochain : cechCup s U 4 3 z ((pullbackChainMap hf U V ρ hρ).f 3 (cochain t V R.vertices R.edges)) =
    topRow hf U V ρ hρ R z := by
  rw [pull_cochain]
  exact doublePole_cup s U z _ _ hfil

include hfil in
/-- Apply to any filtered representative of the ordinary graph class on the smooth curve product. -/
theorem cup_class :
    ∃ h : (cechDeRhamBicomplex s U).totD 7 (topRow hf U V ρ hρ R z) = 0,
      H_dR_cup s covX 4 3 (H_dR_equiv s covX U 4 ((cechDeRhamComplex s U).mkH 4 z hz))
          (H_dR_pullback hf covX covY 3 (R.cohomologyClass covY)) =
        H_dR_equiv s covX U 7 ((cechDeRhamComplex s U).mkH 7 (topRow hf U V ρ hρ R z) h) := by
  let m := pullbackChainMap hf U V ρ hρ
  let y := cochain t V R.vertices R.edges
  have hy : (cechDeRhamComplex t V).d 3 y = 0 := closed t V _ _ R.d_vertices R.d_edges R.δ_edges
  have hmy : (cechDeRhamComplex s U).d 3 (m.f 3 y) = 0 := by
    exact (m.comm_apply 3 y).trans ((congrArg (m.f (3+1)) hy).trans (map_zero _))
  have e := cup_cochain hf U V ρ hρ R z hfil
  have hcup : (cechDeRhamBicomplex s U).totD 7 (cechCup s U 4 3 z (m.f 3 y)) = 0 := by
    have hmy' : (cechDeRhamBicomplex s U).totD 3 (m.f 3 y) = 0 := hmy
    have hd := cechCup_totD s U 4 3 z (m.f 3 y)
    simpa only [hz,hmy',map_zero,LinearMap.zero_apply,smul_zero,add_zero] using hd
  refine ⟨e ▸ hcup,?_⟩
  rw [H_dR_cup_eq_cechCupH s covX U 4 3,H_dR_pullback_eq_pullbackChainMap hf covX covY U V ρ hρ]
  simp only [ResidueSections.cohomologyClass,globalClass,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  apply congrArg (H_dR_equiv s covX U 7)
  change cechCupH s U 4 3
    ((H_dR_equiv s covX U 4).symm ((H_dR_equiv s covX U 4) _))
    ((H_dR_equiv s covX U 3).symm ((H_dR_equiv s covX U 3) _)) = _
  rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
  change cechCupH s U 4 3 ((cechDeRhamComplex s U).mkH 4 z hz) (m.mapH 3 ((cechDeRhamComplex t V).mkH 3 y hy)) = _
  rw [KChainMap.mapH_mkH]
  change (cechDeRhamComplex s U).mkH 7 (cechCup s U 4 3 z (m.f 3 y)) _ = _
  have same {a b : (cechDeRhamBicomplex s U).totObj 7} (ha hb) (h : a=b) :
      (cechDeRhamComplex s U).mkH 7 a ha = (cechDeRhamComplex s U).mkH 7 b hb := by subst b; rfl
  exact same _ _ e

end CycleQ2MarkedFilteredPullback
#print axioms CycleQ2MarkedFilteredPullback.cup_class
#print axioms CycleQ2MarkedFilteredPullback.surface_pullback

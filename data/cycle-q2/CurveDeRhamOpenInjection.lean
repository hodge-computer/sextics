import Proposal.CurveCechPrimitiveGluing
import Proposal.CurveOpenGermComparison

/-!
# Degree-one restriction on the original cover-independent de Rham carrier

This proof restricts an actual total cocycle, reads a boundary on one
nonempty source chart, and glues its generic primitive on the target's
original affine cover. The only chart assumptions are finite-type Dedekind
section rings of dimension one; no cohomological injection is assumed.

Prepared with OpenAI ChatGPT assistance. Development elaboration and independent
kernel replay are recorded separately. The hypotheses must still be instantiated for the
chosen complete parameter curve of the certificate.
-/

set_option autoImplicit false

noncomputable section
namespace CycleQ2CurveDeRhamOpenInjection

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open HodgeComputer.CechDeRham CycleQ2CurveGenericSections
open CycleQ2CurveCechPrimitiveGluing CycleQ2CurveOpenGermComparison
open scoped KaehlerDifferential

variable {k : Type} [Field k] [CharZero k] {X Y : Scheme.{0}}
  [IsIntegral X] [X.IsSeparated] [Y.IsSeparated] [Nonempty Y]
  (s : X ⟶ Spec (CommRingCat.of k)) (j : Y ⟶ X) [IsOpenImmersion j]
  (V : FinAffineCover X)
  [∀ i, Nonempty (V.open_ i)]
  [∀ α : Fin 1 → Fin V.m, IsDedekindDomain (Sec s (V.inter α))]
  [∀ α : Fin 1 → Fin V.m, Algebra.FiniteType k (Sec s (V.inter α))]

theorem pullbackChainMap_one_injective
    (hA : ∀ α : Fin 1 → Fin V.m, ¬ IsField (Sec s (V.inter α)))
    (hrank : Module.finrank (GenericField s) Ω[GenericField s⁄k] = 1)
    (U : FinAffineCover Y) (ρ : Fin U.m → Fin V.m)
    (hρ : ∀ i, U.open_ i ≤ j ⁻¹ᵁ V.open_ (ρ i)) :
    Function.Injective ((pullbackChainMap (f := j) (sX := j ≫ s) (sY := s)
      rfl U V ρ hρ).mapH 1) := by
  let f := pullbackChainMap (f := j) (sX := j ≫ s) (sY := s) rfl U V ρ hρ
  let C := cechDeRhamComplex s V
  let D := cechDeRhamComplex (j ≫ s) U
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  have hy : y ∈ ⨆ i, U.open_ i := by rw [U.covers]; trivial
  rw [Opens.mem_iSup] at hy
  obtain ⟨i₀, hi₀⟩ := hy
  let α₀ : Fin 1 → Fin U.m := fun _ => i₀
  let W := U.inter α₀
  letI : Nonempty W := ⟨⟨y, (mem_opensInter U.open_ α₀ y).mpr (fun _ => hi₀)⟩⟩
  let hW : W ≤ j ⁻¹ᵁ V.inter (ρ ∘ α₀) := by
    intro z hz
    apply (mem_opensInter V.open_ (ρ ∘ α₀) (j z)).mpr
    intro a
    exact hρ (α₀ a) ((mem_opensInter U.open_ α₀ z).mp hz a)
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  obtain ⟨⟨c, hc⟩, rfl⟩ := (C.boundariesInCycles 1).mkQ_surjective x
  change C.d 1 c = 0 at hc
  change f.mapH 1 (C.mkH 1 c hc) = 0 at hx
  have hc' : D.d 1 (f.f 1 c) = 0 := by rw [f.comm_apply, hc, map_zero]
  have hx' : D.mkH 1 (f.f 1 c) hc' = 0 := hx
  obtain ⟨a, ha⟩ := (D.mem_boundaries_succ_iff 0 (f.f 1 c)).mp
    ((D.mkH_eq_zero_iff 1 (f.f 1 c) hc').mp hx')
  have hvertex0 := congrArg (fun z : D.obj 1 => z 1 0 ⟨rfl⟩ α₀) ha
  let B := cechDeRhamBicomplex (j ≫ s) U
  let a' : B.totObj 0 := a
  have hd := congrFun (KBicomplex.totD_succ_zero B 0 0 ⟨rfl⟩ a') α₀
  have hvertex := hd.symm.trans hvertex0
  change deRhamDiff k (Sec (j ≫ s) W) 0 (a 0 0 ⟨rfl⟩ α₀) =
    deRhamMap (secPullback (f := j) (sX := j ≫ s) (sY := s) rfl hW) 1
      (c 1 0 ⟨rfl⟩ (ρ ∘ α₀)) at hvertex
  let b := deRhamMap (toTargetField s j W) 0 (a 0 0 ⟨rfl⟩ α₀)
  have hb : deRhamDiff k (GenericField s) 0 b =
      atGeneric s V 1 0 (c 1 0 ⟨rfl⟩) (fun _ => ρ i₀) := by
    dsimp only [b]
    rw [← deRhamMap_diff, hvertex, deRhamMap_pullback]
    rfl
  exact class_zero_of_vertex_primitive s V hA hrank c hc (ρ i₀) b hb

/-- Restriction to a nonempty open is injective in degree one on the
original `H_dR` carrier, under concrete affine curve-ring hypotheses. -/
theorem H_dR_pullback_one_injective
    (hA : ∀ α : Fin 1 → Fin V.m, ¬ IsField (Sec s (V.inter α)))
    (hrank : Module.finrank (GenericField s) Ω[GenericField s⁄k] = 1)
    (hY : Nonempty (FinAffineCover Y)) (hX : Nonempty (FinAffineCover X)) :
    Function.Injective
      (H_dR_pullback (f := j) (sX := j ≫ s) (sY := s) rfl hY hX 1) := by
  obtain ⟨U, ρ, hρ⟩ := FinAffineCover.exists_refining_preimage hY j V
  rw [H_dR_pullback_eq_pullbackChainMap rfl hY hX U V ρ hρ 1]
  exact (H_dR_equiv (j ≫ s) hY U 1).injective.comp
    ((pullbackChainMap_one_injective s j V hA hrank U ρ hρ).comp
      (H_dR_equiv s hX V 1).symm.injective)

end CycleQ2CurveDeRhamOpenInjection
end

#print axioms CycleQ2CurveDeRhamOpenInjection.pullbackChainMap_one_injective
#print axioms CycleQ2CurveDeRhamOpenInjection.H_dR_pullback_one_injective

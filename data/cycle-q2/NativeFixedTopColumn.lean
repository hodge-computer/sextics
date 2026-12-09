import Proposal.NativeTopFormGlobalSections
import Proposal.NativeTopFormAction
import Proposal.NativeFixedDeRham

/-! # The original top-form fixed column vanishes

Actual constant global sections generate the original H0 of ordinary
three-forms. The original scheme automorphism acts on each canonical
residue by z squared. Prepared with OpenAI ChatGPT assistance.
-/
set_option autoImplicit false
noncomputable section
namespace CycleQ2NativeFixedTopColumn

open AlgebraicGeometry CategoryTheory
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase coordinateOpen vertexCoefficient)
open CycleQ2HodgeThreefoldTwist (twist)
open CycleQ2HodgeEulerContractionCharts (gradientEntry)
open CycleQ2HodgeNormalFirstChart (polynomial)
open CycleQ2NativeConormalCech
open CycleQ2NativeCanonicalTopCech (topFormComplex toTopCochain toTopCochain_comm)
open CycleQ2NativeCanonicalTwoCech (tupleSubmonoid tuple_localization)
open CycleQ2NativeConstantGlobalSections (constantSection)
open CycleQ2NativeModuleGlobalSections (globalCochain globalCochain_closed)
open CycleQ2NativeTopFormGlobalSections (canonicalClass canonicalClass_surjective)
open CycleQ2GenericOrbitAction (modelIso model_over)

attribute [local instance] CycleQ2SharedNativeConormalFaces.structuralModule

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)
    (hg : ∀ i : Fin 4, Ideal.span (Set.range (gradientEntry (polynomial φ i))) = ⊤)
    (h : IsUnit (φ vertexCoefficient)) (z : K) (hz : z ^ 3 = 1)

local instance modelSeparated : (threefold φ).IsSeparated := by
  change (Proj _).IsSeparated
  infer_instance

private abbrev action :=
  CycleQ2CechFixedH3Dimension.action (model_over φ z hz)
    (CycleQ2NativeFixedDeRham.coordinateCover φ h)
    (CycleQ2NativeFixedDeRham.coordinateCover_stable φ h z hz)

def canonicalCochain (c : K) : cechObj (toBase φ) (coordinateOpen φ) 3 0 :=
  toTopCochain φ hg 0 (globalCochain φ (twist φ 0) (constantSection φ c))

theorem canonicalCochain_closed (c : K) :
    cechDiff (toBase φ) (coordinateOpen φ) 3 0 (canonicalCochain φ hg c) = 0 := by
  rw [canonicalCochain, toTopCochain_comm, globalCochain_closed, map_zero]

theorem canonicalClass_mkH (c : K) :
    canonicalClass φ hg c =
      (topFormComplex φ).mkH 0 (canonicalCochain φ hg c)
        (canonicalCochain_closed φ hg c) := rfl

theorem canonicalCochain_action (c : K) :
    (action φ h z hz).f 3 0 (canonicalCochain φ hg c) =
      z ^ 2 • canonicalCochain φ hg c := by
  funext α
  let hτ := CycleQ2RelativeHodgePullback.inter_le (coordinateOpen φ) (coordinateOpen φ) id
    (CycleQ2NativeFixedDeRham.coordinateCover_stable φ h z hz) α
  exact CycleQ2NativeTopFormAction.constant_pullback φ hg (α 0)
    (opensInter (coordinateOpen φ) α) (opensInter_le (coordinateOpen φ) α 0)
    (tupleSubmonoid φ α) (tuple_localization φ α) z hz hτ c

theorem canonicalClass_action (c : K) :
    ((action φ h z hz).columnMap 3).mapH 0 (canonicalClass φ hg c) =
      z ^ 2 • canonicalClass φ hg c := by
  rw [canonicalClass_mkH, KChainMap.mapH_mkH]
  change ((topFormComplex φ).boundariesInCycles 0).mkQ _ =
    z ^ 2 • ((topFormComplex φ).boundariesInCycles 0).mkQ _
  rw [← map_smul]
  apply congrArg ((topFormComplex φ).boundariesInCycles 0).mkQ
  apply Subtype.ext
  exact canonicalCochain_action φ hg h z hz c

include hg in
theorem action_scalar (x : (topFormComplex φ).H 0) :
    ((action φ h z hz).columnMap 3).mapH 0 x = z ^ 2 • x := by
  obtain ⟨c, rfl⟩ := canonicalClass_surjective φ hg h x
  exact canonicalClass_action φ hg h z hz c

include hg in
theorem fixed_eq_zero (hne : z ^ 2 ≠ 1)
    (x : CycleQ2NativeFixedDeRham.FixedColumn φ h z hz 3 0) : x.val = 0 := by
  have hx : ((action φ h z hz).columnMap 3).mapH 0 x.val = x.val :=
    sub_eq_zero.mp x.property
  have he := action_scalar φ hg h z hz x.val
  rw [hx] at he
  have hs : (z ^ 2 - 1) • x.val = 0 := by
    rw [sub_smul, one_smul, ← he, sub_self]
  exact (smul_eq_zero.mp hs).resolve_left (sub_ne_zero.mpr hne)

include hg in
theorem fixed_finite_and_finrank_zero (hne : z ^ 2 ≠ 1) :
    Module.Finite K (CycleQ2NativeFixedDeRham.FixedColumn φ h z hz 3 0) ∧
      Module.finrank K (CycleQ2NativeFixedDeRham.FixedColumn φ h z hz 3 0) = 0 := by
  letI : Subsingleton (CycleQ2NativeFixedDeRham.FixedColumn φ h z hz 3 0) :=
    ⟨fun x y => Subtype.ext ((fixed_eq_zero φ hg h z hz hne x).trans
      (fixed_eq_zero φ hg h z hz hne y).symm)⟩
  exact ⟨inferInstance, Module.finrank_zero_of_subsingleton⟩

end CycleQ2NativeFixedTopColumn
end
#print axioms CycleQ2NativeFixedTopColumn.action_scalar
#print axioms CycleQ2NativeFixedTopColumn.fixed_finite_and_finrank_zero

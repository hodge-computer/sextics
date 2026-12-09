import Proposal.NativeTopFormGlobalSections
import Proposal.NativeTopFormAction
import Proposal.NativeFixedDeRham
import Proposal.CechColumnArbitraryKernelBound
import Proposal.KComplexClassFormulas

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

private def topAction : KChainMap (topFormComplex φ) (topFormComplex φ) :=
  CycleQ2CechColumnPullback.columnAction (model_over φ z hz)
    (CycleQ2NativeFixedDeRham.coordinateCover φ h)
    (CycleQ2NativeFixedDeRham.coordinateCover_stable φ h z hz) 3

omit [CharZero K] in
private theorem complex_eq : topFormComplex φ =
    cechCohomComplex (toBase φ) (CycleQ2NativeFixedDeRham.coordinateCover φ h).open_ 3 := rfl

private theorem action_heq : HEq (topAction φ h z hz)
    (CycleQ2CechColumnPullback.columnAction
      (K := K) (X := threefold φ) (s := toBase φ) (g := (modelIso φ z hz).hom)
      (model_over φ z hz) (CycleQ2NativeFixedDeRham.coordinateCover φ h)
      (CycleQ2NativeFixedDeRham.coordinateCover_stable φ h z hz) 3) := HEq.rfl

private def constantCochain (c : K) : (moduleComplex φ (twist φ 0)).obj 0 :=
  globalCochain φ (twist φ 0) (constantSection φ c)

omit [CharZero K] in
private theorem constantCochain_closed (c : K) :
    (moduleComplex φ (twist φ 0)).d 0 (constantCochain φ c) = 0 :=
  globalCochain_closed φ (twist φ 0) (constantSection φ c)

def canonicalCochain (c : K) : (topFormComplex φ).obj 0 :=
  (CycleQ2NativeCanonicalTopCech.toTopChain φ hg).f 0 (constantCochain φ c)

theorem canonicalCochain_closed (c : K) :
    (topFormComplex φ).d 0 (canonicalCochain φ hg c) = 0 := by
  change (topFormComplex φ).d 0
    ((CycleQ2NativeCanonicalTopCech.toTopChain φ hg).f 0 (constantCochain φ c)) = 0
  exact ((CycleQ2NativeCanonicalTopCech.toTopChain φ hg).comm_apply 0 (constantCochain φ c)).trans
    ((congrArg ((CycleQ2NativeCanonicalTopCech.toTopChain φ hg).f (0 + 1))
      (constantCochain_closed φ c)).trans (map_zero _))

private theorem canonicalClass_mapH (c : K) :
    canonicalClass φ hg c =
      (CycleQ2NativeCanonicalTopCech.toTopChain φ hg).mapH 0
        (CycleQ2NativeConstantGlobalSections.constantClass φ c) :=
  CycleQ2KComplexPointwiseEquiv.cohomologyEquiv_apply
    (CycleQ2NativeCanonicalTopCech.toTopChain φ hg)
    (CycleQ2NativeCanonicalTopCech.toTopChain_bijective φ hg) 0
    (CycleQ2NativeConstantGlobalSections.constantClass φ c)

omit [CharZero K] in
private theorem constantClass_mkH (c : K) :
    CycleQ2NativeConstantGlobalSections.constantClass φ c =
      (moduleComplex φ (twist φ 0)).mkH 0
        (constantCochain φ c) (constantCochain_closed φ c) := rfl

private theorem toTopChain_ofNat (q : ℕ) (c : moduleCochains φ (twist φ 0) q) :
    (CycleQ2NativeCanonicalTopCech.toTopChain φ hg).f (Int.ofNat q) c =
      toTopCochain φ hg q c := rfl

theorem canonicalClass_mkH (c : K) :
    canonicalClass φ hg c =
      (topFormComplex φ).mkH 0 (canonicalCochain φ hg c)
        (canonicalCochain_closed φ hg c) := by
  refine (canonicalClass_mapH φ hg c).trans ?_
  refine (congrArg ((CycleQ2NativeCanonicalTopCech.toTopChain φ hg).mapH 0)
    (constantClass_mkH φ c)).trans ?_
  exact KChainMap.mapH_mkH (CycleQ2NativeCanonicalTopCech.toTopChain φ hg) 0
    (constantCochain φ c) (constantCochain_closed φ c)

theorem canonicalCochain_action (c : K) :
    (topAction φ h z hz).f 0 (canonicalCochain φ hg c) =
      z ^ 2 • canonicalCochain φ hg c := by
  funext α
  let hτ := CycleQ2RelativeHodgePullback.inter_le (coordinateOpen φ) (coordinateOpen φ) id
    (CycleQ2NativeFixedDeRham.coordinateCover_stable φ h z hz) α
  exact CycleQ2NativeTopFormAction.constant_pullback φ hg (α 0)
    (opensInter (coordinateOpen φ) α) (opensInter_le (coordinateOpen φ) α 0)
    (tupleSubmonoid φ α) (tuple_localization φ α) z hz hτ c

theorem canonicalClass_action (c : K) :
    (topAction φ h z hz).mapH 0 (canonicalClass φ hg c) =
      z ^ 2 • canonicalClass φ hg c := by
  have he := CycleQ2KComplexClassFormulas.mapH_mkH_scalar
    (topAction φ h z hz) 0 (canonicalCochain φ hg c)
    (canonicalCochain_closed φ hg c) (z ^ 2)
    (canonicalCochain_action φ hg h z hz c)
  exact (congrArg ((topAction φ h z hz).mapH 0) (canonicalClass_mkH φ hg c)).trans
    (he.trans (congrArg (fun x : (topFormComplex φ).H 0 => z ^ 2 • x)
      (canonicalClass_mkH φ hg c).symm))

include hg in
theorem action_scalar (x : (topFormComplex φ).H 0) :
    (topAction φ h z hz).mapH 0 x = z ^ 2 • x := by
  obtain ⟨c, rfl⟩ := canonicalClass_surjective φ hg h x
  exact canonicalClass_action φ hg h z hz c

include hg in
theorem fixed_eq_zero (hne : z ^ 2 ≠ 1)
    (x : LinearMap.ker ((topAction φ h z hz).mapH 0 - LinearMap.id)) : x.val = 0 := by
  have hx : (topAction φ h z hz).mapH 0 x.val = x.val :=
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
  let : Subsingleton (LinearMap.ker ((topAction φ h z hz).mapH 0 - LinearMap.id)) :=
    ⟨fun x y => Subtype.ext ((fixed_eq_zero φ hg h z hz hne x).trans
      (fixed_eq_zero φ hg h z hz hne y).symm)⟩
  have hb : Module.Finite K (LinearMap.ker ((topAction φ h z hz).mapH 0 - LinearMap.id)) ∧
      Module.finrank K (LinearMap.ker ((topAction φ h z hz).mapH 0 - LinearMap.id)) = 0 :=
    ⟨inferInstance, Module.finrank_zero_of_subsingleton⟩
  exact CycleQ2CechColumnArbitraryKernelBound.finite_finrank_zero
    (K := K) (X := threefold φ) (s := toBase φ) (g := (modelIso φ z hz).hom)
    (model_over φ z hz) (CycleQ2NativeFixedDeRham.coordinateCover φ h)
    (CycleQ2NativeFixedDeRham.coordinateCover_stable φ h z hz) 3
    (topFormComplex φ) (complex_eq φ h)
    (topAction φ h z hz) (action_heq φ h z hz) 0 hb

end CycleQ2NativeFixedTopColumn
end
#print axioms CycleQ2NativeFixedTopColumn.action_scalar
#print axioms CycleQ2NativeFixedTopColumn.fixed_finite_and_finrank_zero

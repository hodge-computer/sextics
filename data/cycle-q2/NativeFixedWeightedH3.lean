import Proposal.NativeZeroTwistRow
import Proposal.NativeOrderedTopComparison
import Proposal.NativeStructureTraceAction
import Proposal.NativeStructureTraceLinear
import Proposal.NativeFixedDeRham
import Proposal.CechColumnArbitraryKernelBound
import Proposal.NativeCanonicalTopCech
import Proposal.NativeConstantGlobalSections
import Proposal.NativeTopFormAction
import Proposal.KComplexClassFormulas
import Proposal.NativeCanonicalTwoAction
import Proposal.OrderThreeTwistedCharacter
import Proposal.NativeCanonicalPolynomialAction
import Proposal.GenericFixedPolynomialImage
import Proposal.NativeNegativeFixedBound

/-!
# The four column bounds for invariant third de Rham cohomology

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-!
## Vanishing of the actual fixed structure-sheaf column

Verification status and exact-source receipts are recorded in the checkpoint manifest.

The original ordered zero-form cocycle is evaluated on (0,1,2,3) and
restricted to the actual projective torus. The published structure trace
detects its class by the explicit Laurent primitive on every ordered
triple. The actual scheme action has character z on this trace. Therefore
the fixed column is zero whenever z is not one.
-/

noncomputable section
namespace CycleQ2NativeFixedStructureColumn

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase coordinateOpen vertexCoefficient)
open CycleQ2HodgeThreefoldTwist (twist chartFrame)
open CycleQ2HodgeTwistAnchor (torus torus_le)
open CycleQ2HodgeTwistTorusChart
  (structureTopSectionTrace nativeLaurentSections twistTopSectionTrace_frame)
open CycleQ2NativeConormalCech
open CycleQ2NativeZeroTwistRow
open CycleQ2NativeOrderedTopComparison
open CycleQ2DeRhamZeroCarrier (coefficientEquiv coefficient_pullback)
open CycleQ2NativeTwistCoordinatesLinear (nativeNegativeMap)
open CycleQ2GenericOrbitAction (modelIso model_over)

attribute [local instance] CycleQ2SharedNativeConormalFaces.structuralModule

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)
  (h : IsUnit (φ vertexCoefficient))

local instance modelSeparated : (threefold φ).IsSeparated := by
  change (Proj _).IsSeparated
  infer_instance

private def canonicalTuple : Fin 4 → Fin 4 := ![0,1,2,3]

omit [CharZero K] in
private theorem torus_le_canonical :
    torus φ ≤ opensInter (coordinateOpen φ) canonicalTuple :=
  le_iInf fun i => torus_le φ (canonicalTuple i)

/-- The original trace, with the structural field action of Sec. -/
def sectionTrace : Sec (toBase φ) (torus φ) →ₗ[K] K :=
  CycleQ2NativeStructureTraceLinear.structureTraceLinear φ h

/-- Trace of the canonical entry of an actual ordered zero-form cochain. -/
def traceCochain : (zeroFormComplex φ).obj 3 →ₗ[K] K where
  toFun c := sectionTrace φ h
    (coefficientEquiv (K := K) (A := Sec (toBase φ) (torus φ))
      (deRhamSecRes (toBase φ) (torus_le_canonical φ) 0 (c canonicalTuple)))
  map_add' c d := by
    change sectionTrace φ h
      (coefficientEquiv (K := K) (A := Sec (toBase φ) (torus φ))
        (deRhamSecRes (toBase φ) (torus_le_canonical φ) 0
          (c canonicalTuple + d canonicalTuple))) = _
    rw [map_add, map_add, map_add]
  map_smul' a c := by
    change sectionTrace φ h
      (coefficientEquiv (K := K) (A := Sec (toBase φ) (torus φ))
        (deRhamSecRes (toBase φ) (torus_le_canonical φ) 0
          (a • c canonicalTuple))) = _
    rw [map_smul, map_smul, map_smul]
    rfl

theorem traceCochain_toZero (c : moduleCochains φ (twist φ 0) 3) :
    traceCochain φ h (toZeroCochain φ 3 c) =
      CycleQ2HodgeTwistCoordinates.nativeTopSectionTrace
        (nativeLaurentSections φ h 0) (topEvaluation φ 0 c) := by
  refine (congrArg (fun a : deRhamSec (toBase φ) (torus φ) 0 =>
      sectionTrace φ h (coefficientEquiv (K := K) (A := Sec (toBase φ) (torus φ)) a))
    (toZeroForm_restrict φ (canonicalTuple 0)
      (opensInter_le (coordinateOpen φ) canonicalTuple 0)
      (torus_le_canonical φ) (c canonicalTuple))).trans ?_
  refine (congrArg (sectionTrace φ h)
    (coefficient_toZeroForm φ (canonicalTuple 0) (torus φ)
      ((torus_le_canonical φ).trans (opensInter_le (coordinateOpen φ) canonicalTuple 0))
      (CycleQ2SeedSectionSheafLocal.moduleRes (twist φ 0) (torus_le_canonical φ)
        (c canonicalTuple)))).trans ?_
  exact (twistTopSectionTrace_frame φ h (topEvaluation φ 0 c)).symm

theorem traceCochain_boundary (b : cechObj (toBase φ) (coordinateOpen φ) 0 2) :
    traceCochain φ h (cechDiff (toBase φ) (coordinateOpen φ) 0 2 b) = 0 := by
  obtain ⟨b', hb'⟩ := (toZeroChain_bijective φ 2).surjective b
  change moduleCochains φ (twist φ 0) 2 at b'
  change toZeroCochain φ 2 b' = b at hb'
  rw [← hb', toZeroCochain_comm, traceCochain_toZero]
  exact (CycleQ2HodgeTwistCech.negativePart_eq_zero_iff _).mp
    (topEvaluation_boundary φ h 0 b')

/-- A trace-zero cocycle has a primitive on all original ordered triples. -/
theorem three_primitive (c : cechObj (toBase φ) (coordinateOpen φ) 0 3)
    (hc : cechDiff (toBase φ) (coordinateOpen φ) 0 3 c = 0)
    (ht : traceCochain φ h c = 0) :
    ∃ b : cechObj (toBase φ) (coordinateOpen φ) 0 2,
      cechDiff (toBase φ) (coordinateOpen φ) 0 2 b = c := by
  obtain ⟨c', hc'⟩ := (toZeroChain_bijective φ 3).surjective c
  change moduleCochains φ (twist φ 0) 3 at c'
  change toZeroCochain φ 3 c' = c at hc'
  have hd : moduleDiff φ (twist φ 0) 3 c' = 0 := by
    apply (toZeroChain_bijective φ 4).injective
    change toZeroCochain φ 4 (moduleDiff φ (twist φ 0) 3 c') = toZeroCochain φ 4 0
    rw [← toZeroCochain_comm, hc', hc, map_zero]
  have ht' : traceCochain φ h (toZeroCochain φ 3 c') = 0 := by
    rw [hc']
    exact ht
  rw [traceCochain_toZero] at ht'
  have hn : nativeNegativeMap φ h 0 (topEvaluation φ 0 c') = 0 :=
    (CycleQ2HodgeTwistCech.negativePart_eq_zero_iff _).mpr ht'
  obtain ⟨b, hb⟩ := CycleQ2NativeOrderedTopComparison.three_primitive φ h 0 c' hd hn
  exact ⟨toZeroCochain φ 2 b, by rw [toZeroCochain_comm, hb, hc']⟩

def traceCycles : (zeroFormComplex φ).cycles 3 →ₗ[K] K :=
  (traceCochain φ h).comp ((zeroFormComplex φ).cycles 3).subtype

theorem traceCycles_boundary (c : (zeroFormComplex φ).cycles 3)
    (hc : c ∈ (zeroFormComplex φ).boundariesInCycles 3) :
    traceCycles φ h c = 0 := by
  have hb : c.val ∈ (zeroFormComplex φ).boundaries 3 := hc
  obtain ⟨b, hb⟩ := ((zeroFormComplex φ).mem_boundaries_succ_iff 2 c.val).mp hb
  change traceCochain φ h c.val = 0
  rw [← hb]
  exact traceCochain_boundary φ h b

/-- The original structure trace on the actual shared zero-form column. -/
def traceCohomology : (zeroFormComplex φ).H 3 →ₗ[K] K :=
  ((zeroFormComplex φ).boundariesInCycles 3).liftQ (traceCycles φ h)
    (fun c hc => traceCycles_boundary φ h c hc)

@[simp] theorem traceCohomology_mkH
    (c : (zeroFormComplex φ).obj 3)
    (hc : (zeroFormComplex φ).d 3 c = 0) :
    traceCohomology φ h ((zeroFormComplex φ).mkH 3 c hc) = traceCochain φ h c := rfl

theorem traceCohomology_eq_zero (x : (zeroFormComplex φ).H 3)
    (hx : traceCohomology φ h x = 0) : x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | H c =>
    have hc : cechDiff (toBase φ) (coordinateOpen φ) 0 3 c.val = 0 := c.property
    change traceCochain φ h c.val = 0 at hx
    obtain ⟨b, hb⟩ := three_primitive φ h c.val hc hx
    change (zeroFormComplex φ).mkH 3 c.val hc = 0
    exact ((zeroFormComplex φ).mkH_eq_zero_iff 3 c.val hc).mpr
      (((zeroFormComplex φ).mem_boundaries_succ_iff 2 c.val).mpr ⟨b, hb⟩)

variable (z : K) (hz : z ^ 3 = 1)

private def zeroAction : KChainMap (zeroFormComplex φ) (zeroFormComplex φ) :=
  CycleQ2CechColumnPullback.columnAction (model_over φ z hz)
    (CycleQ2NativeFixedDeRham.coordinateCover φ h)
    (CycleQ2NativeFixedDeRham.coordinateCover_stable φ h z hz) 0

omit [CharZero K] in
private theorem complex_eq : zeroFormComplex φ =
    cechCohomComplex (toBase φ) (CycleQ2NativeFixedDeRham.coordinateCover φ h).open_ 0 := rfl

private theorem action_heq : HEq (zeroAction φ h z hz)
    (CycleQ2CechColumnPullback.columnAction
      (K := K) (X := threefold φ) (s := toBase φ) (g := (modelIso φ z hz).hom)
      (model_over φ z hz) (CycleQ2NativeFixedDeRham.coordinateCover φ h)
      (CycleQ2NativeFixedDeRham.coordinateCover_stable φ h z hz) 0) := HEq.rfl

theorem traceCochain_action (c : cechObj (toBase φ) (coordinateOpen φ) 0 3) :
    traceCochain φ h ((zeroAction φ h z hz).f 3 c) = z * traceCochain φ h c := by
  let W := opensInter (coordinateOpen φ) canonicalTuple
  let hW := CycleQ2RelativeHodgePullback.inter_le (coordinateOpen φ) (coordinateOpen φ) id
    (CycleQ2NativeFixedDeRham.coordinateCover_stable φ h z hz) canonicalTuple
  let ht := (CycleQ2NativeStructureTraceAction.preimage_face φ z hz Finset.univ).ge
  have hr := CycleQ2ChartSectionPullback.restriction_square (modelIso φ z hz).hom
    (torus_le_canonical φ) hW (torus_le_canonical φ) ht
    (coefficientEquiv (K := K)
      (A := Sec (toBase φ) (opensInter (coordinateOpen φ) canonicalTuple)) (c canonicalTuple))
  change structureTopSectionTrace φ h
      (coefficientEquiv (K := K) (A := Sec (toBase φ) (torus φ)) (deRhamSecRes (toBase φ) (torus_le_canonical φ) 0
        (deRhamMap (secPullback (model_over φ z hz) hW) 0 (c canonicalTuple)))) = _
  rw [coefficient_pullback, coefficient_pullback]
  change structureTopSectionTrace φ h
      ((threefold φ).presheaf.map (homOfLE (torus_le_canonical φ)).op
        ((modelIso φ z hz).hom.appLE W W hW (coefficientEquiv (K := K)
      (A := Sec (toBase φ) (opensInter (coordinateOpen φ) canonicalTuple)) (c canonicalTuple)))) = _
  rw [← hr]
  have he := CycleQ2NativeStructureTraceAction.structureTrace_pullback φ z hz h
    ((threefold φ).presheaf.map (homOfLE (torus_le_canonical φ)).op
      (coefficientEquiv (K := K)
      (A := Sec (toBase φ) (opensInter (coordinateOpen φ) canonicalTuple)) (c canonicalTuple)))
  change structureTopSectionTrace φ h ((modelIso φ z hz).hom.appLE _ _ ht _) = _ at he
  rw [he]
  congr 1
  change structureTopSectionTrace φ h
      (secRes (toBase φ) (torus_le_canonical φ) (coefficientEquiv (K := K)
      (A := Sec (toBase φ) (opensInter (coordinateOpen φ) canonicalTuple)) (c canonicalTuple))) =
    structureTopSectionTrace φ h
      (coefficientEquiv (K := K) (A := Sec (toBase φ) (torus φ)) (deRhamSecRes (toBase φ) (torus_le_canonical φ) 0 (c canonicalTuple)))
  rw [coefficient_pullback]

theorem traceCohomology_action (x : (zeroFormComplex φ).H 3) :
    traceCohomology φ h ((zeroAction φ h z hz).mapH 3 x) =
      z * traceCohomology φ h x := by
  induction x using Submodule.Quotient.induction_on with
  | H c =>
    have hc : (zeroFormComplex φ).d 3 c.val = 0 := c.property
    change traceCohomology φ h ((zeroAction φ h z hz).mapH 3
      ((zeroFormComplex φ).mkH 3 c.val hc)) =
      z * traceCohomology φ h ((zeroFormComplex φ).mkH 3 c.val hc)
    rw [KChainMap.mapH_mkH, traceCohomology_mkH, traceCohomology_mkH]
    exact traceCochain_action φ h z hz c.val

theorem fixed_eq_zero (hne : z ≠ 1)
    (x : LinearMap.ker ((zeroAction φ h z hz).mapH 3 - LinearMap.id)) : x.val = 0 := by
  have hx : (zeroAction φ h z hz).mapH 3 x.val = x.val :=
    sub_eq_zero.mp x.property
  have ht := traceCohomology_action φ h z hz x.val
  rw [hx] at ht
  have hm : (z - 1) * traceCohomology φ h x.val = 0 := by
    rw [sub_mul, one_mul, ← ht, sub_self]
  exact traceCohomology_eq_zero φ h x.val
    ((mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hne))

/-- Finiteness and rank zero of the literal fixed column, with no
replacement action or assumed character comparison. -/
theorem fixed_finite_and_finrank_zero (hne : z ≠ 1) :
    Module.Finite K (CycleQ2NativeFixedDeRham.FixedColumn φ h z hz 0 3) ∧
      Module.finrank K (CycleQ2NativeFixedDeRham.FixedColumn φ h z hz 0 3) = 0 := by
  let : Subsingleton (LinearMap.ker ((zeroAction φ h z hz).mapH 3 - LinearMap.id)) :=
    ⟨fun x y => Subtype.ext ((fixed_eq_zero φ h z hz hne x).trans
      (fixed_eq_zero φ h z hz hne y).symm)⟩
  have hb : Module.Finite K (LinearMap.ker ((zeroAction φ h z hz).mapH 3 - LinearMap.id)) ∧
      Module.finrank K (LinearMap.ker ((zeroAction φ h z hz).mapH 3 - LinearMap.id)) = 0 :=
    ⟨inferInstance, Module.finrank_zero_of_subsingleton⟩
  exact CycleQ2CechColumnArbitraryKernelBound.finite_finrank_zero
    (K := K) (X := threefold φ) (s := toBase φ) (g := (modelIso φ z hz).hom)
    (model_over φ z hz) (CycleQ2NativeFixedDeRham.coordinateCover φ h)
    (CycleQ2NativeFixedDeRham.coordinateCover_stable φ h z hz) 0
    (zeroFormComplex φ) (complex_eq φ h)
    (zeroAction φ h z hz) (action_heq φ h z hz) 3 hb

end CycleQ2NativeFixedStructureColumn
end

/-! # The original canonical residue generates the actual top-form H0
-/
noncomputable section
namespace CycleQ2NativeTopFormGlobalSections

open AlgebraicGeometry CategoryTheory
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold vertexCoefficient)
open CycleQ2HodgeEulerContractionCharts (gradientEntry)
open CycleQ2HodgeNormalFirstChart (polynomial)
open CycleQ2NativeCanonicalTopCech (topFormComplex cohomologyEquiv)

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)
    (hg : ∀ i : Fin 4, Ideal.span (Set.range (gradientEntry (polynomial φ i))) = ⊤)

def canonicalClass : K →ₗ[K] (topFormComplex φ).H 0 :=
  (cohomologyEquiv φ hg 0).toLinearMap.comp
    (CycleQ2NativeConstantGlobalSections.constantClass φ)

theorem canonicalClass_surjective (h : IsUnit (φ vertexCoefficient)) :
    Function.Surjective (canonicalClass φ hg) :=
  (cohomologyEquiv φ hg 0).surjective.comp
    (CycleQ2NativeConstantGlobalSections.constantClass_surjective φ h)

end CycleQ2NativeTopFormGlobalSections
end

/-! # The original top-form fixed column vanishes

Actual constant global sections generate the original H0 of ordinary
three-forms. The original scheme automorphism acts on each canonical
residue by z squared. Prepared with OpenAI ChatGPT assistance.
-/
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

/-! Transport the original fixed two-form kernel while its cohomological
degree remains symbolic. The source and target are the original ordinary
and public column carriers. Prepared with OpenAI ChatGPT assistance. -/
noncomputable section
namespace CycleQ2NativeTwoKernelTransport

open AlgebraicGeometry CategoryTheory
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold vertexCoefficient)
open CycleQ2NativeCanonicalTwoAction (twoAction)
open CycleQ2NativeFixedDeRham (FixedColumn)
open CycleQ2OrderThreeTwistedCharacter (Fixed)

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)
  (h : IsUnit (φ vertexCoefficient)) (z : K) (hz : z ^ 3 = 1)

omit [CharZero K] in
/-- The original ordinary complex agrees before any cohomological degree
is chosen. -/
theorem complex_eq : CycleQ2NativeCanonicalTwoCech.twoFormComplex φ =
    cechCohomComplex (CycleQ2GeometricHodgeThreefold.toBase φ)
      (CycleQ2NativeFixedDeRham.coordinateCover φ h).open_ 2 := rfl

/-- Equality of the original chain actions precedes all cohomology. -/
theorem action_heq : HEq (twoAction φ z hz h)
    (CycleQ2CechColumnPullback.columnAction
      (K := K) (X := threefold φ) (s := CycleQ2GeometricHodgeThreefold.toBase φ)
      (g := (CycleQ2GenericOrbitAction.modelIso φ z hz).hom)
      (CycleQ2GenericOrbitAction.model_over φ z hz)
      (CycleQ2NativeFixedDeRham.coordinateCover φ h)
      (CycleQ2NativeFixedDeRham.coordinateCover_stable φ h z hz) 2) := HEq.rfl

/-- The public carrier agrees with the original ordinary fixed kernel in
every symbolic integer degree. -/
theorem finite_finrank_le (q : ℤ) (n : ℕ)
    (hb : Module.Finite K (Fixed ((twoAction φ z hz h).mapH q)) ∧
      Module.finrank K (Fixed ((twoAction φ z hz h).mapH q)) ≤ n) :
    Module.Finite K (FixedColumn φ h z hz 2 q) ∧
      Module.finrank K (FixedColumn φ h z hz 2 q) ≤ n := by
  exact CycleQ2CechColumnArbitraryKernelBound.finite_finrank_le
    (K := K) (X := threefold φ) (s := CycleQ2GeometricHodgeThreefold.toBase φ)
    (g := (CycleQ2GenericOrbitAction.modelIso φ z hz).hom)
    (CycleQ2GenericOrbitAction.model_over φ z hz)
    (CycleQ2NativeFixedDeRham.coordinateCover φ h)
    (CycleQ2NativeFixedDeRham.coordinateCover_stable φ h z hz) 2
    (CycleQ2NativeCanonicalTwoCech.twoFormComplex φ) (complex_eq φ h)
    (twoAction φ z hz h) (action_heq φ h z hz) q n hb

end CycleQ2NativeTwoKernelTransport

end

/-! The original geometric polynomial map bounds the literal fixed kernel
on the ordinary two-form complex, before public-cover carrier transport.
-/
noncomputable section
namespace CycleQ2NativeFixedTwoColumnRaw
open AlgebraicGeometry CategoryTheory MvPolynomial Module
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold vertexCoefficient)
open CycleQ2NativeCanonicalPolynomialLinear (classMap classMap_surjective classMap_jacobianProduct)
open CycleQ2NativeCanonicalPolynomialAction (classMap_pull)
open CycleQ2NativeCanonicalTwoAction (twoAction)

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)
  (hg : ∀ i : Fin 4, Ideal.span (Set.range (fun j : Fin 4 =>
    CycleQ2HodgeEuler.chartMap φ i (pderiv j (CycleQ2HodgeEuler.F φ i)))) = ⊤)
  (h : IsUnit (φ vertexCoefficient)) (z : K) (hz : z ^ 3 = 1) (hz1 : z ≠ 1)

include hg hz1 in
/-- The actual polynomial image bounds its literal fixed kernel. -/
theorem finite_finrank_le (hd : IsUnit (φ (CycleQ2HiggsJacobianFrames.frameDet 6 1))) :
    Module.Finite K (CycleQ2OrderThreeTwistedCharacter.Fixed ((twoAction φ z hz h).mapH 1)) ∧
      Module.finrank K (CycleQ2OrderThreeTwistedCharacter.Fixed ((twoAction φ z hz h).mapH 1)) ≤ 33 := by
  exact CycleQ2GenericFixedPolynomialImage.finite_finrank_le z hz hz1
    ((twoAction φ z hz h).mapH 1) (classMap φ hg)
    (classMap_pull φ z hz hg h) φ hd (classMap_surjective φ hg h) (by
      intro j P hP
      have hw : (CycleQ2IncidenceNormalForm.fullGrading j).1 =
          CycleQ2GeometricIncidenceProj.geometricWeight j := by fin_cases j <;> rfl
      have hP' : P.IsWeightedHomogeneous CycleQ2GeometricIncidenceProj.geometricWeight
          (CycleQ2GeometricIncidenceProj.geometricWeight j) := by
        simpa only [hw] using CycleQ2GeometricIncidenceProj.homogeneous_of_character hP
      exact classMap_jacobianProduct φ hg j P hP')

end CycleQ2NativeFixedTwoColumnRaw

end

/-! The original geometric comparison and universal character frame bound
the actual fixed two-form column over any characteristic-zero field with
its original gradient and frame certificates. Prepared with OpenAI ChatGPT assistance. -/
noncomputable section
namespace CycleQ2NativeFixedTwoColumnGeneric
open AlgebraicGeometry CategoryTheory MvPolynomial Module
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold vertexCoefficient)
open CycleQ2NativeCanonicalPolynomialLinear (classMap classMap_surjective classMap_jacobianProduct)
open CycleQ2NativeCanonicalPolynomialAction (classMap_pull)
open CycleQ2NativeCanonicalTwoAction (twoAction)
open CycleQ2NativeFixedDeRham (FixedColumn)

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)
  (hg : ∀ i : Fin 4, Ideal.span (Set.range (fun j : Fin 4 =>
    CycleQ2HodgeEuler.chartMap φ i (pderiv j (CycleQ2HodgeEuler.F φ i)))) = ⊤)
  (h : IsUnit (φ vertexCoefficient)) (z : K) (hz : z ^ 3 = 1) (hz1 : z ≠ 1)

local instance modelSeparated : (threefold φ).IsSeparated := by
  change (Proj _).IsSeparated
  infer_instance

include hg hz1 in
/-- Original gradient/frame certificates suffice for the actual fixed column. -/
theorem finite_finrank_le (hd : IsUnit (φ (CycleQ2HiggsJacobianFrames.frameDet 6 1))) :
    Module.Finite K (FixedColumn φ h z hz 2 1) ∧
      Module.finrank K (FixedColumn φ h z hz 2 1) ≤ 33 := by
  exact CycleQ2NativeTwoKernelTransport.finite_finrank_le φ h z hz 1 33
    (CycleQ2NativeFixedTwoColumnRaw.finite_finrank_le φ hg h z hz hz1 hd)

end CycleQ2NativeFixedTwoColumnGeneric

end

/-! # The fixed H3 bound from the four actual geometric columns

The only input certificates are the original vertex unit, chart-gradient
unit ideals, and original character-one frame determinant. All four fixed
column bounds are supplied by the actual Čech, conormal, residue, and trace
maps. Prepared with OpenAI ChatGPT assistance.
-/
noncomputable section
namespace CycleQ2NativeFixedWeightedH3

open AlgebraicGeometry CategoryTheory MvPolynomial Module
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase vertexCoefficient)
open CycleQ2GenericOrbitAction (model_over)
open CycleQ2NativeFixedDeRham (FixedColumn)

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)
    (h : IsUnit (φ vertexCoefficient))
    (hg : ∀ i : Fin 4, Ideal.span (Set.range (fun j : Fin 4 =>
      CycleQ2HodgeEuler.chartMap φ i (pderiv j (CycleQ2HodgeEuler.F φ i)))) = ⊤)
    (z : K) (hz : z ^ 3 = 1) (hz1 : z ≠ 1)
    (hd : IsUnit (φ (CycleQ2HiggsJacobianFrames.frameDet 6 1)))

local instance modelSeparated : (threefold φ).IsSeparated := by
  change (Proj _).IsSeparated
  infer_instance

include hz hz1 in
omit [CharZero K] in
private theorem square_ne_one : z ^ 2 ≠ 1 := by
  intro he
  have h3 : z ^ 3 = z := by rw [pow_succ, he, one_mul]
  exact hz1 (h3.symm.trans hz)

include h hg hz1 hd in
/-- The actual fixed de Rham third cohomology is finite with rank at most
66. No fixed-column estimate, comparison, or degeneration is assumed. -/
theorem finite_finrank_le (coverM : Nonempty (FinAffineCover (threefold φ))) :
    Module.Finite K
      (LinearMap.ker (H_dR_pullback (model_over φ z hz) coverM coverM 3 - LinearMap.id)) ∧
    finrank K
      (LinearMap.ker (H_dR_pullback (model_over φ z hz) coverM coverM 3 - LinearMap.id)) ≤ 66 := by
  have hg' (i : Fin 4) :
      Ideal.span (Set.range (CycleQ2HodgeEulerContractionCharts.gradientEntry
        (CycleQ2HodgeNormalFirstChart.polynomial φ i))) = ⊤ :=
    CycleQ2HodgeNormalFirstChart.gradient_span φ i (hg i)
  obtain ⟨h₀, b₀⟩ :=
    CycleQ2NativeFixedStructureColumn.fixed_finite_and_finrank_zero φ h z hz hz1
  obtain ⟨h₁, b₁⟩ :=
    CycleQ2NativeNegativeFixedBound.finite_finrank_le φ h z hz hg hz1 hd
  obtain ⟨h₂, b₂⟩ :=
    CycleQ2NativeFixedTwoColumnGeneric.finite_finrank_le φ hg h z hz hz1 hd
  obtain ⟨h₃, b₃⟩ :=
    CycleQ2NativeFixedTopColumn.fixed_finite_and_finrank_zero
      φ hg' h z hz (square_ne_one z hz hz1)
  let : Module.Finite K (FixedColumn φ h z hz 0 3) := h₀
  let : Module.Finite K (FixedColumn φ h z hz 1 2) := h₁
  let : Module.Finite K (FixedColumn φ h z hz 2 1) := h₂
  let : Module.Finite K (FixedColumn φ h z hz 3 0) := h₃
  exact CycleQ2NativeFixedDeRham.fixed_H_dR_three_le_sixty_six
    φ h z hz coverM b₀ b₁ b₂ b₃

end CycleQ2NativeFixedWeightedH3
end

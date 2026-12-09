import Proposal.NativeZeroTwistRow
import Proposal.NativeOrderedTopComparison
import Proposal.NativeStructureTraceAction
import Proposal.NativeStructureTraceLinear
import Proposal.NativeFixedDeRham
import Proposal.CechColumnArbitraryKernelBound

/-!
# Vanishing of the actual fixed structure-sheaf column

Verification status and exact-source receipts are recorded in the checkpoint manifest.

The original ordered zero-form cocycle is evaluated on (0,1,2,3) and
restricted to the actual projective torus. The published structure trace
detects its class by the explicit Laurent primitive on every ordered
triple. The actual scheme action has character z on this trace. Therefore
the fixed column is zero whenever z is not one.

Prepared with OpenAI ChatGPT assistance.
-/

set_option autoImplicit false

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

#print axioms CycleQ2NativeFixedStructureColumn.three_primitive
#print axioms CycleQ2NativeFixedStructureColumn.traceCohomology_action
#print axioms CycleQ2NativeFixedStructureColumn.fixed_finite_and_finrank_zero

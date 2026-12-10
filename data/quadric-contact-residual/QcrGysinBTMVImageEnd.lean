import Proposal.QcrGysinBTMVImageSeal

/-!
# Boundary interchange for the monic Mayer–Vietoris image

Supported Mayer–Vietoris anticommutes with the positive complement boundary.
The statements below include the transport to coherent supported cohomology.
The comparison with the ordered six-open projective top class remains open;
this module therefore does not yet choose the final image unit.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped BigOperators
open HodgeComputer.CechDeRham
open QcrSymbols QcrPfaffianFamily QcrCurveIncidence
open QcrGysinBT QcrGysinBTFinal QcrGysinBTTheorem
open QcrGysinBTGlobalBridge QcrGysinBTGlobalBridgeClose QcrGysinBTGlobalBridgeSeal
open QcrGysinBTGlobalSupportEnlarge QcrGysinBTGlobalEnlargeDet
open QcrGysinBTMonicCover QcrGysinBTRegularNumerator QcrGysinBTNumeratorBridge
open QcrGysinBTMonicProjectiveTrace QcrGysinBTMonicProjectiveTraceSeal
open QcrGysinBTMonicProjectiveTraceFinal QcrGysinBTMonicProjectiveTraceComplete
open QcrGysinBTMonicTraceEval QcrGysinBTProductEval
open QcrHypersurfaceResidue
open QcrGysinBTMonicFractions QcrGysinBTMVImage QcrGysinBTMVImageClose

attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] KChainMap.mapH KComplex.fibMap KComplex.fibProj
attribute [local irreducible] H_dR_support_equiv H_dR_equiv pullbackChainMap
attribute [local irreducible] sAmbientP5L ambientToProjective
attribute [local irreducible] projectiveCurveComplement projectiveHypersurfaceComplement

open QcrGysinBTMVImageSeal

namespace QcrGysinBTMVImageEnd

section Connecting

attribute [local semireducible] KComplex.fib KComplex.fibMap KComplex.fibProj

variable {K : Type} [CommRing K]

/-- Positive boundary on a cocycle, with unshifted source degree. -/
theorem fibBoundary_mkH {A B : KComplex K} (f : KChainMap A B) (n : ℤ)
    (b : B.obj n) (hb : B.d n b = 0) :
    KComplex.fibBoundary f n (B.mkH n b hb) =
      (KComplex.fib f).mkH (n + 1)
        (0, B.objEq (add_sub_cancel_right n 1).symm b)
        (KComplex.fib_zero_closed f (n + 1) _
          (B.objEq_closed (add_sub_cancel_right n 1).symm b hb)) := by
  unfold KComplex.fibBoundary
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, KComplex.H_equiv_mkH,
    KComplex.fibConnecting_mkH]

/-- Swapping a boundary of horizontal fibers preserves its ambient projection. -/
theorem fibSwap_boundary_projection {S T : KChainSquare K} (j : S.Map T)
    (q : (KComplex.fib T.f).H 11) :
    (KComplex.fibProj j.fiber.f).mapH 12
      ((KComplex.fibSwap S.f T.f j.a j.b j.comm_f.symm).mapH 12
        (KComplex.fibBoundary j.topFiberMap 11 q)) =
      KComplex.fibBoundary j.a 11 ((KComplex.fibProj T.f).mapH 11 q) := by
  induction q using Submodule.Quotient.induction_on with
  | H q =>
    change (KComplex.fibProj j.fiber.f).mapH 12
      ((KComplex.fibSwap S.f T.f j.a j.b j.comm_f.symm).mapH 12
        (KComplex.fibBoundary j.topFiberMap 11
          ((KComplex.fib T.f).mkH 11 q.val (LinearMap.mem_ker.mp q.property)))) =
      KComplex.fibBoundary j.a 11
      ((KComplex.fibProj T.f).mapH 11
        ((KComplex.fib T.f).mkH 11 q.val (LinearMap.mem_ker.mp q.property)))
    simp only [fibBoundary_mkH, KChainMap.mapH_mkH]
    erw [KChainMap.mapH_mkH, KChainMap.mapH_mkH]
    congr 1

/-- The two positive boundary maps anticommute after fiber interchange. -/
theorem fibSwap_doubleBoundary (S : KChainSquare K) (b : S.D.H 10) :
    (KComplex.fibSwap S.f S.k S.g S.h S.comm).mapH 12
      (KComplex.fibBoundary S.comparison 11 (KComplex.fibBoundary S.k 10 b)) =
      -KComplex.fibBoundary (KComplex.fibMap S.f S.k S.comm.symm) 11
        (KComplex.fibBoundary S.h 10 b) := by
  exact fibSwap_doubleConnecting S 12 b

/-- A lift of the boundary class computes Mayer–Vietoris. -/
theorem mayerVietorisConnecting_of_lift_class (S : KChainSquare K)
    (hS : S.comparison.IsQuasiIso) (n : ℤ) (b : S.D.H n)
    (z : (KComplex.fib S.f).H (n + 1))
    (hz : S.comparison.mapH (n + 1) z = KComplex.fibBoundary S.k n b) :
    mayerVietorisConnecting S hS n b = (KComplex.fibProj S.f).mapH (n + 1) z := by
  unfold mayerVietorisConnecting
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  apply congrArg ((KComplex.fibProj S.f).mapH (n + 1))
  exact (hS.equiv (n + 1)).symm_apply_eq.mpr hz.symm

/-- Fiber interchange is involutive on cohomology. -/
theorem fibSwap_mapH_swap (S : KChainSquare K) (n : ℤ)
    (x : (KComplex.fib S.comparison).H n) :
    (KComplex.fibSwap S.g S.h S.f S.k S.comm.symm).mapH n
      ((KComplex.fibSwap S.f S.k S.g S.h S.comm).mapH n x) = x := by
  have hid : (KComplex.fibSwap S.g S.h S.f S.k S.comm.symm).comp
      (KComplex.fibSwap S.f S.k S.g S.h S.comm) =
      KChainMap.id (KComplex.fib S.comparison) := by
    apply KChainMap.ext
    intro m
    exact LinearMap.ext (KComplex.fibSwap_fibSwap S.f S.k S.g S.h S.comm m)
  erw [← LinearMap.comp_apply, ← KChainMap.mapH_comp, hid, KChainMap.mapH_id]
  rfl

/-- Supported Mayer–Vietoris anticommutes with the positive complement boundary. -/
theorem mayerVietorisConnecting_fiber_boundary {S T : KChainSquare K} (j : S.Map T)
    (hS : S.comparison.IsQuasiIso) (hT : T.comparison.IsQuasiIso) (b : T.D.H 10) :
    mayerVietorisConnecting j.fiber (j.fiber_comparison_isQuasiIso hS hT) 11
      (KComplex.fibBoundary j.d 10 b) =
      -KComplex.fibBoundary j.a 11 (mayerVietorisConnecting T hT 10 b) := by
  let q := (hT.equiv 11).symm (KComplex.fibBoundary T.k 10 b)
  let z : (KComplex.fib j.fiber.f).H 12 := (KComplex.fibSwap S.f T.f j.a j.b j.comm_f.symm).mapH 12
    (KComplex.fibBoundary j.topFiberMap 11 q)
  have hz : j.fiber.comparison.mapH 12 z =
      -KComplex.fibBoundary j.fiber.k 11 (KComplex.fibBoundary j.d 10 b) := by
    apply (KComplex.fibSwap_isQuasiIso j.c j.d S.k T.k j.comm_k 12).1
    erw [← LinearMap.comp_apply, ← KChainMap.mapH_comp, j.fiber_comparison_swap,
      KChainMap.mapH_comp, LinearMap.comp_apply]
    have hswap : (KComplex.fibSwap j.a j.b S.f T.f j.comm_f).mapH 12 z =
        KComplex.fibBoundary j.topFiberMap 11 q :=
      fibSwap_mapH_swap ⟨S.A, S.B, T.A, T.B, S.f, T.f, j.a, j.b, j.comm_f.symm⟩ 12 _
    erw [hswap]
    erw [KComplex.fibBoundary_natural j.topFiberMap j.bottomFiberMap
      S.comparison T.comparison j.comparison_comm 11 q]
    have hq : T.comparison.mapH 11 q = KComplex.fibBoundary T.k 10 b :=
      (hT.equiv 11).apply_symm_apply _
    rw [hq]
    have hd := fibSwap_doubleBoundary
      ⟨S.C, T.C, S.D, T.D, j.c, j.d, S.k, T.k, j.comm_k⟩ b
    change (KComplex.fibSwap j.c j.d S.k T.k j.comm_k).mapH 12
      (KComplex.fibBoundary j.fiber.k 11 (KComplex.fibBoundary j.d 10 b)) =
      -KComplex.fibBoundary j.bottomFiberMap 11 (KComplex.fibBoundary T.k 10 b) at hd
    erw [map_neg, hd, neg_neg]
  have hz' : j.fiber.comparison.mapH 12 (-z) =
      KComplex.fibBoundary j.fiber.k 11 (KComplex.fibBoundary j.d 10 b) := by
    erw [map_neg, hz, neg_neg]
  erw [mayerVietorisConnecting_of_lift_class j.fiber
    (j.fiber_comparison_isQuasiIso hS hT) 11 _ (-z) hz', map_neg]
  exact congrArg Neg.neg (fibSwap_boundary_projection j q)

end Connecting

section CoherentBoundary

variable {K : Type} [CommRing K] {X : Scheme} [X.IsSeparated]
variable {L : Type} [DistribLattice L] {D E : AffineOpenCoverSystem X L}

/-- On coherent affine covers, the supported boundary is the negative of the
ordinary complement boundary followed by the positive support boundary. -/
theorem supportSystemMayerVietorisConnecting_boundary (j : D.Inclusion E)
    (s : X ⟶ Spec (CommRingCat.of K)) (U V : L)
    (b : ((E.restrictionSystem s).obj (U ⊓ V)).H 10) :
    supportSystemMayerVietorisConnecting j s U V 11
      (j.supportEquiv s (U ⊓ V) 11
        (KComplex.fibBoundary ((j.chainMap s).app (U ⊓ V)) 10 b)) =
      -j.supportEquiv s (U ⊔ V) 12
        (KComplex.fibBoundary ((j.chainMap s).app (U ⊔ V)) 11
          (mayerVietorisConnecting ((E.restrictionSystem s).square U V)
            (E.restrictionSystem_excision s U V) 10 b)) := by
  unfold supportSystemMayerVietorisConnecting
  change (j.supportEquiv s (U ⊔ V) 12)
    (mayerVietorisConnecting ((j.chainMap s).fiber.square U V) _ 11
      ((j.supportEquiv s (U ⊓ V) 11).symm
        (j.supportEquiv s (U ⊓ V) 11
          (KComplex.fibBoundary ((j.chainMap s).app (U ⊓ V)) 10 b)))) = _
  erw [LinearEquiv.symm_apply_apply, ← map_neg]
  exact congrArg (j.supportEquiv s (U ⊔ V) 12)
    (mayerVietorisConnecting_fiber_boundary ((j.chainMap s).squareMap U V)
      (D.restrictionSystem_excision s U V) (E.restrictionSystem_excision s U V) b)

end CoherentBoundary

end QcrGysinBTMVImageEnd

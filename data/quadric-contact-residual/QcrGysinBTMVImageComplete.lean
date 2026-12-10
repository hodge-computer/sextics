import Proposal.QcrGysinBTMVImage

/-!
# QcrGysinBTMVImageComplete

Consolidated module combining: `QcrGysinBTMVImageSeal`, `QcrGysinBTMVImageEnd`, `QcrGysinBTMVImageFinal`, `QcrGysinBTMVImageComplete`.
-/

set_option autoImplicit false

section

/-!
# Comparisons for the monic Mayer–Vietoris image

The coordinate transport gives the ordered six-open affine cover and the exact
first-power fraction coefficient. Positive connecting maps are natural, and
interchanging their two mapping-fiber directions has sign `-1`.

The identification of the six-open total cocycle with the supported
Mayer–Vietoris lift, including inverse excision and forgetting support, remains
to be proved. Consequently this module does not choose an image unit or state
the final image comparison.
-/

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

namespace QcrGysinBTMVImageSeal

section ConnectingNaturality

variable {K : Type} [CommRing K] {S T : KChainSquare K}

/-- Naturality of the positive Mayer–Vietoris boundary for a map of squares. -/
theorem mayerVietorisConnecting_natural (j : S.Map T)
    (hS : S.comparison.IsQuasiIso) (hT : T.comparison.IsQuasiIso)
    (n : ℤ) (b : S.D.H n) :
    j.a.mapH (n + 1) (mayerVietorisConnecting S hS n b) =
      mayerVietorisConnecting T hT n (j.d.mapH n b) := by
  unfold mayerVietorisConnecting
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [← KComplex.fibMap_proj_mapH j.a j.b j.comm_f.symm]
  apply congrArg ((KComplex.fibProj T.f).mapH (n + 1))
  apply (hT.equiv (n + 1)).injective
  rw [LinearEquiv.apply_symm_apply]
  change T.comparison.mapH (n + 1)
    (j.topFiberMap.mapH (n + 1) ((hS.equiv (n + 1)).symm
      (KComplex.fibBoundary S.k n b))) = _
  rw [← LinearMap.comp_apply, ← KChainMap.mapH_comp, ← j.comparison_comm,
    KChainMap.mapH_comp, LinearMap.comp_apply]
  change j.bottomFiberMap.mapH (n + 1)
    ((hS.equiv (n + 1)) ((hS.equiv (n + 1)).symm
      (KComplex.fibBoundary S.k n b))) = _
  simpa only [LinearEquiv.apply_symm_apply, KChainSquare.Map.bottomFiberMap] using
    KComplex.fibBoundary_natural S.k T.k j.c j.d j.comm_k.symm n b

end ConnectingNaturality

section DoubleConnecting

attribute [local semireducible] KComplex.fib KComplex.fibMap

variable {K : Type} [CommRing K]

/-- Interchanging the two positive connecting maps negates their composite. -/
theorem fibSwap_doubleConnecting (S : KChainSquare K) (n : ℤ)
    (b : S.D.H (n - 1 - 1)) :
    (KComplex.fibSwap S.f S.k S.g S.h S.comm).mapH n
      (KComplex.fibConnecting S.comparison n
        (KComplex.fibConnecting S.k (n - 1) b)) =
      -KComplex.fibConnecting (KComplex.fibMap S.f S.k S.comm.symm) n
        (KComplex.fibConnecting S.h (n - 1) b) := by
  induction b using Submodule.Quotient.induction_on with
  | H b =>
    change (KComplex.fibSwap S.f S.k S.g S.h S.comm).mapH n
      (KComplex.fibConnecting S.comparison n
        (KComplex.fibConnecting S.k (n - 1) (S.D.mkH _ b.val (LinearMap.mem_ker.mp b.property)))) =
      -KComplex.fibConnecting (KComplex.fibMap S.f S.k S.comm.symm) n
        (KComplex.fibConnecting S.h (n - 1) (S.D.mkH _ b.val (LinearMap.mem_ker.mp b.property)))
    erw [KComplex.fibConnecting_mkH, KComplex.fibConnecting_mkH,
      KChainMap.mapH_mkH]
    change Submodule.Quotient.mk
      (p := (KComplex.fib (KComplex.fibMap S.f S.k S.comm.symm)).boundariesInCycles n)
      ⟨((0, 0), (0, -b.val)), _⟩ =
      Submodule.Quotient.mk
        (p := (KComplex.fib (KComplex.fibMap S.f S.k S.comm.symm)).boundariesInCycles n)
        (-⟨((0, 0), (0, b.val)), _⟩)
    congr 1
    apply Subtype.ext
    simp only [Submodule.coe_neg]
    change ((0, 0), (0, -b.val)) = ((-0, -0), (-0, -b.val))
    simp only [neg_zero]

end DoubleConnecting

/-- The original-coordinate ordered cover, pulled back from monic stage zero. -/
def originalSixOpen (i : Fin 6) : ambientP5L.Opens :=
  productInverseChangeIso.inv ⁻¹ᵁ (productStageCover monicHomogPoly concreteMonicData 0).open_ i

theorem originalSixOpen_isAffine (i : Fin 6) : IsAffineOpen (originalSixOpen i) :=
  ((productStageCover monicHomogPoly concreteMonicData 0).isAffine i).preimage
    productInverseChangeIso.inv

theorem originalSixOpen_covers : (⨆ i, originalSixOpen i) = ⊤ :=
  productInverseChangeIso.inv.iSup_preimage_eq_top
    (productStageCover monicHomogPoly concreteMonicData 0).covers

theorem originalSixOpen_first (a : Fin 2) :
    originalSixOpen (Fin.castAdd 4 a) =
      projectivePr5 ⁻¹ᵁ QcrGysinClass.projectionOpen a := by
  suffices h : (productStageCover monicHomogPoly concreteMonicData 0).open_ (Fin.castAdd 4 a) =
      projectiveProductCover.open_ (Fin.castAdd 4 a) from
    (congrArg (fun U ↦ productInverseChangeIso.inv ⁻¹ᵁ U) h).trans
      (productForwardChange_preimage_first a)
  rw [productStageCover_open]
  fin_cases a <;> exact ambientP5LIsoProj_preimage_projOpen _

theorem originalSixOpen_monic (k : Fin 4) :
    originalSixOpen (Fin.natAdd 2 k) = monicComplementOpen k := by
  change productForwardChange ⁻¹ᵁ (ambientP5LIsoProj.hom ⁻¹ᵁ
    fieldMonicBasicOpen (stageGenerators monicHomogPoly 0 (Fin.natAdd 2 k))) = _
  rw [show stageGenerators monicHomogPoly 0 (Fin.natAdd 2 k) = monicHomogPoly k from by
    fin_cases k <;> rfl]
  exact productForwardChange_preimage_monic k

/-- Cancelling the common coordinate factor introduces no orientation sign. -/
theorem common_unit_fraction {A : Type} [CommRing A] (t r d : A)
    (ht : IsUnit t) (b : ℕ) :
    (t ^ b * r) * Ring.inverse (t ^ b * d) = r * Ring.inverse d := by
  rw [Ring.mul_inverse_rev]
  linear_combination (r * Ring.inverse d) * (Ring.mul_inverse_cancel (t ^ b) (ht.pow b))

theorem overlap_stageDenominator_zero (a b : ℕ) :
    overlapChartPolynomial (dehomogPoly PfaffianField 5 0
      (stageDenominator monicHomogPoly concreteMonicData 0 a b)) =
      overlapChartPolynomial (MvPolynomial.X 0) ^ b *
        ∏ k, mappedOverlapMonics (monicOverlapOpen.ι ≫ sAmbientP5L) overlapRingHom k := by
  simp only [stageDenominator, Fin.val_zero, Nat.not_lt_zero, ↓reduceIte,
    map_mul, map_pow, map_prod]
  rw [show dehomogPoly PfaffianField 5 0 (MvPolynomial.X 0) = 1 from by
    simp [dehomogPoly, chartVar],
    show dehomogPoly PfaffianField 5 0 (MvPolynomial.X 1) = MvPolynomial.X 0 from by
      simp [dehomogPoly, chartVar]]
  simp only [map_one, one_pow, one_mul, ← overlapRingHom_numeratorDehomog0,
    numeratorDehomog0_monicHomogPoly, mappedOverlapMonics]

theorem overlap_monic_isUnit_on (U : monicOverlapOpen.toScheme.Opens) (k : Fin 4)
    (hU : U ≤ monicOverlapOpen.ι ⁻¹ᵁ monicComplementOpen k) :
    IsUnit (secRes (monicOverlapOpen.ι ≫ sAmbientP5L) (show U ≤ ⊤ from le_top)
      (mappedOverlapMonics (monicOverlapOpen.ι ≫ sAmbientP5L) overlapRingHom k)) := by
  rw [← overlapRingHom_monic_basicOpen k] at hU
  have hu : IsUnit (secRes (monicOverlapOpen.ι ≫ sAmbientP5L)
      (monicOverlapOpen.toScheme.basicOpen_le _)
      (mappedOverlapMonics (monicOverlapOpen.ι ≫ sAmbientP5L) overlapRingHom k)) :=
    monicOverlapOpen.toScheme.toRingedSpace.isUnit_res_basicOpen _
  have hu' := hu.map (secRes (monicOverlapOpen.ι ≫ sAmbientP5L) hU).toRingHom
  change IsUnit (secRes (monicOverlapOpen.ι ≫ sAmbientP5L) hU
    (secRes (monicOverlapOpen.ι ≫ sAmbientP5L) (monicOverlapOpen.toScheme.basicOpen_le _)
      (mappedOverlapMonics (monicOverlapOpen.ι ≫ sAmbientP5L) overlapRingHom k))) at hu'
  simpa only [← AlgHom.comp_apply, secRes_comp] using hu'

/-- The stage-zero coefficient is the first-power coefficient in every
ring presentation of the overlap, including restrictions to its subopens. -/
theorem overlap_stage_fraction_coefficient (u : B) {A : Type} [CommRing A]
    (φ : Sec (monicOverlapOpen.ι ≫ sAmbientP5L) ⊤ →+* A) :
    let h := boundedNumeratorOfB u
    let b := coordinatePole h
    φ (overlapChartPolynomial (dehomogPoly PfaffianField 5 0
      (homogeneousNumerator h b b))) *
      Ring.inverse (φ (overlapChartPolynomial (dehomogPoly PfaffianField 5 0
        (stageDenominator monicHomogPoly concreteMonicData 0 b b)))) =
      φ (overlapRingHom (regularNormalForm u)) *
        ∏ k, Ring.inverse
          (φ (mappedOverlapMonics (monicOverlapOpen.ι ≫ sAmbientP5L) overlapRingHom k)) := by
  dsimp only
  rw [overlapRingHom_homogeneousNumerator, overlap_stageDenominator_zero]
  simp only [map_mul, map_pow, map_prod]
  rw [common_unit_fraction _ _ _ (overlapChartPolynomial_parameter_isUnit.map φ)]
  simp only [← MonoidWithZero.inverse_apply, map_prod]

end QcrGysinBTMVImageSeal

end

end

section

/-!
# Boundary interchange for the monic Mayer–Vietoris image

Supported Mayer–Vietoris anticommutes with the positive complement boundary.
The statements below include the transport to coherent supported cohomology.
The comparison with the ordered six-open projective top class remains open;
this module therefore does not yet choose the final image unit.
-/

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

end

end

section

/-!
# Positive excision boundary comparison

Inverse open-complement excision followed by forgetting support agrees with
ordinary Mayer–Vietoris, with sign `+1`. The disjoint six/four/two/eight cover
indices cannot form a strictly commuting excision quadruple.

The explicit Čech suspension comparison with the ordered six-open fraction
is still unproved here. This file does not yet define the final image unit or
prove either final image theorem.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeComputer.CechDeRham
open QcrGysinBTGlobalEnlargeDet

attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] KChainMap.mapH KComplex.fibMap KComplex.fibProj
attribute [local irreducible] H_dR_support_equiv H_dR_equiv pullbackChainMap
attribute [local irreducible] ExcisionCoverQuad.ofCovers

namespace QcrGysinBTMVImageFinal

/-- The disjoint first-two and last-four inclusions cannot satisfy the strict
index condition of `ExcisionCoverQuad` on a nonempty overlap cover. -/
theorem sixOpen_disjoint_indices_ne
    (ρV : Fin 8 → Fin 2) (πUV : Fin 8 → Fin 4) :
    (Fin.castAdd 4) ∘ ρV ≠ (Fin.natAdd 2) ∘ πUV := by
  intro h
  have h0 := congrArg Fin.val (congrFun h 0)
  have hlt := (ρV 0).isLt
  change (ρV 0).val = 2 + (πUV 0).val at h0
  omega

section CanonicalExcisionBoundary

variable {K : Type} [CommRing K] {X : Scheme} [X.IsSeparated]

/-- For the canonical excision quadruple, forgetting inverse excision of the
positive complement boundary is ordinary Mayer–Vietoris, with sign `+1`. -/
theorem H_dR_support_excision_boundary
    (s : X ⟶ Spec (CommRingCat.of K)) {U V : X.Opens} (hUV : U ⊔ V = ⊤)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme))
    (hV : Nonempty (FinAffineCover V.toScheme))
    (hI : Nonempty (FinAffineCover (U ⊓ V).toScheme))
    (b : (cechDeRhamComplex ((U ⊓ V).ι ≫ s)
      (ExcisionCoverQuad.ofCovers hUV (Classical.choice hU) (Classical.choice hV)).CovUV).H 11) :
    let Q := ExcisionCoverQuad.ofCovers hUV (Classical.choice hU) (Classical.choice hV)
    H_dR_support_to_H_dR (j := U.ι) rfl hX hU 12
      ((H_dR_support_excision s hUV hX hU hV hI 12).symm
        (positiveConnecting (jV := X.homOfLE (inf_le_right : U ⊓ V ≤ V))
          (by rw [← Category.assoc, Scheme.homOfLE_ι]) hV hI 11
          (H_dR_equiv ((U ⊓ V).ι ≫ s) hI Q.CovUV 11 b))) =
      H_dR_equiv s hX Q.CovX 12
        (mayerVietorisConnecting (Q.toChainSquare s)
          (Q.comparison_isQuasiIso s hUV) 11 b) := by
  dsimp only [positiveConnecting, connectingAt]
  erw [← H_dR_support_connecting_equiv _ hV hI
    (ExcisionCoverQuad.ofCovers hUV (Classical.choice hU) (Classical.choice hV)).CovV
    (ExcisionCoverQuad.ofCovers hUV (Classical.choice hU) (Classical.choice hV)).CovUV
    (ExcisionCoverQuad.ofCovers hUV (Classical.choice hU) (Classical.choice hV)).ρV
    (ExcisionCoverQuad.ofCovers hUV (Classical.choice hU) (Classical.choice hV)).hρV 12 b]
  simp only [H_dR_support_excision, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    LinearEquiv.symm_symm]
  erw [LinearEquiv.symm_apply_apply]
  erw [H_dR_support_to_H_dR_equiv]
  rfl

end CanonicalExcisionBoundary

section OpenComplementBoundary

variable {K : Type} [CommRing K] {X : Scheme}

/-- The complement inside the second open is its intersection with the first. -/
def complementIntersectionIso (U V : X.Opens) :
    (V.ι ⁻¹ᵁ U).toScheme ≅ (U ⊓ V).toScheme :=
  (V.ι.isoImage (V.ι ⁻¹ᵁ U)).trans (X.isoOfEq (by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm]))

theorem complementIntersectionIso_comp_ι (U V : X.Opens) :
    (complementIntersectionIso U V).hom ≫ (U ⊓ V).ι = (V.ι ⁻¹ᵁ U).ι ≫ V.ι := by
  simp only [complementIntersectionIso, Iso.trans_hom, Category.assoc,
    Scheme.isoOfEq_hom_ι, Scheme.Hom.isoImage_hom_ι]

theorem complementIntersectionIso_comp_structure
    (s : X ⟶ Spec (CommRingCat.of K)) (U V : X.Opens) :
    (complementIntersectionIso U V).hom ≫ (U ⊓ V).ι ≫ s =
      (V.ι ⁻¹ᵁ U).ι ≫ V.ι ≫ s := by
  rw [← Category.assoc, complementIntersectionIso_comp_ι, Category.assoc]

theorem complementIntersectionIso_comp_inclusion (U V : X.Opens) :
    (complementIntersectionIso U V).hom ≫ X.homOfLE (inf_le_right : U ⊓ V ≤ V) =
      (V.ι ⁻¹ᵁ U).ι := by
  apply (cancel_mono V.ι).mp
  rw [Category.assoc, Scheme.homOfLE_ι, complementIntersectionIso_comp_ι]

variable [X.IsSeparated]

/-- The last geometric identification in `openComplementExcision`. -/
def complementIntersectionSupportEquiv
    (s : X ⟶ Spec (CommRingCat.of K)) (U V : X.Opens)
    (hV : Nonempty (FinAffineCover V.toScheme))
    (hI : Nonempty (FinAffineCover (U ⊓ V).toScheme))
    (hW : Nonempty (FinAffineCover (V.ι ⁻¹ᵁ U).toScheme)) (n : ℤ) :
    H_dR_support (j := X.homOfLE (inf_le_right : U ⊓ V ≤ V))
      (sX := V.ι ≫ s) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hV hI n ≃ₗ[K]
    H_dR_support (j := (V.ι ⁻¹ᵁ U).ι) (sX := V.ι ≫ s) rfl hV hW n :=
  H_dR_support_iso rfl (by rw [← Category.assoc, Scheme.homOfLE_ι])
    (Iso.refl _) (complementIntersectionIso U V) (Category.id_comp _)
    (complementIntersectionIso_comp_structure s U V)
    (by simpa only [Iso.refl_hom, Category.comp_id] using
      complementIntersectionIso_comp_inclusion U V)
    hV hV hW hI n

theorem openComplementExcision_eq
    (s : X ⟶ Spec (CommRingCat.of K)) (U V : X.Opens) (hUV : U ⊔ V = ⊤)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme))
    (hV : Nonempty (FinAffineCover V.toScheme))
    (hI : Nonempty (FinAffineCover (U ⊓ V).toScheme))
    (hW : Nonempty (FinAffineCover (V.ι ⁻¹ᵁ U).toScheme)) (n : ℤ) :
    openComplementExcision s U V hUV hX hU hV hI hW n =
      (H_dR_support_excision s hUV hX hU hV hI n).trans
        (complementIntersectionSupportEquiv s U V hV hI hW n) := by
  rfl

/-- Identifying the nested complement preserves the positive boundary. -/
theorem complementIntersectionSupportEquiv_boundary
    (s : X ⟶ Spec (CommRingCat.of K)) (U V : X.Opens)
    (hV : Nonempty (FinAffineCover V.toScheme))
    (hI : Nonempty (FinAffineCover (U ⊓ V).toScheme))
    (hW : Nonempty (FinAffineCover (V.ι ⁻¹ᵁ U).toScheme))
    (b : H_dR ((U ⊓ V).ι ≫ s) hI 11) :
    complementIntersectionSupportEquiv s U V hV hI hW 12
      (positiveConnecting (jV := X.homOfLE (inf_le_right : U ⊓ V ≤ V))
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) hV hI 11 b) =
      positiveConnecting (jV := (V.ι ⁻¹ᵁ U).ι) rfl hV hW 11
        (H_dR_pullback (complementIntersectionIso_comp_structure s U V) hW hI 11 b) := by
  exact H_dR_support_iso_connecting rfl
    (by rw [← Category.assoc, Scheme.homOfLE_ι])
    (Iso.refl _) (complementIntersectionIso U V) (Category.id_comp _)
    (complementIntersectionIso_comp_structure s U V)
    (by simpa only [Iso.refl_hom, Category.comp_id] using
      complementIntersectionIso_comp_inclusion U V)
    hV hV hW hI 12 b

/-- Inverse open-complement excision introduces no boundary sign. -/
theorem openComplementExcision_symm_boundary
    (s : X ⟶ Spec (CommRingCat.of K)) (U V : X.Opens) (hUV : U ⊔ V = ⊤)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme))
    (hV : Nonempty (FinAffineCover V.toScheme))
    (hI : Nonempty (FinAffineCover (U ⊓ V).toScheme))
    (hW : Nonempty (FinAffineCover (V.ι ⁻¹ᵁ U).toScheme))
    (b : H_dR ((U ⊓ V).ι ≫ s) hI 11) :
    (openComplementExcision s U V hUV hX hU hV hI hW 12).symm
      (positiveConnecting (jV := (V.ι ⁻¹ᵁ U).ι) rfl hV hW 11
        (H_dR_pullback (complementIntersectionIso_comp_structure s U V) hW hI 11 b)) =
      (H_dR_support_excision s hUV hX hU hV hI 12).symm
        (positiveConnecting (jV := X.homOfLE (inf_le_right : U ⊓ V ≤ V))
          (by rw [← Category.assoc, Scheme.homOfLE_ι]) hV hI 11 b) := by
  rw [openComplementExcision_eq, ← complementIntersectionSupportEquiv_boundary s U V hV hI hW b]
  simp only [LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

/-- Forgetting inverse excision of the positive boundary is the ordinary
Mayer–Vietoris boundary also for the nested-open complement presentation. -/
theorem openComplementExcision_forget_boundary
    (s : X ⟶ Spec (CommRingCat.of K)) (U V : X.Opens) (hUV : U ⊔ V = ⊤)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme))
    (hV : Nonempty (FinAffineCover V.toScheme))
    (hI : Nonempty (FinAffineCover (U ⊓ V).toScheme))
    (hW : Nonempty (FinAffineCover (V.ι ⁻¹ᵁ U).toScheme))
    (b : (cechDeRhamComplex ((U ⊓ V).ι ≫ s)
      (ExcisionCoverQuad.ofCovers hUV (Classical.choice hU) (Classical.choice hV)).CovUV).H 11) :
    let Q := ExcisionCoverQuad.ofCovers hUV (Classical.choice hU) (Classical.choice hV)
    H_dR_support_to_H_dR (j := U.ι) rfl hX hU 12
      ((openComplementExcision s U V hUV hX hU hV hI hW 12).symm
        (positiveConnecting (jV := (V.ι ⁻¹ᵁ U).ι) rfl hV hW 11
          (H_dR_pullback (complementIntersectionIso_comp_structure s U V) hW hI 11
            (H_dR_equiv ((U ⊓ V).ι ≫ s) hI Q.CovUV 11 b)))) =
      H_dR_equiv s hX Q.CovX 12
        (mayerVietorisConnecting (Q.toChainSquare s)
          (Q.comparison_isQuasiIso s hUV) 11 b) := by
  exact (congrArg (H_dR_support_to_H_dR (j := U.ι) rfl hX hU 12)
    (openComplementExcision_symm_boundary s U V hUV hX hU hV hI hW _)).trans
    (H_dR_support_excision_boundary s hUV hX hU hV hI b)

end OpenComplementBoundary

end QcrGysinBTMVImageFinal

end

end

section

/-!
# Čech suspension and the overlap orientation

The suspension lemmas verify the negative sign for the positive mapping-fiber
boundary, including the totalization factor. The chart-zero volume transports
to the overlap volume with sign `+1`.

The concrete primitives for the two suspensions, and therefore the final image
unit and image identities, remain to be established.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeComputer.CechDeRham
open QcrGysinBTGlobalEnlargeDet QcrGysinBTMVImageClose QcrGysinBTMVImageEnd
open QcrSymbols QcrPfaffianFamily QcrCurveIncidence
open QcrGysinBTGlobalBridge QcrGysinBTGlobalBridgeClose QcrGysinBTGlobalBridgeSeal
open QcrGysinBTMonicProjectiveTraceSeal QcrGysinBTMonicProjectiveTraceComplete
open QcrHypersurfaceResidue QcrGysinBTProductEval
open QcrGysinBT QcrGysinBTNumeratorBridge QcrGysinBTMVImage

namespace QcrGysinBTMVImageComplete

section Suspension

variable {K : Type} [CommRing K]

/-- A primitive on the second open computes the positive Mayer–Vietoris
boundary with a minus sign. This statement applies directly to total complexes. -/
theorem mayerVietorisConnecting_suspension (S : KChainSquare K)
    (hS : S.comparison.IsQuasiIso) (n : ℤ)
    (b : S.D.obj n) (hb : S.D.d n b = 0)
    (ω : S.A.obj (n + 1)) (hω : S.A.d (n + 1) ω = 0)
    (hU : S.f.f (n + 1) ω = 0)
    (c : S.C.obj n) (hc : S.C.d n c = S.g.f (n + 1) ω)
    (hI : S.k.f n c = b) :
    mayerVietorisConnecting S hS n (S.D.mkH n b hb) =
      -S.A.mkH (n + 1) ω hω := by
  have hz : (KComplex.fib S.f).d (n + 1) (-ω, 0) = 0 := by
    apply Prod.ext
    · change S.A.d (n + 1) (-ω) = 0
      simp only [map_neg, hω, neg_zero]
    · change S.B.objEq _ (S.f.f (n + 1) (-ω) - S.B.dEq _ 0) = 0
      simp only [map_neg, hU, neg_zero, map_zero, sub_self]
  have hlift : S.comparison.mapH (n + 1)
      ((KComplex.fib S.f).mkH (n + 1) (-ω, 0) hz) =
      KComplex.fibBoundary S.k n (S.D.mkH n b hb) := by
    erw [KChainMap.mapH_mkH, fibBoundary_mkH]
    apply ((KComplex.fib S.k).mkH_eq_mkH_iff _ _ _ _ _).mpr
    apply ((KComplex.fib S.k).mem_boundaries_succ_iff n _).mpr
    refine ⟨(-c, 0), ?_⟩
    apply Prod.ext
    · change S.C.d n (-c) = S.g.f (n + 1) (-ω) - 0
      simp only [map_neg, hc, sub_zero]
    · change S.D.objEq _ (S.k.f n (-c) - S.D.dEq _ 0) =
        S.h.f (n + 1 - 1) 0 - S.D.objEq _ b
      simp only [map_neg, hI, map_zero, sub_zero, zero_sub]
  erw [mayerVietorisConnecting_of_lift_class S hS n _ _ hlift,
    KChainMap.mapH_mkH]
  rfl

end Suspension

section CechSuspension

variable {K : Type} [CommRing K] {X Y : Scheme}
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}

/-- Pullback preserves a cochain placed in one total bidegree. -/
theorem pullback_totSingle {f : X ⟶ Y} (hf : f ≫ sY = sX)
    (C : FinAffineCover X) (D : FinAffineCover Y)
    (ρ : Fin C.m → Fin D.m) (hρ : ∀ i, C.open_ i ≤ f ⁻¹ᵁ D.open_ (ρ i))
    {p q n : ℕ} (hpq : p + q = n) (c : cechObj sY D.open_ p q) :
    (pullbackChainMap hf C D ρ hρ).f (Int.ofNat n)
      ((cechDeRhamBicomplex sY D).totSingle hpq c) =
      (cechDeRhamBicomplex sX C).totSingle hpq
        (familyCechPullback hf D.open_ C.open_ ρ hρ p q c) := by
  funext i j h α
  change deRhamMap (secPullback hf _) i
    ((cechDeRhamBicomplex sY D).totSingle hpq c i j h (ρ ∘ α)) =
      (cechDeRhamBicomplex sX C).totSingle hpq
        (familyCechPullback hf D.open_ C.open_ ρ hρ p q c) i j h α
  by_cases hi : i = p
  · subst i
    have hj : j = q := by have := h.down; omega
    subst j
    simp only [KBicomplex.totSingle, ↓reduceDIte]
    rfl
  · simp only [KBicomplex.totSingle, dite_eq_right_iff.mpr (fun h ↦ (hi h).elim)]
    exact map_zero _

/-- Alternating cochains pull back to zero when the refinement indices factor
through a family with at most `q` members. -/
theorem familyCechPullback_zero_of_small_image {f : X ⟶ Y} (hf : f ≫ sY = sX)
    {a b r p q : ℕ} (V : Fin a → Y.Opens) (W : Fin b → X.Opens)
    (ρ : Fin b → Fin a) (hρ : ∀ i, W i ≤ f ⁻¹ᵁ V (ρ i))
    (ι : Fin r → Fin a) (κ : Fin b → Fin r) (hidx : ρ = ι ∘ κ) (hr : r ≤ q)
    (c : cechObj sY V p q)
    (hc : ∀ α, ¬Function.Injective α → c α = 0) :
    familyCechPullback hf V W ρ hρ p q c = 0 := by
  funext α
  have hni : ¬Function.Injective (ρ ∘ α) := by
    intro hinj
    have hκ : Function.Injective (κ ∘ α) := by
      intro i j hij
      apply hinj
      simpa only [hidx, Function.comp_apply] using congrArg ι hij
    have hcard := Fintype.card_le_of_injective (κ ∘ α) hκ
    simp only [Fintype.card_fin] at hcard
    omega
  change deRhamMap (secPullback hf _) p (c (ρ ∘ α)) = 0
  rw [hc _ hni, map_zero]

variable [X.IsSeparated]

/-- Čech suspension with the totalization sign made explicit. -/
theorem cech_mv_suspension (s : X ⟶ Spec (CommRingCat.of K))
    {U V : X.Opens} (Q : ExcisionCoverQuad U V) (hUV : U ⊔ V = ⊤)
    {p q : ℕ}
    (η : ClosedCech ((U ⊓ V).ι ≫ s) Q.CovUV p q)
    (ω : ClosedCech s Q.CovX p (q + 1))
    (hU : familyCechPullback (g := U.ι) rfl Q.CovX.open_ Q.CovU.open_
      Q.ρX Q.hρX p (q + 1) ω.val = 0)
    (c : cechObj (V.ι ≫ s) Q.CovV.open_ p q)
    (hc : cechDeRhamDH (V.ι ≫ s) Q.CovV p q c = 0)
    (hδ : cechDiff (V.ι ≫ s) Q.CovV.open_ p q c =
      (-1 : ℤ) ^ p • familyCechPullback (g := V.ι) rfl
        Q.CovX.open_ Q.CovV.open_ Q.πV Q.hπV p (q + 1) ω.val)
    (hI : familyCechPullback
      (g := X.homOfLE (inf_le_right : U ⊓ V ≤ V))
      (by rw [← Category.assoc, Scheme.homOfLE_ι])
      Q.CovV.open_ Q.CovUV.open_ Q.ρV Q.hρV p q c = η.val) :
    mayerVietorisConnecting (Q.toChainSquare s) (Q.comparison_isQuasiIso s hUV)
      (Int.ofNat (p + q)) η.toTotalClass = -ω.toTotalClass := by
  refine mayerVietorisConnecting_suspension (Q.toChainSquare s)
    (Q.comparison_isQuasiIso s hUV) (Int.ofNat (p + q))
    η.toTotal η.toTotal_closed ω.toTotal ω.toTotal_closed ?_
    ((cechDeRhamBicomplex (V.ι ≫ s) Q.CovV).totSingle rfl c) ?_ ?_
  · change (pullbackChainMap (f := U.ι) rfl Q.CovU Q.CovX Q.ρX Q.hρX).f
      (Int.ofNat (p + (q + 1))) ((cechDeRhamBicomplex s Q.CovX).totSingle rfl ω.val) = 0
    erw [pullback_totSingle, hU]
    funext i j h
    by_cases hi : i = p
    · subst i
      have hj : j = q + 1 := by have := h.down; omega
      subst j
      simp only [KBicomplex.totSingle, ↓reduceDIte]
      rfl
    · simp only [KBicomplex.totSingle, dite_eq_right_iff.mpr (fun h ↦ (hi h).elim)]
      rfl
  · change (cechDeRhamBicomplex (V.ι ≫ s) Q.CovV).totD (p + q)
      ((cechDeRhamBicomplex (V.ι ≫ s) Q.CovV).totSingle rfl c) =
        (pullbackChainMap (f := V.ι) rfl Q.CovV Q.CovX Q.πV Q.hπV).f
          (Int.ofNat (p + (q + 1)))
          ((cechDeRhamBicomplex s Q.CovX).totSingle rfl ω.val)
    erw [KBicomplex.totD_totSingle_of_dH_eq_zero _ rfl _ hc]
    change (cechDeRhamBicomplex (V.ι ≫ s) Q.CovV).totSingle _
      ((-1 : ℤ) ^ p • cechDiff (V.ι ≫ s) Q.CovV.open_ p q c) = _
    rw [hδ, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
    exact (pullback_totSingle rfl Q.CovV Q.CovX Q.πV Q.hπV rfl ω.val).symm
  · change (pullbackChainMap
      (f := X.homOfLE (inf_le_right : U ⊓ V ≤ V))
      (by rw [← Category.assoc, Scheme.homOfLE_ι])
      Q.CovUV Q.CovV Q.ρV Q.hρV).f (Int.ofNat (p + q))
        ((cechDeRhamBicomplex (V.ι ≫ s) Q.CovV).totSingle rfl c) = η.toTotal
    erw [pullback_totSingle, hI]
    rfl

end CechSuspension

attribute [local irreducible] Sec.commRing Sec.algebra
attribute [local irreducible] overlapChartPolynomial overlapFieldHom
attribute [local irreducible] sAmbientP5L ambientToProjective

/-- Chart zero has orientation `+1` relative to the overlap volume. -/
theorem overlapBaseVolume_eq_chart_pullback
    (h₀ : (⊤ : monicOverlapOpen.toScheme.Opens) ≤
      overlapChartMorphism ⁻¹ᵁ projectiveProductCover.open_ (0 : Fin 6)) :
    deRhamMap (secPullback overlapChartMorphism_comp_structure h₀) 7
      (deRhamWedge GenericField _ 2 5
        (deRhamMap
          ((productChartPolynomialEquiv 0).toAlgHom.comp
            (IsScalarTower.toAlgHom GenericField PfaffianField
              (MvPolynomial (Fin 5) PfaffianField)))
          2 canonicalPfaffianTwoForm)
        (exteriorPower.ιMulti _ 5 (fun i ↦ KaehlerDifferential.D GenericField _
          (productChartPolynomialEquiv 0 (MvPolynomial.X i))))) =
      overlapBaseVolume := by
  refine (deRhamMap_wedge (secPullback overlapChartMorphism_comp_structure h₀)
    2 5 _ _).trans ?_
  unfold overlapBaseVolume overlapFieldHom overlapChartPolynomial
  apply congrArg₂ (fun α β ↦ deRhamWedge GenericField _ 2 5 α β)
  · exact (LinearMap.congr_fun (deRhamMap_comp _ _ 2) canonicalPfaffianTwoForm).symm
  · refine (deRhamMap_ιMulti GenericField _ _ 5 _).trans ?_
    congr 1
    funext i
    exact kaehlerMap_D _ _

end QcrGysinBTMVImageComplete

end

end

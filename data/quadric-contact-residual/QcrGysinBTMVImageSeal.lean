import Proposal.QcrGysinBTMVImageClose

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

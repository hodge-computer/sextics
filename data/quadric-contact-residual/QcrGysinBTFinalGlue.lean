import Proposal.QcrGysinBTHodge
import Proposal.QcrGysinClassClosing

/-!
# Supported projective trace factorization of the incidence correspondence

The hypersurface Gysin–Künneth compatibility identifies `correspondenceTrace` with
the projective supported trace of the supported cup product. Excision then expresses
this same functional on the actual two projection charts.

The comparison of this excised functional with finite differential trace followed
by Laurent residue is still a geometric obligation. No universal unit-normalized
curve-trace comparison is asserted here.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeComputer.CechDeRham
open QcrSymbols QcrGysinBT QcrGysinBTFinal QcrGysinBTTheorem
open QcrGysinClass hiding sX hX iX
open QcrHypersurfaceResidue (sP5 hP5 traceP5)
open QcrHypersurfaceBridge (sX hX)

namespace QcrGysinBTFinalGlue

attribute [local irreducible] H_dR H_dR_support H_dR_pullback H_dR_support_to_H_dR
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] projectiveCurveSupportExcision
attribute [local irreducible] projectiveDivisorRestrictionHom supportedDivisorGysin
attribute [local irreducible] H_dR_cup H_dR_support_cup_right kunnethPushforward
attribute [local irreducible] H_dR_kunnethMap H_dR_kunnethEquiv traceP5

/-- The frozen supported Gysin trace theorem, expressed using the concrete supported map. -/
private theorem projectiveSupportedTrace_with_class_cover
    (z : H_dR_support (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 10) :
    kunnethPushforward projectiveProductData hP hP5 hAmbientP5L 2 10 traceP5.toLinearMap
      (H_dR_support_to_H_dR (j := projectiveCurveComplement.ι) (sX := sAmbientP5L) rfl
        hAmbientP5L (hProjectiveOpen projectiveCurveComplement) 12
        (supportedDivisorGysin projectiveDivisorRestrictionHom hAmbientP5L
          (hProjectiveOpen projectiveCurveComplement) hAmbient hUC z)) =
      kunnethPushforward ambientProductData hP QcrGysinClass.hX hAmbient 2 8
        QcrHypersurfaceBridge.traceX
          (H_dR_support_to_H_dR (j := U_C.ι) (sX := sAmbientXL) rfl
            hAmbient hUC 10 z) := by
  exact kunnethPushforward_traceP5_gysinX_L_support z

/-- Changing the cover witness explicitly avoids reducing the concrete ambient data. -/
theorem projectiveSupportedTrace_supportedDivisorGysin
    (z : H_dR_support (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 10) :
    kunnethPushforward projectiveProductData hP hP5 hAmbientP5L 2 10 traceP5.toLinearMap
      (H_dR_support_to_H_dR (j := projectiveCurveComplement.ι) (sX := sAmbientP5L) rfl
        hAmbientP5L (hProjectiveOpen projectiveCurveComplement) 12
        (supportedDivisorGysin projectiveDivisorRestrictionHom hAmbientP5L
          (hProjectiveOpen projectiveCurveComplement) hAmbient hUC z)) =
      kunnethPushforward ambientProductData hP hX hAmbient 2 8
        QcrHypersurfaceBridge.traceX
          (H_dR_support_to_H_dR (j := U_C.ι) (sX := sAmbientXL) rfl
            hAmbient hUC 10 z) := by
  exact (projectiveSupportedTrace_with_class_cover z).trans
    (congrArg (fun h : Nonempty (FinAffineCover QcrHypersurfaceBridge.genericX) ↦
      kunnethPushforward ambientProductData hP h hAmbient 2 8 QcrHypersurfaceBridge.traceX
        (H_dR_support_to_H_dR (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 10 z))
      (Subsingleton.elim QcrGysinClass.hX hX))

/-- The ambient trace of a supported cup class equals its supported projective trace. -/
theorem kunnethPushforward_supportedCup_eq_projectiveTrace
    (gammaSupp : H_dR_support (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 6)
    (alpha : H_dR sX hX 4) :
    kunnethPushforward ambientProductData hP hX hAmbient 2 8 QcrHypersurfaceBridge.traceX
      (H_dR_cup sAmbientXL hAmbient 6 4
        (H_dR_support_to_H_dR (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 6 gammaSupp)
        (H_dR_pullback ambientProductData.h₂ hAmbient hX 4 alpha)) =
      kunnethPushforward projectiveProductData hP hP5 hAmbientP5L 2 10 traceP5.toLinearMap
        (H_dR_support_to_H_dR (j := projectiveCurveComplement.ι) (sX := sAmbientP5L) rfl
          hAmbientP5L (hProjectiveOpen projectiveCurveComplement) 12
          (supportedDivisorGysin projectiveDivisorRestrictionHom hAmbientP5L
            (hProjectiveOpen projectiveCurveComplement) hAmbient hUC
            (H_dR_support_cup_right (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 6 4
              gammaSupp (H_dR_pullback ambientProductData.h₂ hAmbient hX 4 alpha)))) := by
  have hf := H_dR_support_to_H_dR_cup_right (j := U_C.ι) (sX := sAmbientXL) rfl
    hAmbient hUC 6 4 gammaSupp (H_dR_pullback ambientProductData.h₂ hAmbient hX 4 alpha)
  exact (congrArg (kunnethPushforward ambientProductData hP hX hAmbient 2 8
    QcrHypersurfaceBridge.traceX) hf).symm.trans
      (projectiveSupportedTrace_supportedDivisorGysin
        (H_dR_support_cup_right (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 6 4
          gammaSupp (H_dR_pullback ambientProductData.h₂ hAmbient hX 4 alpha))).symm

/-- The projective trace transported to the actual two-chart support neighbourhood. -/
def projectiveExcisionTrace
    (z : H_dR_support (j := ambientP5L.homOfLE
      (inf_le_right : projectiveCurveComplement ⊓ projectiveProjectionNeighbourhood ≤
        projectiveProjectionNeighbourhood))
      (sX := projectiveProjectionNeighbourhood.ι ≫ sAmbientP5L)
      (by rw [← Category.assoc, Scheme.homOfLE_ι])
      (hProjectiveOpen projectiveProjectionNeighbourhood)
      (hProjectiveOpen (projectiveCurveComplement ⊓ projectiveProjectionNeighbourhood)) 12) :
    H_dR sP hP 2 :=
  kunnethPushforward projectiveProductData hP hP5 hAmbientP5L 2 10 traceP5.toLinearMap
    (H_dR_support_to_H_dR (j := projectiveCurveComplement.ι) (sX := sAmbientP5L) rfl
      hAmbientP5L (hProjectiveOpen projectiveCurveComplement) 12
      ((projectiveCurveSupportExcision 12).symm z))

/-- The actual incidence correspondence, expressed on the two projection charts.
Comparing this value with `curveTrace_dR` is the remaining residue-trace identity. -/
theorem correspondenceTrace_gammaSupported_eq_excisionTrace (alpha : H_dR sX hX 4) :
    correspondenceTrace QcrGysinClassClosing.gammaSupported alpha =
      projectiveExcisionTrace
        ((projectiveCurveSupportExcision 12)
          (supportedDivisorGysin projectiveDivisorRestrictionHom hAmbientP5L
            (hProjectiveOpen projectiveCurveComplement) hAmbient hUC
            (H_dR_support_cup_right (j := U_C.ι) (sX := sAmbientXL) rfl hAmbient hUC 6 4
              QcrGysinClassClosing.gammaSupported
              (H_dR_pullback ambientProductData.h₂ hAmbient hX 4 alpha)))) := by
  unfold projectiveExcisionTrace
  rw [LinearEquiv.symm_apply_apply]
  exact (QcrGysinBTHodge.correspondenceTrace_apply QcrGysinClassClosing.gammaSupported alpha).trans
    (kunnethPushforward_supportedCup_eq_projectiveTrace QcrGysinClassClosing.gammaSupported alpha)

end QcrGysinBTFinalGlue

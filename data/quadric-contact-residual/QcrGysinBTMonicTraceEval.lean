import Proposal.QcrGysinBTMonicProjectiveTraceEnd
import Proposal.QcrGysinBTNumeratorBridge

/-!
# Evaluation of the concrete monic fraction class

The frozen projective trace evaluates the monic fraction with unit `+1`.
The numerator bridge identifies its Laurent coefficient with the residue
of the finite curve trace, giving the unconditional evaluation interface.
-/

set_option autoImplicit false

noncomputable section

open HodgeComputer.CechDeRham
open QcrSymbols QcrGysinBT QcrGysinBTFinal QcrTraceForm
open QcrGysinBTTheorem QcrGysinClass QcrHypersurfaceResidue QcrGysinBTStdSeal
open QcrGysinBTMonicCover QcrGysinBTNumeratorBridge
open QcrGysinBTMonicProjectiveTraceComplete QcrGysinBTMonicProjectiveTraceEnd

attribute [local irreducible] H_dR H_dR.addCommGroup H_dR.module
attribute [local irreducible] kunnethPushforward

namespace QcrGysinBTMonicTraceEval

/-- The monic projective fraction associated to an overlap three-form. -/
def concreteMonicFractionClass
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3) :
    H_dR sAmbientP5L hAmbientP5L 12 :=
  monicFractionClass monicHomogPoly concreteMonicData canonicalPfaffianTwoForm
    (boundedRegularNumerator θ)

/-- Product residue evaluates the fraction as the residue of the finite curve trace. -/
theorem concreteMonicFractionClass_eval
    (θ : deRhamModule GenericField (Sec curveToK (curveOpen0 ⊓ curveOpen1)) 3) :
    QcrGysinBTProductEvalClose.prodResidueH (concreteMonicFractionClass θ) =
      QcrGysinBinding.ratFuncResidueClass (QcrGysinBTFourNormal.finiteCurveTrace θ) :=
  calc
    _ = kunnethPushforward projectiveProductData hP hP5 hAmbientP5L 2 10 projStdResidue
        (concreteMonicFractionClass θ) :=
      LinearMap.congr_fun (show QcrGysinBTProductEvalClose.prodResidueH =
        kunnethPushforward projectiveProductData hP hP5 hAmbientP5L 2 10 projStdResidue
          from rfl) _
    _ = _ := (monicFractionClass_evaluation monicHomogPoly concreteMonicData
      canonicalPfaffianTwoForm (boundedRegularNumerator θ)).trans
        (coeff_neg_one_boundedRegularNumerator_eq_ratFuncResidueClass θ)

end QcrGysinBTMonicTraceEval

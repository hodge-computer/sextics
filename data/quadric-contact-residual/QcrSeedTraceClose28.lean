import Proposal.QcrSeedTraceTableNShard0
import Proposal.QcrSeedTraceTableNShard1
import Proposal.QcrSeedTraceTableNShard2
import Proposal.QcrSeedTraceTableNShard3
import Proposal.QcrSeedTraceTableNShard4
import Proposal.QcrSeedTraceTableNShard5
import Proposal.QcrSeedTraceTableT
import Proposal.QcrSeedTraceTableJ

/-!
# QcrSeedTraceClose28

Consolidated module combining: `QcrSeedTraceTableNFinal`, `QcrSeedTraceClose28`.
-/

set_option autoImplicit false

section

/-! The 48 scalar comparisons identify the degree-at-most-47 numerator. -/

namespace QcrSeedTraceTableNFinal
open QcrSeedTraceTableNGmp QcrSeedTraceKernelCert

theorem scalar_comparison (c : Fin 48) :
    QcrSeedTraceTableNEval.evaluateVector (c.val : K)
      (vector QcrSeedTraceKernelData.numerator) =
        QcrSeedTraceTableNEval.numeratorAt (c.val : K) := by
  fin_cases c
  · exact QcrSeedTraceTableNShard0.scalar0
  · exact QcrSeedTraceTableNShard0.scalar1
  · exact QcrSeedTraceTableNShard0.scalar2
  · exact QcrSeedTraceTableNShard0.scalar3
  · exact QcrSeedTraceTableNShard0.scalar4
  · exact QcrSeedTraceTableNShard0.scalar5
  · exact QcrSeedTraceTableNShard0.scalar6
  · exact QcrSeedTraceTableNShard0.scalar7
  · exact QcrSeedTraceTableNShard1.scalar8
  · exact QcrSeedTraceTableNShard1.scalar9
  · exact QcrSeedTraceTableNShard1.scalar10
  · exact QcrSeedTraceTableNShard1.scalar11
  · exact QcrSeedTraceTableNShard1.scalar12
  · exact QcrSeedTraceTableNShard1.scalar13
  · exact QcrSeedTraceTableNShard1.scalar14
  · exact QcrSeedTraceTableNShard1.scalar15
  · exact QcrSeedTraceTableNShard2.scalar16
  · exact QcrSeedTraceTableNShard2.scalar17
  · exact QcrSeedTraceTableNShard2.scalar18
  · exact QcrSeedTraceTableNShard2.scalar19
  · exact QcrSeedTraceTableNShard2.scalar20
  · exact QcrSeedTraceTableNShard2.scalar21
  · exact QcrSeedTraceTableNShard2.scalar22
  · exact QcrSeedTraceTableNShard2.scalar23
  · exact QcrSeedTraceTableNShard3.scalar24
  · exact QcrSeedTraceTableNShard3.scalar25
  · exact QcrSeedTraceTableNShard3.scalar26
  · exact QcrSeedTraceTableNShard3.scalar27
  · exact QcrSeedTraceTableNShard3.scalar28
  · exact QcrSeedTraceTableNShard3.scalar29
  · exact QcrSeedTraceTableNShard3.scalar30
  · exact QcrSeedTraceTableNShard3.scalar31
  · exact QcrSeedTraceTableNShard4.scalar32
  · exact QcrSeedTraceTableNShard4.scalar33
  · exact QcrSeedTraceTableNShard4.scalar34
  · exact QcrSeedTraceTableNShard4.scalar35
  · exact QcrSeedTraceTableNShard4.scalar36
  · exact QcrSeedTraceTableNShard4.scalar37
  · exact QcrSeedTraceTableNShard4.scalar38
  · exact QcrSeedTraceTableNShard4.scalar39
  · exact QcrSeedTraceTableNShard5.scalar40
  · exact QcrSeedTraceTableNShard5.scalar41
  · exact QcrSeedTraceTableNShard5.scalar42
  · exact QcrSeedTraceTableNShard5.scalar43
  · exact QcrSeedTraceTableNShard5.scalar44
  · exact QcrSeedTraceTableNShard5.scalar45
  · exact QcrSeedTraceTableNShard5.scalar46
  · exact QcrSeedTraceTableNShard5.scalar47

theorem numerator_identification :
    QcrSeedTraceKernelCert.functionFieldVector QcrSeedTraceKernelData.numerator =
      QcrSeedTraceSealed28.coordinates
        (QcrSeedTraceCert28.seedClearedDifferentialNumerator ⟨28, by decide⟩) :=
  QcrSeedTraceTableNEval.numerator_identification_of_scalar_evaluations
    47 (by decide) (by decide) numerator_degree47 scalar_comparison

end QcrSeedTraceTableNFinal

end

section

/-! The three independently checked table identifications close the seed binding. -/

namespace QcrSeedTraceClose28

theorem exists_concreteSeedBinding :
    ∃ B : QcrTraceFormInstance.ConcreteSeedBinding QcrSeedTraceTheorem.concreteSpreadModel,
      B.seedTraceValue = 58 :=
  QcrSeedTraceSealed28.exists_concreteSeedBinding_of_identifications
    QcrSeedTraceTableJ.jacobian_identification
    QcrSeedTraceTableNFinal.numerator_identification
    QcrSeedTraceTableT.traces_identification

theorem reducedTargetNonvanishing :
    QcrCartierNonexact.ReducedTargetNonvanishing QcrSeedTraceTheorem.concreteSpreadModel :=
  QcrSeedTraceSealed28.reducedTargetNonvanishing_of_identifications
    QcrSeedTraceTableJ.jacobian_identification
    QcrSeedTraceTableNFinal.numerator_identification
    QcrSeedTraceTableT.traces_identification

end QcrSeedTraceClose28

end

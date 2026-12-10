import Proposal.QcrSeedTraceTableT
import Proposal.QcrSeedTraceTableJ
import Proposal.QcrSeedTraceTableNFinal

/-! The three independently checked table identifications close the seed binding. -/

set_option autoImplicit false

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

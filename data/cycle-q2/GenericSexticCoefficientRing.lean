import Proposal.GenericInvariantPolynomial
import Mathlib.Analysis.Complex.Basic

/-!
# The original universal sextic coefficient ring

Exact generic declarations extracted from pinned aa6b96f sources.
Original public names and mathematical definitions are retained.
Extraction provenance is recorded in continuation-evidence/foundations.
Prepared with OpenAI ChatGPT assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2GenericSexticGradient
open MvPolynomial CycleQ2IncidenceNormalForm
abbrev CoeffRing := MvPolynomial (FullInvariantIndex 6) ℂ

def universalF : MvPolynomial (Fin 5) CoeffRing := fullInvariantPolynomial 6 X
end CycleQ2GenericSexticGradient
end

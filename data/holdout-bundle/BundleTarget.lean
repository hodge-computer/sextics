import HodgeTarget
import Proposal.BundleAssembly

/-! Exact binding to the generated protected holdout-bundle target. -/

noncomputable section
namespace HoldoutBundle
open ResidueCalculus FermatCover

theorem protected_polynomial : HodgeSubmission.F = (physicalSextic .split) := by
  unfold HodgeSubmission.F physicalSextic
  ring

theorem protected_source : HodgeSubmission.A = Abundle := by
  unfold HodgeSubmission.A Abundle Astar holdoutSource
  ring

theorem protected_pole : HodgeSubmission.q = 1 := rfl

theorem protected_certificate_of_bundle
    (h : HodgeComputer.HasCertificate (physicalSextic .split) 1 Abundle) :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  rw [protected_polynomial, protected_source, protected_pole]
  exact h

end HoldoutBundle

#print axioms HoldoutBundle.protected_certificate_of_bundle

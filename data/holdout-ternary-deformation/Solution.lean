import HodgeTarget
import HodgeComputer.Constructions.FermatCover.Weighted

/-!
The ternary deformation of `hodgepodgeconjecture` specializes the split
Fermat cover of `fqlx`. The weighted integration proof uses the quotient
in five independent coordinates. Prepared with OpenAI Codex assistance
for `benediamond`.
-/

open FermatCover FermatCover.Ambient

theorem Submission.certificate :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  have h : HodgeSubmission.F = deformedSextic (1 / 14) := by
    have h7 : (1 / 7 : ℂ) = 2 * (1 / 14) := by norm_num
    simp [HodgeSubmission.F, deformedSextic, physicalSextic, h7, map_ofNat]
    ring
  rw [h]
  exact deformed_certificate (1 / 14)

#print axioms Submission.certificate

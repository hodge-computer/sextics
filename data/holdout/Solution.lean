import HodgeTarget
import HodgeComputer.Constructions.FermatCover.Weighted

/-!
The split Fermat cover and deck cancellation are due to `fqlx` with OpenAI
ChatGPT assistance. The weighted integration proof specializes the shared
ternary family at zero. Prepared with OpenAI Codex assistance for `benediamond`.
-/

open FermatCover FermatCover.Ambient MvPolynomial

theorem Submission.certificate :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  change HodgeComputer.HasCertificate (physicalSextic .split) 1 (X 0 ^ 3 * X 3 ^ 3)
  simpa only [deformedSextic_zero] using deformed_certificate 0

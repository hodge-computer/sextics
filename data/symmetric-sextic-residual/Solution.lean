import Proposal.PencilFrame
import Proposal.SymmetricPiola

/-! A certificate from the three singular conics of the marked pencil. -/

noncomputable section
namespace SymmetricSexticResidual.Pencil
open K5Field ThreeConics

variable {L : Type*} [Field L] [CharZero L] [Algebra K5 L] [FiniteDimensional K5 L]

/-- The three directional-resultant fields, descended at fixed slope. -/
def primitive (r : Fin 3 → L) : Fin 4 → K5 :=
  let φ := algebraMap K5 L
  let p := point.map φ
  field r (fun i => (Cubic.surface p (φ Q_K) (r i)).vector (Cubic.quad p (r i)))

theorem primitive_eq (r : Fin 3 → L) (hr : (point.map (algebraMap K5 L)).Roots r) :
    srcX + resDivW (primitive r) = 0 := by
  let φ := algebraMap K5 L
  let p := point.map φ
  apply equation _ _ hr
  obtain ⟨hS,hQ,hT,hk,hR,hN,hP,hab⟩ := coordinates (K := L)
  intro i
  obtain ⟨h,_,_,_,hg⟩ := hr.ok i
  obtain ⟨hf,hres⟩ := frame_ne φ _ h
  rw [X0,Y0,map_sub,map_sub,map_mul,map_ofNat]
  exact Cubic.lift p (φ Q_K) (r i) baseD hS hQ hT hk hR hN hP hab h hg hf hres

end SymmetricSexticResidual.Pencil

namespace Submission
open SymmetricSexticResidual

theorem certificate :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  obtain ⟨L,hL,r,hr⟩ := Pencil.split
  let : FiniteDimensional K5Field.K5 L := hL
  exact SymmetricPiola.certificate_of_K5_pde _ (Pencil.primitive_eq r hr)

end Submission

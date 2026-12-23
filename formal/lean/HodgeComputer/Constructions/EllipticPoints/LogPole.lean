import HodgeComputer.Constructions.EllipticPoints.ExteriorDiff
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

/-!
# The coefficient of df/f

A logarithmic form in an ambient ring has numerator df ∧ α + f β.
Contraction by a normal followed by restriction recovers α on f = 0.
This proves uniqueness independently of the presentation, the normal
and the choice of regular summand. The sign convention puts df/f first.
-/

noncomputable section
namespace EllipticPoints.Interior
open HodgeComputer.CechDeRham

variable {A B C : Type} [CommRing A] [Algebra ℂ A]
  [CommRing B] [Algebra ℂ B] [CommRing C] [Algebra ℂ C]

def contract (D : Derivation ℂ A A) : E A →ₗ[A] E A :=
  CliffordAlgebra.contractLeft (Q := 0) D.liftKaehlerDifferential

theorem contract_dx (D : Derivation ℂ A A) (f : A) (α : E A) :
    contract D (dx f * α) = D f • α - dx f * contract D α := by
  have h := CliffordAlgebra.contractLeft_ι_mul (Q := 0)
    D.liftKaehlerDifferential (KaehlerDifferential.D ℂ A f) α
  rw [Derivation.liftKaehlerDifferential_comp_D] at h
  exact h

/-- Apply to a numerator with denominator f, with Df invertible on f = 0. -/
def logRes (φ : A →ₐ[ℂ] B) (D : Derivation ℂ A A) (a : B) (ω : E A) : E B :=
  a • deRhamAlgMap φ (contract D ω)

def logNum (f : A) (α β : E A) : E A := dx f * α + f • β

variable {f : A} {φ : A →ₐ[ℂ] B} {D : Derivation ℂ A A} {a : B}

theorem logRes_eq (hf : φ f = 0) (hD : φ (D f) * a = 1) (α β : E A) :
    logRes φ D a (logNum f α β) = deRhamAlgMap φ α := by
  rw [logRes, logNum, map_add, contract_dx, map_smul, map_add, map_sub,
    map_smul_E, map_mul, map_dx, map_smul_E, hf, map_zero, zero_mul, sub_zero,
    zero_smul, add_zero, smul_smul, mul_comm, hD, one_smul]

theorem logRes_independent {D' : Derivation ℂ A A} {b : B}
    (hf : φ f = 0) (hD : φ (D f) * a = 1) (hD' : φ (D' f) * b = 1)
    {ω : E A} (h : ∃ α β, ω = logNum f α β) :
    logRes φ D a ω = logRes φ D' b ω := by
  obtain ⟨α, β, rfl⟩ := h
  rw [logRes_eq hf hD, logRes_eq hf hD']

theorem logRes_regular (hf : φ f = 0) (D : Derivation ℂ A A) (a : B) (ω β : E A) :
    logRes φ D a (ω + f • β) = logRes φ D a ω := by
  rw [logRes, map_add, map_smul, map_add, map_smul_E, hf, zero_smul, add_zero, logRes]

theorem logRes_unique (hf : φ f = 0) (hD : φ (D f) * a = 1)
    {α β α' β' : E A} (h : logNum f α β = logNum f α' β') :
    deRhamAlgMap φ α = deRhamAlgMap φ α' := by
  rw [← logRes_eq hf hD α β, h, logRes_eq hf hD]

/-- Evaluate a form on the complement of the pole. -/
def onComplement (ψ : A →ₐ[ℂ] C) (u : C) (ω : E A) : E C := u • deRhamAlgMap ψ ω

theorem onComplement_eq {ψ : A →ₐ[ℂ] C} {u : C} (hu : ψ f * u = 1) (α β : E A) :
    onComplement ψ u (logNum f α β) =
      u • (dx (ψ f) * deRhamAlgMap ψ α) + deRhamAlgMap ψ β := by
  rw [onComplement, logNum, map_add, map_smul_E, map_mul, map_dx, smul_add,
    smul_smul, mul_comm, hu, one_smul]

theorem d_onComplement {ψ : A →ₐ[ℂ] C} {u : C} (hu : ψ f * u = 1) (α β : E A) :
    deRhamTotalDiff ℂ C (onComplement ψ u (logNum f α β)) =
      onComplement ψ u (logNum f (-deRhamTotalDiff ℂ A α) (deRhamTotalDiff ℂ A β)) := by
  have he := congrArg (dx (A := C)) hu
  rw [Derivation.leibniz, Derivation.map_one_eq_zero] at he
  have hc := congrArg (u • ·) he
  rw [smul_add, smul_smul, mul_comm u (ψ f), hu, one_smul, smul_smul, smul_zero] at hc
  rw [onComplement_eq hu, onComplement_eq hu, map_add, d_smul, d_dx_mul,
    eq_neg_of_add_eq_zero_left hc, neg_mul, smul_mul_assoc, ← mul_assoc,
    dx_sq, zero_mul, smul_zero, neg_zero, zero_add, map_neg, mul_neg,
    deRhamAlgMap_totalDiff, deRhamAlgMap_totalDiff]

theorem logRes_d (hf : φ f = 0) (hD : φ (D f) * a = 1) (α β : E A) :
    logRes φ D a (logNum f (-deRhamTotalDiff ℂ A α) (deRhamTotalDiff ℂ A β)) =
      -deRhamTotalDiff ℂ B (logRes φ D a (logNum f α β)) := by
  rw [logRes_eq hf hD, logRes_eq hf hD, map_neg, deRhamAlgMap_totalDiff]

end EllipticPoints.Interior

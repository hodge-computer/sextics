import Proposal.Weights
import Proposal.PlaneData

/-!
For each row, shift by the listed exponents before evaluation. Only the
coefficient of z²⁸ k⁶ in H survives on the test fiber.

Prepared with OpenAI ChatGPT assistance.
-/
noncomputable section
namespace Reflection408
open HodgeComputer MvPolynomial Plane408 Powers

variable {K : Type*} [Field K] [CharZero K] (φ : Poly →+* K)

def eH : Powers := ⟨40,0,0,0,40,4,58,34⟩

def vH : K → K := liftForm φ eH H

theorem sheetH (h : Function.Injective φ) :
    Sheet φ 204 (vH φ) (fun _ => -(2^44)) := by
  have hv : valid 204 eH H = true := by decide +kernel
  have ht : atBase eH H = -(2^44) := by decide +kernel
  simpa only [vH, ht, Int.cast_neg, Int.cast_pow, Int.cast_ofNat, Int.cast_zero] using
    lift_sheet φ h eH _ H hv

def eNA : Powers := ⟨40,0,0,1,43,3,57,33⟩

def vNA : K → K := liftForm φ eNA NA

theorem sheetNA (h : Function.Injective φ) :
    Sheet φ 203 (vNA φ) (fun _ => 0) := by
  have hv : valid 203 eNA NA = true := by decide +kernel
  have ht : atBase eNA NA = 0 := by decide +kernel
  simpa only [vNA, ht, Int.cast_neg, Int.cast_pow, Int.cast_ofNat, Int.cast_zero] using
    lift_sheet φ h eNA _ NA hv

def eNB : Powers := ⟨40,0,0,1,42,2,56,32⟩

def vNB : K → K := liftForm φ eNB NB

theorem sheetNB (h : Function.Injective φ) :
    Sheet φ 197 (vNB φ) (fun _ => 0) := by
  have hv : valid 197 eNB NB = true := by decide +kernel
  have ht : atBase eNB NB = 0 := by decide +kernel
  simpa only [vNB, ht, Int.cast_neg, Int.cast_pow, Int.cast_ofNat, Int.cast_zero] using
    lift_sheet φ h eNB _ NB hv

def eNC : Powers := ⟨40,0,0,2,42,2,56,32⟩

def vNC : K → K := liftForm φ eNC NC

theorem sheetNC (h : Function.Injective φ) :
    Sheet φ 198 (vNC φ) (fun _ => 0) := by
  have hv : valid 198 eNC NC = true := by decide +kernel
  have ht : atBase eNC NC = 0 := by decide +kernel
  simpa only [vNC, ht, Int.cast_neg, Int.cast_pow, Int.cast_ofNat, Int.cast_zero] using
    lift_sheet φ h eNC _ NC hv

def eND : Powers := ⟨40,0,0,1,38,4,58,32⟩

def vND : K → K := liftForm φ eND ND

theorem sheetND (h : Function.Injective φ) :
    Sheet φ 197 (vND φ) (fun _ => 0) := by
  have hv : valid 197 eND ND = true := by decide +kernel
  have ht : atBase eND ND = 0 := by decide +kernel
  simpa only [vND, ht, Int.cast_neg, Int.cast_pow, Int.cast_ofNat, Int.cast_zero] using
    lift_sheet φ h eND _ ND hv

end Reflection408

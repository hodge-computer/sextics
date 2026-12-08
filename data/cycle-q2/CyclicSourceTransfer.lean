import Proposal.Workspace
import HodgeComputer.CertificateOperations
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! A partial certificate from the two cyclic rotations of the accepted pole-one source.
Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md. -/

noncomputable section
namespace CycleQ2CyclicTransfer
open MvPolynomial HodgeComputer HodgeTestbed CycleQ2Workspace

/-- The active endpoint coordinates in the accepted holdout cubic-surface chart. -/
def endpointImage (k c d : ℂ) : ℂ × ℂ := (c^2 + k^2*d^2, k*c*d)

def sliceValue (c d : ℂ) := eval ![1,1,c,1,1,d] originalF

/-- Even with the first two coordinate pairs fixed and nonzero, the protected
cyclic sextic takes two different values on a single holdout chart fiber. -/
theorem endpoint_collision (k : ℂ) (hk : k^3 = 1) :
    endpointImage k 1 2 = endpointImage k (2*k) (k^2) ∧
      sliceValue 1 2 ≠ sliceValue (2*k) (k^2) := by
  have h6 : k^6 = 1 := by rw [show 6 = 3*2 by decide, pow_mul, hk, one_pow]
  have h12 : k^12 = 1 := by rw [show 12 = 6*2 by decide, pow_mul, h6, one_pow]
  have h5 : k^5 = k^2 := by rw [show 5 = 3+2 by decide, pow_add, hk, one_mul]
  constructor
  · apply Prod.ext
    · change 1^2 + k^2*2^2 = (2*k)^2 + k^2*(k^2)^2
      linear_combination -h6
    · change k*1*2 = k*(2*k)*k^2
      linear_combination -2*k*hk
  · have eq : sliceValue 1 2 - sliceValue (2*k) (k^2) = 1 - 4*k^2 := by
      simp [sliceValue, originalF, HodgeSubmission.F, Fin.isValue]
      linear_combination -64*h6 - h12 - 4*h5 - hk
    intro h
    rw [h, sub_self] at eq
    have e : (4*k^2)^3 = (1 : ℂ)^3 := congrArg (fun v : ℂ => v^3) (by linear_combination eq)
    rw [mul_pow, ← pow_mul, show 2*3 = 6 by decide, h6] at e
    norm_num at e

private abbrev z (i : Fin 6) : Poly := X i
/-- Interchange the endpoint variables while preserving the holdout coordinates. -/
def endpointSwap (k : ℂ) : Poly →+* Poly :=
  eval₂Hom C ![z 0, z 1, C k * z 5, z 3, z 4, C (k^2) * z 2]

theorem endpoint_not_fixed (k : ℂ) (hk : k^3 = 1) : endpointSwap k originalF ≠ originalF := by
  intro h
  apply (endpoint_collision k hk).2
  calc
    sliceValue 1 2 = eval ![1,1,1,1,1,2] (endpointSwap k originalF) :=
      congrArg (eval ![1,1,1,1,1,2]) h.symm
    _ = sliceValue (2*k) (k^2) := by
      simp [sliceValue, endpointSwap, originalF, HodgeSubmission.F, z, Fin.isValue]
      ring

/-- Clearing an invariant rational expression for the cyclic sextic would make the sextic fixed. -/
theorem no_endpoint_fraction (k : ℂ) (hk : k^3 = 1) (P Q : Poly) (hn : Q ≠ 0)
    (hP : endpointSwap k P = P) (hQ : endpointSwap k Q = Q) : Q * originalF ≠ P := by
  intro e
  have he := congrArg (endpointSwap k) e
  rw [map_mul, hQ, hP, ← e] at he
  exact endpoint_not_fixed k hk (mul_left_cancel₀ hn he)

private abbrev third : Poly := C (1 / 3 : ℂ)
private def pairMonomial : Poly := z 0 * z 1 ^ 2 * z 3 * z 4 ^ 2

/-- The two rotated cubic-pair sources, with their sextic multipliers, and the
lower-pole term contributed by the divergence. -/
def remainder : Poly :=
  (z 1 ^ 3 * z 4 ^ 3) * (4 * z 1 ^ 2 * z 2 ^ 4 - third * z 1 ^ 2 * z 2 * z 5 * z 0 * z 3) +
    (z 2 ^ 3 * z 5 ^ 3) * (48 * z 1 ^ 2 * z 4 ^ 2 * z 5 ^ 2) + originalF * (third * pairMonomial)

/-- A degree-seven field supported in the two endpoint coordinates. -/
def current : Fin 6 → Poly :=
  ![0, 0, third * (pairMonomial * z 2), 0, 0, C (-4 : ℂ) * (z 1 ^ 2 * z 2 ^ 3 * z 4 ^ 2)]

theorem source_identity :
    originalA - remainder = 2 * directional originalF current - originalF * divergence current := by
  simp [originalA, originalF, HodgeSubmission.A, HodgeSubmission.F, remainder, current,
    pairMonomial, third, z, directional, divergence, Fin.sum_univ_succ, pderiv_X,
    Pi.single_apply, Derivation.leibniz, Fin.isValue]
  apply MvPolynomial.funext
  intro v
  simp only [map_add, map_mul, map_pow, map_sub, map_neg, map_ofNat, eval_X, eval_C]
  ring

private theorem current_homogeneous (i : Fin 6) : (current i).IsHomogeneous 7 := by
  have hx (j : Fin 6) := isHomogeneous_X ℂ j
  have h0 : (0 : Poly).IsHomogeneous 7 := isHomogeneous_zero _ _ _
  have h2 : (third * (pairMonomial * z 2)).IsHomogeneous 7 :=
    (((((hx 0).mul ((hx 1).pow 2)).mul (hx 3)).mul ((hx 4).pow 2)).mul (hx 2)).C_mul _
  have h5 : (C (-4 : ℂ) * (z 1 ^ 2 * z 2 ^ 3 * z 4 ^ 2)).IsHomogeneous 7 :=
    ((((hx 1).pow 2).mul ((hx 2).pow 3)).mul ((hx 4).pow 2)).C_mul _
  fin_cases i
  · exact h0
  · exact h0
  · exact h2
  · exact h0
  · exact h0
  · exact h5

private theorem correction_homogeneous : (originalA - remainder).IsHomogeneous 12 := by
  rw [source_identity]
  have hdir : (directional originalF current).IsHomogeneous 12 := by
    apply IsHomogeneous.sum Finset.univ
    intro i _
    exact (originalF_homogeneous.pderiv (i := i)).mul (current_homogeneous i)
  have hdiv : (divergence current).IsHomogeneous 6 := by
    apply IsHomogeneous.sum Finset.univ
    intro i _
    exact (current_homogeneous i).pderiv
  exact (by simpa only [map_ofNat] using hdir.C_mul (2 : ℂ) :
    (2 * directional originalF current).IsHomogeneous 12).sub (originalF_homogeneous.mul hdiv)

/-- The explicit polynomial current certifies the part removed from the protected numerator. -/
theorem correction_verified : Verify originalF (originalA - remainder) 6 2 1 current 0 where
  hypersurface_ne_zero := originalF_ne_zero
  hypersurface_homogeneous := originalF_homogeneous
  source_homogeneous := Homogeneous.of_isHomogeneous correction_homogeneous
  denominator_ne_zero := one_ne_zero
  denominator_homogeneous := by simpa using isHomogeneous_one (Fin 6) ℂ
  numerator_homogeneous i := by simpa using Homogeneous.of_isHomogeneous (current_homogeneous i)
  denominator_legal := isRelPrime_one_right
  identity := by
    rw [source_identity]
    simp [defect, divergenceNumerator, directional]

/-- A certificate for the remaining source completes the protected pole-two instance. -/
theorem certificate_of_remainder (h : HasCertificate originalF 2 remainder) : OriginalGoal := by
  change HasCertificate originalF 2 originalA
  have combined := correction_verified.hasCertificate.add h
  simpa only [sub_add_cancel] using combined

end CycleQ2CyclicTransfer
#print axioms CycleQ2CyclicTransfer.no_endpoint_fraction
#print axioms CycleQ2CyclicTransfer.correction_verified
#print axioms CycleQ2CyclicTransfer.certificate_of_remainder

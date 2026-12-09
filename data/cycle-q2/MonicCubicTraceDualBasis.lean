import Proposal.GeometricHodgeTwistTorus

/-!
# Explicit dual basis for the actual monic cubic coefficient trace

SOURCE-ONLY DRAFT: prepared against aa6b96f9c49cc7e7896545e139c4c9b9c2f195d0.
This file has not been elaborated or kernel checked.

For w^3 + c₂*w² + c₁*w + c₀ = 0, the elements
  w² + c₂*w + c₁, w + c₂, 1
are dual to 1, w, w² under multiplication followed by the w² coefficient.
The final section instantiates the identities with the existing localized
cubic, its actual power basis, and its proved root relation.

This does not claim the negative-twist global pairing or the fixed H³ bound.
-/

set_option autoImplicit false

noncomputable section

namespace CycleQ2MonicCubicTraceDualBasis

open Module CycleQ2CubicCoefficientTrace

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- Coefficients of the three explicit trace-dual elements, in order 1,w,w². -/
def dualCoefficients (c : Fin 3 → A) (j : Fin 3) : Fin 3 → A :=
  ![![c 1, c 2, 1], ![c 2, 1, 0], ![1, 0, 0]] j

def dualElement (w : B) (c : Fin 3 → A) (j : Fin 3) : B :=
  normal w (dualCoefficients c j)

theorem dualElement_zero (w : B) (c : Fin 3 → A) :
    dualElement w c 0 =
      w^2 + algebraMap A B (c 2) * w + algebraMap A B (c 1) := by
  simp [dualElement, dualCoefficients, normal]
  ring

theorem dualElement_one (w : B) (c : Fin 3 → A) :
    dualElement w c 1 = w + algebraMap A B (c 2) := by
  simp [dualElement, dualCoefficients, normal, add_comm]

theorem dualElement_two (w : B) (c : Fin 3 → A) :
    dualElement w c 2 = 1 := by
  simp [dualElement, dualCoefficients, normal]

variable (b : Basis (Fin 3) A B) (w : B)
    (hw : ∀ j, b j = w^j.val)
    (c : Fin 3 → A) (hc : w^3 = -normal w c)

include hw hc

/-- Multiplying by the j-th explicit dual element extracts the j-th original
coefficient. This uses the actual cubic reduction already proved in
top_mul_normal; no pairing or nondegeneracy hypothesis is assumed. -/
theorem top_mul_dual_normal (a : Fin 3 → A) (j : Fin 3) :
    top b (normal w a * dualElement w c j) = a j := by
  rw [dualElement, top_mul_normal b w hw c hc]
  fin_cases j <;> simp [dualCoefficients] <;> ring

/-- The coordinate-extraction formula holds for every element of the algebra. -/
theorem top_mul_dual (x : B) (j : Fin 3) :
    top b (x * dualElement w c j) = b.repr x j := by
  have h := top_mul_dual_normal b w hw c hc (fun i => b.repr x i) j
  simpa only [normal_repr b w hw] using h

/-- All nine entries of the multiplication/trace pairing matrix are the
Kronecker delta. -/
theorem basis_mul_dual (i j : Fin 3) :
    top b (b i * dualElement w c j) = if i = j then 1 else 0 := by
  rw [top_mul_dual b w hw c hc]
  simp [Basis.repr_self, Finsupp.single_apply, eq_comm]

/-- The explicit pairing separates arbitrary elements. -/
theorem eq_of_dual_pairings_eq {x y : B}
    (h : ∀ j, top b (x * dualElement w c j) =
      top b (y * dualElement w c j)) : x = y := by
  apply b.repr.injective
  ext j
  rw [← top_mul_dual b w hw c hc x j, ← top_mul_dual b w hw c hc y j]
  exact h j

/-- Reconstruction from the three multiplication/trace coefficients. -/
theorem reconstruct (x : B) :
    (∑ j : Fin 3, top b (x * dualElement w c j) • b j) = x := by
  simp_rw [top_mul_dual b w hw c hc]
  exact b.sum_repr x

end CycleQ2MonicCubicTraceDualBasis

namespace CycleQ2TorusCubicTrace

open Module
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (vertexCoefficient)

variable {R : Type} [CommRing R] [Nontrivial R]
    (φ : CoeffRing →+* R) (i : Fin 4) (h : IsUnit (φ vertexCoefficient))
    (S : Finset (Fin 3))

/-- These are elements of the original localized chart cubic, using its
actual lower coefficients rather than Fermat coefficients. -/
def traceDual (j : Fin 3) : Cubic φ i h S :=
  CycleQ2MonicCubicTraceDualBasis.dualElement
    (root φ i h S) (coefficients φ i h S) j

/-- The existing native top coefficient extracts any prescribed power-basis
coordinate after multiplication by the corresponding explicit dual. -/
theorem topCoefficient_mul_traceDual (z : Cubic φ i h S) (j : Fin 3) :
    topCoefficient φ i h S (z * traceDual φ i h S j) =
      (powerBasis φ i h S).repr z j := by
  exact CycleQ2MonicCubicTraceDualBasis.top_mul_dual
    (powerBasis φ i h S) (root φ i h S) (powerBasis_apply φ i h S)
    (coefficients φ i h S) (root_relation φ i h S) z j

theorem powerBasis_mul_traceDual (j k : Fin 3) :
    topCoefficient φ i h S
        (powerBasis φ i h S j * traceDual φ i h S k) =
      if j = k then 1 else 0 := by
  exact CycleQ2MonicCubicTraceDualBasis.basis_mul_dual
    (powerBasis φ i h S) (root φ i h S) (powerBasis_apply φ i h S)
    (coefficients φ i h S) (root_relation φ i h S) j k

end CycleQ2TorusCubicTrace

#print axioms CycleQ2TorusCubicTrace.topCoefficient_mul_traceDual
#print axioms CycleQ2TorusCubicTrace.powerBasis_mul_traceDual
#print axioms CycleQ2MonicCubicTraceDualBasis.reconstruct

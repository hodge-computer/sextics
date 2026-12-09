import Proposal.MonicCubicTraceDualBasis

/-!
# Perfect multiplication pairing on the actual localized monic cubic

SOURCE-ONLY: not yet elaborated or kernel checked.

The inverse is explicit. No separability, discriminant inverse, or generic
nondegeneracy premise is used. The final declaration applies to the original
localized torus cubic and the existing coefficient functional.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2MonicCubicTraceDualBasis

open Module CycleQ2CubicCoefficientTrace

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- Multiplication followed by the genuine top power-basis coefficient. -/
def multiplicationPairing (b : Basis (Fin 3) A B) : B →ₗ[A] Module.Dual A B where
  toFun x :=
    { toFun := fun y => top b (x * y)
      map_add' := by
        intro y z
        rw [mul_add, map_add]
      map_smul' := by
        intro a y
        rw [mul_smul_comm, map_smul] }
  map_add' := by
    intro x y
    ext z
    change top b ((x + y) * z) = top b (x * z) + top b (y * z)
    rw [add_mul, map_add]
  map_smul' := by
    intro a x
    ext y
    change top b ((a • x) * y) = a • top b (x * y)
    rw [smul_mul_assoc, map_smul]

/-- Explicit inverse candidate: evaluate on the original basis, then combine
the three trace-dual elements with those coefficients. -/
def recoverFunctional (b : Basis (Fin 3) A B) (w : B) (c : Fin 3 → A)
    (l : Module.Dual A B) : B :=
  ∑ j : Fin 3, l (b j) • dualElement w c j

variable (b : Basis (Fin 3) A B) (w : B)
    (hw : ∀ j, b j = w^j.val)
    (c : Fin 3 → A) (hc : w^3 = -normal w c)

include hw hc

theorem multiplicationPairing_injective :
    Function.Injective (multiplicationPairing b) := by
  intro x y h
  apply eq_of_dual_pairings_eq b w hw c hc
  intro j
  exact congrArg (fun l : Module.Dual A B => l (dualElement w c j)) h

theorem multiplicationPairing_recover (l : Module.Dual A B) :
    multiplicationPairing b (recoverFunctional b w c l) = l := by
  apply b.ext
  intro i
  change top b ((∑ j : Fin 3, l (b j) • dualElement w c j) * b i) = l (b i)
  rw [Finset.sum_mul, map_sum]
  have term (j : Fin 3) :
      top b ((l (b j) • dualElement w c j) * b i) =
        l (b j) * (if i = j then 1 else 0) := by
    rw [smul_mul_assoc, map_smul,
      mul_comm (dualElement w c j) (b i), basis_mul_dual b w hw c hc]
    rfl
  simp_rw [term]
  simp

theorem recover_multiplicationPairing (x : B) :
    recoverFunctional b w c (multiplicationPairing b x) = x := by
  apply multiplicationPairing_injective b w hw c hc
  exact multiplicationPairing_recover b w hw c hc (multiplicationPairing b x)

/-- The actual cubic is self-dual for the coefficient-of-w² multiplication
pairing, with the displayed inverse rather than a chosen abstract inverse. -/
def multiplicationPairingEquiv : B ≃ₗ[A] Module.Dual A B where
  toFun := multiplicationPairing b
  invFun := recoverFunctional b w c
  left_inv := recover_multiplicationPairing b w hw c hc
  right_inv := multiplicationPairing_recover b w hw c hc
  map_add' := (multiplicationPairing b).map_add
  map_smul' := (multiplicationPairing b).map_smul

@[simp] theorem multiplicationPairingEquiv_apply (x y : B) :
    multiplicationPairingEquiv b w hw c hc x y = top b (x * y) := rfl

@[simp] theorem multiplicationPairingEquiv_symm_apply (l : Module.Dual A B) :
    (multiplicationPairingEquiv b w hw c hc).symm l =
      ∑ j : Fin 3, l (b j) • dualElement w c j := rfl

end CycleQ2MonicCubicTraceDualBasis

namespace CycleQ2TorusCubicTrace

open Module
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (vertexCoefficient)

variable {R : Type} [CommRing R] [Nontrivial R]
    (φ : CoeffRing →+* R) (i : Fin 4) (h : IsUnit (φ vertexCoefficient))
    (S : Finset (Fin 3))

/-- Perfect pairing on the original localized cubic and its original
coefficient algebra. Every structural hypothesis is discharged by the
existing actual power basis and root relation. -/
def nativeMultiplicationPairingEquiv :
    Cubic φ i h S ≃ₗ[Coefficients (R := R) S]
      Module.Dual (Coefficients (R := R) S) (Cubic φ i h S) :=
  CycleQ2MonicCubicTraceDualBasis.multiplicationPairingEquiv
    (powerBasis φ i h S) (root φ i h S) (powerBasis_apply φ i h S)
    (coefficients φ i h S) (root_relation φ i h S)

@[simp] theorem nativeMultiplicationPairingEquiv_apply
    (x y : Cubic φ i h S) :
    nativeMultiplicationPairingEquiv φ i h S x y =
      topCoefficient φ i h S (x * y) := rfl

@[simp] theorem nativeMultiplicationPairingEquiv_symm_apply
    (l : Module.Dual (Coefficients (R := R) S) (Cubic φ i h S)) :
    (nativeMultiplicationPairingEquiv φ i h S).symm l =
      ∑ j : Fin 3, l (powerBasis φ i h S j) • traceDual φ i h S j := rfl

end CycleQ2TorusCubicTrace

#print axioms CycleQ2TorusCubicTrace.nativeMultiplicationPairingEquiv

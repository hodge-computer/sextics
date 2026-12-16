import HodgeComputer.Constructions.DoubleOctic.LocalCalculus
import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
import Mathlib.RingTheory.Derivation.Lie

/-!
# Projecting after localization

A linear projection on polynomial coefficients extends to denominators
from the smaller ring. It intertwines derivations that agree before
localization, including a derivative it sends to zero.
Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Transfer

open DoubleOctic.LocalCalculus
noncomputable section

variable {P A T F : Type*} [CommRing P] [CommRing A] [CommRing T] [CommRing F]
  (M : Submonoid P)

section
variable [Algebra P T] [IsLocalization M T]

/-- Commuting derivations still commute after localization. -/
theorem commute (D d : Derivation ℤ P P) (h : Function.Commute D d) :
    Function.Commute (extend M T D) (extend M T d) := by
  let a := extend M T D
  let b := extend M T d
  have hz (x : P) : ⁅a, b⁆ (algebraMap P T x) = 0 := by
    rw [Derivation.commutator_apply]
    unfold a b
    rw [extend_map, extend_map, extend_map, extend_map, h x, sub_self]
  intro y
  have h₁ : (0 : Derivation ℤ T T) ((RingHom.id T) y) =
      (RingHom.id T) (⁅a, b⁆ y) :=
    intertwine M (RingHom.id T) _ _ (fun x => (hz x).symm) y
  have he : ⁅a, b⁆ y = 0 := h₁.symm
  exact sub_eq_zero.mp ((Derivation.commutator_apply y).symm.trans he)

end

section

variable [Algebra P A] [Algebra P F] [IsLocalization M F]
  [Algebra P T] [Algebra A T] [IsScalarTower P A T]
  [IsLocalization (Algebra.algebraMapSubmonoid A M) T]

/-- The extension of a base-linear projection. -/
def transfer (T F : Type*) [CommRing T] [CommRing F]
    [Algebra P F] [IsLocalization M F] [Algebra P T] [Algebra A T] [IsScalarTower P A T]
    [IsLocalization (Algebra.algebraMapSubmonoid A M) T] (m : A →ₗ[P] P) : T →ₗ[P] F := by
  have := IsLocalizedModule.restrictScalars M (Algebra.linearMap A T)
  exact IsLocalizedModule.map M ((Algebra.linearMap A T).restrictScalars P)
    (Algebra.linearMap P F) m

theorem transfer_apply (m : A →ₗ[P] P) (x : A) :
    transfer M T F m (algebraMap A T x) = algebraMap P F (m x) := by
  have := IsLocalizedModule.restrictScalars M (Algebra.linearMap A T)
  exact IsLocalizedModule.map_apply M ((Algebra.linearMap A T).restrictScalars P)
    (Algebra.linearMap P F) m x

theorem transfer_mul (m : A →ₗ[P] P) (p : P) (y : T) :
    transfer M T F m (algebraMap A T (algebraMap P A p) * y) =
      algebraMap P F p * transfer M T F m y := by
  rw [← IsScalarTower.algebraMap_apply, ← Algebra.smul_def, ← Algebra.smul_def, map_smul]

/-- Apply the product rule to a cleared denominator. -/
theorem transfer_derivative (m : A →ₗ[P] P) (D : Derivation ℤ A A)
    (d : Derivation ℤ P P)
    (hd : ∀ p, D (algebraMap P A p) = algebraMap P A (d p))
    (hm : ∀ a, m (D a) = d (m a)) (y : T) :
    transfer M T F m (extend (Algebra.algebraMapSubmonoid A M) T D y) =
      extend M F d (transfer M T F m y) := by
  let N := Algebra.algebraMapSubmonoid A M
  obtain ⟨⟨a, ⟨_, p, hp, rfl⟩⟩, hy⟩ := IsLocalization.surj N y
  change y * algebraMap A T (algebraMap P A p) = algebraMap A T a at hy
  rw [mul_comm] at hy
  have eq := congrArg (transfer M T F m) hy
  rw [transfer_mul, transfer_apply] at eq
  have h₁ := congrArg (transfer M T F m) (congrArg (extend N T D) hy)
  rw [Derivation.leibniz, extend_map, extend_map, hd, smul_eq_mul, smul_eq_mul,
    mul_comm y, map_add, transfer_mul, transfer_mul, transfer_apply, hm] at h₁
  have h₂ := congrArg (extend M F d) eq
  rw [Derivation.leibniz, extend_map, extend_map, smul_eq_mul, smul_eq_mul,
    mul_comm (transfer M T F m y)] at h₂
  exact (IsLocalization.map_units F (⟨p, hp⟩ : M)).mul_right_inj.mp
    (add_right_cancel (h₁.trans h₂.symm))

theorem transfer_vertical (m : A →ₗ[P] P) (D : Derivation ℤ A A)
    (hd : ∀ p, D (algebraMap P A p) = 0)
    (hm : ∀ a, m (D a) = 0) (y : T) :
    transfer M T F m (extend (Algebra.algebraMapSubmonoid A M) T D y) = 0 := by
  rw [transfer_derivative M m D 0 (fun p => by rw [hd]; simp) hm]
  exact (intertwine M (RingHom.id F) 0 (extend M F 0)
    (fun p => by rw [RingHom.id_apply, extend_map]; simp) _)

end
end
end DoubleOctic.Transfer

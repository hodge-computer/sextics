import HodgeComputer.Constructions.CechDeRham.Core
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Cohomology commutes with order-three invariants

Development-compiled with pinned Lean 4.36.0 and independently replayed
with leanchecker. This module alone does not close the certificate.

The inverse is induced by the literal Reynolds operator `(1 + tau + tau²) / 3`.
In particular, fixed cohomology classes acquire fixed cocycle representatives,
and a fixed boundary acquires a fixed primitive. No finite-dimensionality
assumption is needed for this result.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2OrderThreeFixedCohomology

open HodgeComputer.CechDeRham

universe u v
variable {K : Type u} [Field K]

section Linear
variable {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

def average (a : V →ₗ[K] V) : V →ₗ[K] V :=
  (3 : K)⁻¹ • (LinearMap.id + a + a.comp a)

@[simp] theorem average_apply (a : V →ₗ[K] V) (x : V) :
    average a x = (3 : K)⁻¹ • (x + a x + a (a x)) := rfl

theorem average_fixed (a : V →ₗ[K] V) (ha : ∀ x, a (a (a x)) = x) (x : V) :
    a (average a x) = average a x := by
  simp only [average_apply, map_smul, map_add, ha]
  congr 1
  abel

theorem average_eq_self [CharZero K] (a : V →ₗ[K] V) {x : V} (hx : a x = x) :
    average a x = x := by
  rw [average_apply, hx, hx]
  have h3 : (3 : K) ≠ 0 := by norm_num
  have hs : x + x + x = (3 : K) • x := by
    rw [show (3 : K) = 1 + 1 + 1 by ring, add_smul, add_smul, one_smul]
  rw [hs, smul_smul, inv_mul_cancel₀ h3, one_smul]

theorem average_natural (a : V →ₗ[K] V) (b : W →ₗ[K] W) (f : V →ₗ[K] W)
    (hf : ∀ x, f (a x) = b (f x)) (x : V) :
    f (average a x) = average b (f x) := by
  simp only [average_apply, map_smul, map_add, hf]

end Linear

variable (C : KComplex.{u,v} K) (τ : KChainMap C C)

abbrev Fixed (n : ℤ) := LinearMap.ker (τ.f n - LinearMap.id)

theorem fixed_eq (n : ℤ) (x : Fixed C τ n) : τ.f n x.val = x.val :=
  sub_eq_zero.mp x.property

def fixedComplex : KComplex.{u,v} K where
  obj := fun n => Fixed C τ n
  d n :=
    { toFun := fun x => ⟨C.d n x.val, by
        change τ.f (n + 1) (C.d n x.val) - C.d n x.val = 0
        rw [← τ.comm_apply, fixed_eq C τ n x, sub_self]⟩
      map_add' := by intros; apply Subtype.ext; exact map_add _ _ _
      map_smul' := by intros; apply Subtype.ext; exact map_smul _ _ _ }
  d_comp_d n := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact C.d_d n x.val

def inclusion : KChainMap (fixedComplex C τ) C where
  f n := (Fixed C τ n).subtype
  comm _ := LinearMap.ext fun _ => rfl

theorem action_inclusion : τ.comp (inclusion C τ) = inclusion C τ := by
  apply KChainMap.ext
  intro n
  apply LinearMap.ext
  intro x
  exact fixed_eq C τ n x

variable (hτ : ∀ n (x : C.obj n), τ.f n (τ.f n (τ.f n x)) = x)

def averaging : KChainMap C (fixedComplex C τ) where
  f n := (average (τ.f n)).codRestrict (Fixed C τ n) (fun x => by
    change τ.f n (average (τ.f n) x) - average (τ.f n) x = 0
    exact sub_eq_zero.mpr (average_fixed (τ.f n) (hτ n) x))
  comm n := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact average_natural (τ.f n) (τ.f (n + 1)) (C.d n) (τ.comm_apply n) x

theorem averaging_inclusion [CharZero K] :
    (averaging C τ hτ).comp (inclusion C τ) = KChainMap.id (fixedComplex C τ) := by
  apply KChainMap.ext
  intro n
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact average_eq_self (τ.f n) (fixed_eq C τ n x)

theorem averaging_inclusion_H [CharZero K] (n : ℤ) (x : (fixedComplex C τ).H n) :
    (averaging C τ hτ).mapH n ((inclusion C τ).mapH n x) = x := by
  have h := congrArg (fun f : KChainMap (fixedComplex C τ) (fixedComplex C τ) =>
    f.mapH n) (averaging_inclusion C τ hτ)
  rw [KChainMap.mapH_comp, KChainMap.mapH_id] at h
  exact LinearMap.congr_fun h x

theorem inclusion_averaging_H (n : ℤ) (x : C.H n) :
    (inclusion C τ).mapH n ((averaging C τ hτ).mapH n x) =
      average (τ.mapH n) x := by
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    have hz1 : C.d n (τ.f n z.val) = 0 := by
      rw [τ.comm_apply, LinearMap.mem_ker.mp z.property, map_zero]
    have hz2 : C.d n (τ.f n (τ.f n z.val)) = 0 := by
      rw [τ.comm_apply, hz1, map_zero]
    change (C.boundariesInCycles n).mkQ ⟨average (τ.f n) z.val, _⟩ =
      (3 : K)⁻¹ • ((C.boundariesInCycles n).mkQ z +
        (C.boundariesInCycles n).mkQ ⟨τ.f n z.val, hz1⟩ +
        (C.boundariesInCycles n).mkQ ⟨τ.f n (τ.f n z.val), hz2⟩)
    rw [← map_add, ← map_add, ← map_smul]
    rfl

include hτ in
theorem inclusion_H_injective [CharZero K] (n : ℤ) : Function.Injective ((inclusion C τ).mapH n) :=
  Function.LeftInverse.injective (averaging_inclusion_H C τ hτ n)

abbrev FixedH (n : ℤ) := LinearMap.ker (τ.mapH n - LinearMap.id)

def fixedCohomologyMap (n : ℤ) : (fixedComplex C τ).H n →ₗ[K] FixedH C τ n :=
  ((inclusion C τ).mapH n).codRestrict (FixedH C τ n) (fun x => by
    have h := congrArg (fun f : KChainMap (fixedComplex C τ) C => f.mapH n)
      (action_inclusion C τ)
    rw [KChainMap.mapH_comp] at h
    change τ.mapH n ((inclusion C τ).mapH n x) - (inclusion C τ).mapH n x = 0
    exact sub_eq_zero.mpr (LinearMap.congr_fun h x))

include hτ in
theorem fixedCohomologyMap_bijective [CharZero K] (n : ℤ) :
    Function.Bijective (fixedCohomologyMap C τ n) := by
  constructor
  · intro x y h
    apply inclusion_H_injective C τ hτ n
    exact congrArg Subtype.val h
  · intro y
    refine ⟨(averaging C τ hτ).mapH n y.val, ?_⟩
    apply Subtype.ext
    change (inclusion C τ).mapH n ((averaging C τ hτ).mapH n y.val) = y.val
    rw [inclusion_averaging_H]
    exact average_eq_self (τ.mapH n) (sub_eq_zero.mp y.property)

/-- The usual fixed part of the original cohomology is the cohomology of the
literal fixed subcomplex. This supplies the finite-invariants step needed by
the diagonal dimension bound without any finite-dimensionality premise. -/
def fixedCohomologyEquiv [CharZero K] (n : ℤ) : (fixedComplex C τ).H n ≃ₗ[K] FixedH C τ n :=
  LinearEquiv.ofBijective (fixedCohomologyMap C τ n)
    (fixedCohomologyMap_bijective C τ hτ n)

@[simp] theorem fixedCohomologyEquiv_apply [CharZero K] (n : ℤ) (x : (fixedComplex C τ).H n) :
    (fixedCohomologyEquiv C τ hτ n x).val = (inclusion C τ).mapH n x := rfl

theorem fixedCohomologyEquiv_symm_apply [CharZero K] (n : ℤ) (x : FixedH C τ n) :
    (fixedCohomologyEquiv C τ hτ n).symm x = (averaging C τ hτ).mapH n x.val := by
  apply (fixedCohomologyEquiv C τ hτ n).injective
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  change x.val = (inclusion C τ).mapH n ((averaging C τ hτ).mapH n x.val)
  rw [inclusion_averaging_H]
  exact (average_eq_self (τ.mapH n) (x := x.val) (sub_eq_zero.mp x.property)).symm

end CycleQ2OrderThreeFixedCohomology

#print axioms CycleQ2OrderThreeFixedCohomology.fixedCohomologyEquiv

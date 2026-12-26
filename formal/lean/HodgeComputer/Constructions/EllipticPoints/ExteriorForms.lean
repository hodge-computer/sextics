import HodgeComputer.Constructions.EllipticPoints.Interior
import HodgeComputer.Constructions.EllipticPoints.Volume
import Mathlib.Analysis.Complex.Basic

/-!
# Horizontal forms in exterior powers of Kähler differentials

For an ordered tuple x the first contraction is Euler's Ω. Further
contractions give actual elements of the appropriate exterior powers.
-/

noncomputable section
namespace EllipticPoints.Interior
open HodgeComputer.CechDeRham

abbrev E (A : Type) [CommRing A] [Algebra ℂ A] := DeRhamAlg ℂ A

variable {A B I : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

def dx : Derivation ℂ A (E A) :=
  (ExteriorAlgebra.ι A).compDer (KaehlerDifferential.D ℂ A)

theorem dx_eq (a : A) : dx a = ExteriorAlgebra.ι A (KaehlerDifferential.D ℂ A a) := rfl

theorem dx_anticomm (a b : A) : dx a * dx b = -(dx b * dx a) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)

theorem dx_sq (a : A) : dx a * dx a = 0 := ExteriorAlgebra.ι_sq_zero _

theorem exterior_dx (x : I → A) : Exterior (dx ∘ x) :=
  ⟨fun _ => dx_sq _, fun _ _ => dx_anticomm _ _⟩

theorem map_dx (φ : A →ₐ[ℂ] B) (a : A) :
    deRhamAlgMap φ (dx a) = dx (φ a) := by
  rw [dx_eq, deRhamAlgMap_ι, kaehlerMap_D, dx_eq]

theorem map_smul_E (φ : A →ₐ[ℂ] B) (a : A) (w : E A) :
    deRhamAlgMap φ (a • w) = φ a • deRhamAlgMap φ w := by
  rw [Algebra.smul_def, map_mul, deRhamAlgMap_algebraMap, Algebra.smul_def]

variable (x a b c : I → A)

theorem map_w₀ (φ : A →ₐ[ℂ] B) (l : List I) :
    deRhamAlgMap φ (w₀ (dx ∘ x) l) = w₀ (dx ∘ (φ ∘ x)) l := by
  induction l with
  | nil => exact map_one _
  | cons i l ih => simp only [w₀, map_mul, Function.comp_apply, map_dx, ih]

theorem map_w₁ (φ : A →ₐ[ℂ] B) (l : List I) :
    deRhamAlgMap φ (w₁ (dx ∘ x) a l) = w₁ (dx ∘ (φ ∘ x)) (φ ∘ a) l := by
  induction l with
  | nil => exact map_zero _
  | cons i l ih => simp only [w₁, map_mul, map_sub, map_smul_E, Function.comp_apply, map_dx, map_w₀, ih]

theorem map_w₂ (φ : A →ₐ[ℂ] B) (l : List I) :
    deRhamAlgMap φ (w₂ (dx ∘ x) a b l) = w₂ (dx ∘ (φ ∘ x)) (φ ∘ a) (φ ∘ b) l := by
  induction l with
  | nil => exact map_zero _
  | cons i l ih =>
    simp only [w₂, map_mul, map_add, map_sub, map_smul_E, Function.comp_apply, map_dx, map_w₁, ih]

theorem map_w₃ (φ : A →ₐ[ℂ] B) (l : List I) :
    deRhamAlgMap φ (w₃ (dx ∘ x) a b c l) =
      w₃ (dx ∘ (φ ∘ x)) (φ ∘ a) (φ ∘ b) (φ ∘ c) l := by
  induction l with
  | nil => exact map_zero _
  | cons i l ih =>
    simp only [w₃, map_mul, map_add, map_sub, map_smul_E, Function.comp_apply, map_dx, map_w₂, ih]

abbrev power (A : Type) [CommRing A] [Algebra ℂ A] (p : ℕ) := ⋀[A]^p Ω[A⁄ℂ]

theorem dx_mem (a : A) : dx a ∈ power A 1 := by simp [dx_eq, power]

theorem mem₀ (l : List I) : w₀ (dx ∘ x) l ∈ power A l.length := by
  induction l with
  | nil => exact SetLike.one_mem_graded (power A)
  | cons i l ih =>
    rw [List.length_cons, add_comm]
    exact SetLike.GradedMul.mul_mem (dx_mem (x i)) ih

theorem mem₁ (l : List I) : w₁ (dx ∘ x) a l ∈ power A (l.length - 1) := by
  induction l with
  | nil => exact Submodule.zero_mem _
  | cons i l ih =>
    rw [List.length_cons, Nat.add_sub_cancel, w₁]
    refine Submodule.sub_mem _ (Submodule.smul_mem _ _ (mem₀ x l)) ?_
    cases l with
    | nil => rw [w₁, mul_zero]; exact Submodule.zero_mem _
    | cons j l =>
      rw [List.length_cons, add_comm]
      exact SetLike.GradedMul.mul_mem (dx_mem (x i)) ih

theorem mem₂ (l : List I) : w₂ (dx ∘ x) a b l ∈ power A (l.length - 2) := by
  induction l with
  | nil => exact Submodule.zero_mem _
  | cons i l ih =>
    rw [List.length_cons, Nat.succ_sub_succ_eq_sub, w₂]
    refine Submodule.add_mem _ (Submodule.sub_mem _
      (Submodule.smul_mem _ _ (mem₁ x b l)) (Submodule.smul_mem _ _ (mem₁ x a l))) ?_
    by_cases h : l.length < 2
    · match l with
      | [] | [_] => simp [w₂,w₁]
      | _ :: _ :: _ => simp at h
    · rw [show l.length - 1 = 1 + (l.length - 2) by omega]
      exact SetLike.GradedMul.mul_mem (dx_mem (x i)) ih

theorem mem₃ (l : List I) : w₃ (dx ∘ x) a b c l ∈ power A (l.length - 3) := by
  induction l with
  | nil => exact Submodule.zero_mem _
  | cons i l ih =>
    rw [List.length_cons, Nat.succ_sub_succ_eq_sub, w₃]
    refine Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _
      (Submodule.smul_mem _ _ (mem₂ x b c l)) (Submodule.smul_mem _ _ (mem₂ x a c l)))
      (Submodule.smul_mem _ _ (mem₂ x a b l))) ?_
    by_cases h : l.length < 3
    · match l with
      | [] | [_] | [_,_] => simp [w₃,w₂,w₁]
      | _ :: _ :: _ :: _ => simp only [List.length_cons] at h; omega
    · rw [show l.length - 2 = 1 + (l.length - 3) by omega]
      exact SetLike.GradedMul.mul_mem (dx_mem (x i)) ih

end EllipticPoints.Interior

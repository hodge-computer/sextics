import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Descent of the actual coefficients of a finite tensor expansion

A finite expansion in linearly independent vectors has coefficients in a
specified subspace whenever its tensor belongs to the scalar extension of
that subspace. This is useful for reading Laurent coefficients after a
regular finite trace. Applying it to the actual pencil still requires the
original tensor embeddings and independence of the specified monomials.

Prepared with OpenAI ChatGPT assistance.
-/

set_option autoImplicit false

noncomputable section
namespace CycleQ2TensorCoefficientDescent

open scoped TensorProduct
open TensorProduct

universe u v w
variable {k : Type u} [Field k]
  {V : Type v} [AddCommGroup V] [Module k V]
  {W : Type w} [AddCommGroup W] [Module k W]

def extract (f : W →ₗ[k] k) : V ⊗[k] W →ₗ[k] V :=
  (TensorProduct.rid k V).toLinearMap.comp (TensorProduct.map LinearMap.id f)

@[simp] theorem extract_tmul (f : W →ₗ[k] k) (v : V) (w : W) :
    extract f (v ⊗ₜ[k] w) = f w • v := rfl

theorem extract_mem (U : Submodule k V) (f : W →ₗ[k] k)
    (x : U ⊗[k] W) :
    extract f (TensorProduct.map U.subtype (LinearMap.id : W →ₗ[k] W) x) ∈ U := by
  induction x using TensorProduct.inductionOn with
  | tmul u w =>
    change f w • u.val ∈ U
    exact U.smul_mem _ u.property
  | add x y hx hy =>
    rw [map_add, map_add]
    exact U.add_mem hx hy

/-- The coordinate functionals are constructed from the independence of
the actual finite family, with no spanning or basis assumption. -/
theorem exists_coordinates {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → W) (hw : LinearIndependent k w) :
    ∃ f : ι → W →ₗ[k] k, ∀ i j, f i (w j) = if j = i then 1 else 0 := by
  classical
  let a := Fintype.linearCombination k w
  obtain ⟨b, hb⟩ := a.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hw.fintypeLinearCombination_injective)
  refine ⟨fun i => (LinearMap.proj i).comp b, ?_⟩
  intro i j
  have h := congrArg (fun g : (ι → k) →ₗ[k] (ι → k) => g (Pi.single j 1) i) hb
  simpa only [LinearMap.comp_apply, a, Fintype.linearCombination_apply_single,
    one_smul, LinearMap.id_apply, LinearMap.proj_apply, Pi.single_apply, eq_comm] using h

/-- Tensor extension cannot conceal coefficients outside the original
subspace when the displayed second factors are independent. -/
theorem coefficients_mem {ι : Type*} [Fintype ι]
    (U : Submodule k V) (w : ι → W) (hw : LinearIndependent k w) (v : ι → V)
    (hx : (∑ i, v i ⊗ₜ[k] w i) ∈
      LinearMap.range (TensorProduct.map U.subtype (LinearMap.id : W →ₗ[k] W))) :
    ∀ i, v i ∈ U := by
  classical
  obtain ⟨f, hf⟩ := exists_coordinates w hw
  obtain ⟨x, hx⟩ := hx
  intro i
  have h := extract_mem U (f i) x
  rw [hx, map_sum] at h
  simpa only [extract_tmul, hf, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h

end CycleQ2TensorCoefficientDescent
end

#print axioms CycleQ2TensorCoefficientDescent.coefficients_mem

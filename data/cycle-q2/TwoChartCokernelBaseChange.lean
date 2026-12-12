import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.Tactic

/-!
# Arbitrary scalar base change of the actual two-chart cokernel

Development-compiled and independently kernel-replayed with Lean 4.36.0
against the pinned proposal environment. This module alone does not
establish the geometric bindings or protected proposal acceptance.

The two-chart boundary is the difference of the original restriction maps.
Its cokernel commutes with arbitrary scalar base change; flatness of the
new scalar ring is not needed. Geometrically the coefficient object on a
special fiber must be the restriction of the original coherent sheaf.
For a coefficient-relative two-form sheaf, it must not be replaced by
the specialized curve's native two-form sheaf.
-/

noncomputable section

namespace CycleQ2TwoChartCokernelBaseChange

open scoped TensorProduct

variable {B : Type*} [CommRing B]
variable {M N P : Type*} [AddCommGroup M] [Module B M]
  [AddCommGroup N] [Module B N] [AddCommGroup P] [Module B P]

/-- The original two-open Čech boundary, with its minus sign. -/
def boundary (f : M →ₗ[B] P) (g : N →ₗ[B] P) : M × N →ₗ[B] P :=
  f.coprod (-g)

@[simp] theorem boundary_apply (f : M →ₗ[B] P) (g : N →ₗ[B] P)
    (x : M) (y : N) : boundary f g (x,y) = f x - g y := by
  simp [boundary, sub_eq_add_neg]

/-- The sign fixes the boundary map but leaves the boundary submodule
equal to the sum of the images of the two actual restrictions. -/
theorem range_boundary (f : M →ₗ[B] P) (g : N →ₗ[B] P) :
    LinearMap.range (boundary f g) = LinearMap.range f ⊔ LinearMap.range g := by
  ext z
  constructor
  · rintro ⟨⟨x,y⟩,rfl⟩
    rw [boundary_apply]
    exact Submodule.sub_mem _
      (Submodule.mem_sup_left ⟨x,rfl⟩)
      (Submodule.mem_sup_right ⟨y,rfl⟩)
  · intro hz
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨x,rfl⟩ := ha
    obtain ⟨y,rfl⟩ := hb
    exact ⟨(x,-y), by simp⟩

abbrev Cokernel (f : M →ₗ[B] P) (g : N →ₗ[B] P) :=
  P ⧸ LinearMap.range (boundary f g)

variable (S : Type*) [CommRing S] [Algebra B S]

private theorem range_baseChange (f : M →ₗ[B] P) :
    LinearMap.range (f.baseChange S) =
      LinearMap.range ((LinearMap.range f).subtype.baseChange S) := by
  have hf : f = (LinearMap.range f).subtype.comp f.rangeRestrict := rfl
  nth_rewrite 1 [hf]
  rw [LinearMap.baseChange_comp]
  apply LinearMap.range_comp_of_range_eq_top
  exact LinearMap.range_eq_top.mpr
    (LinearMap.baseChange_surjective S f.surjective_rangeRestrict)

/-- Tensoring the cokernel of a specified linear map preserves that
cokernel, as an equivalence linear over the new scalar ring. -/
def cokernelBaseChangeEquiv (f : M →ₗ[B] P) :
    S ⊗[B] (P ⧸ LinearMap.range f) ≃ₗ[S]
      (S ⊗[B] P) ⧸ LinearMap.range (f.baseChange S) := by
  let e := TensorProduct.AlgebraTensorModule.tensorQuotientEquiv
    (R := B) S B S (LinearMap.range f)
  refine e.trans (Submodule.quotEquivOfEq _ _ ?_)
  have heq : TensorProduct.AlgebraTensorModule.lTensor S S
      ((LinearMap.range f).subtype.restrictScalars B) =
        (LinearMap.range f).subtype.baseChange S := by
    ext s
    rfl
  rw [heq]
  exact (range_baseChange S f).symm

/-- The equivalence retains the original representative on a pure tensor. -/
@[simp] theorem cokernelBaseChangeEquiv_tmul (f : M →ₗ[B] P)
    (s : S) (x : P) :
    cokernelBaseChangeEquiv S f
        (s ⊗ₜ[B] (LinearMap.range f).mkQ x) =
      (LinearMap.range (f.baseChange S)).mkQ (s ⊗ₜ[B] x) := by
  simp only [cokernelBaseChangeEquiv, LinearEquiv.trans_apply,
    Submodule.mkQ_apply,
    TensorProduct.AlgebraTensorModule.tensorQuotientEquiv_apply_tmul,
    Submodule.quotEquivOfEq_mk]

/-- Applied to the actual signed two-chart boundary. Identification of
the affine coefficient modules after geometric base change is separate. -/
def twoChartBaseChangeEquiv (f : M →ₗ[B] P) (g : N →ₗ[B] P) :
    S ⊗[B] Cokernel f g ≃ₗ[S]
      (S ⊗[B] P) ⧸ LinearMap.range ((boundary f g).baseChange S) :=
  cokernelBaseChangeEquiv S (boundary f g)

end CycleQ2TwoChartCokernelBaseChange

#print axioms CycleQ2TwoChartCokernelBaseChange.range_boundary
#print axioms CycleQ2TwoChartCokernelBaseChange.twoChartBaseChangeEquiv

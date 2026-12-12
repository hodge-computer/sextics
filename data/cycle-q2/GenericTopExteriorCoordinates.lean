import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Exact pure-foundation extraction from the pinned aa6b96f proposal.
The original public names, statements, definitions and proof bodies are retained.
Only enclosing context and import placement are narrowed. See the extraction
manifest and exact source patches under recovery/pure-foundation-extraction.
Prepared with OpenAI ChatGPT assistance. -/

set_option autoImplicit false
noncomputable section

namespace CycleQ2ResidueWedgeLinear

open Module

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

theorem topWedge_eq_det_smul {n : ℕ} (b : Basis (Fin n) R M) (v : Fin n → M) :
    exteriorPower.ιMulti R n v =
      (b.toMatrix v).det • exteriorPower.ιMulti R n b := by
  have he : exteriorPower.ιMulti R n =
      b.det.smulRight (exteriorPower.ιMulti R n b) := by
    apply Basis.ext_alternating b
    intro i hi
    let σ : Equiv.Perm (Fin n) :=
      Equiv.ofBijective i (Finite.injective_iff_bijective.mp hi)
    change exteriorPower.ιMulti R n (b ∘ σ) =
      (b.det.smulRight (exteriorPower.ιMulti R n b)) (b ∘ σ)
    simp [AlternatingMap.map_perm, Basis.det_self]
  simpa only [AlternatingMap.smulRight_apply, Basis.det_apply] using
    DFunLike.congr_fun he v

end CycleQ2ResidueWedgeLinear

namespace CycleQ2ExteriorTopBaseChange

open Module CycleQ2ResidueWedgeLinear
open scoped TensorProduct

variable {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] {n : ℕ}

def topCoordinate (b : Basis (Fin n) R M) : (⋀[R]^n M) →ₗ[R] R :=
  exteriorPower.alternatingMapLinearEquiv b.det

@[simp] theorem topCoordinate_wedge (b : Basis (Fin n) R M) (v : Fin n → M) :
    topCoordinate b (exteriorPower.ιMulti R n v) = (b.toMatrix v).det := by
  simp only [topCoordinate, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    Basis.det_apply]

@[simp] theorem topCoordinate_basis (b : Basis (Fin n) R M) :
    topCoordinate b (exteriorPower.ιMulti R n b) = 1 := by
  simp only [topCoordinate, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    Basis.det_self]

theorem topCoordinate_smul_wedge (b : Basis (Fin n) R M) (w : ⋀[R]^n M) :
    topCoordinate b w • exteriorPower.ιMulti R n b = w := by
  have he : (topCoordinate b).smulRight (exteriorPower.ιMulti R n b) =
      LinearMap.id := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change topCoordinate b (exteriorPower.ιMulti R n v) •
      exteriorPower.ιMulti R n b = exteriorPower.ιMulti R n v
    rw [topCoordinate_wedge]
    exact (topWedge_eq_det_smul b v).symm
  exact LinearMap.congr_fun he w

def topCoordinateEquiv (b : Basis (Fin n) R M) : (⋀[R]^n M) ≃ₗ[R] R :=
  { topCoordinate b with
    invFun := fun a => a • exteriorPower.ιMulti R n b
    left_inv := topCoordinate_smul_wedge b
    right_inv := by
      intro a
      change topCoordinate b (a • exteriorPower.ιMulti R n b) = a
      rw [map_smul, topCoordinate_basis, smul_eq_mul, mul_one] }

def topBaseChange (b : Basis (Fin n) R M) :
    (⋀[R]^n M) →ₛₗ[algebraMap R S] (⋀[S]^n (S ⊗[R] M)) where
  toFun w := algebraMap R S (topCoordinate b w) •
    exteriorPower.ιMulti S n (b.baseChange S)
  map_add' x y := by simp only [map_add, add_smul]
  map_smul' a x := by
    simp only [map_smul, smul_eq_mul, map_mul, mul_smul]

theorem baseChange_matrix (b : Basis (Fin n) R M) (v : Fin n → M) :
    (b.baseChange S).toMatrix (fun j => (1 : S) ⊗ₜ[R] v j) =
      (b.toMatrix v).map (algebraMap R S) := by
  ext i j
  simp [Basis.toMatrix_apply, Basis.baseChange_repr_tmul, Algebra.smul_def]

/-- The map sends every actual wedge to the wedge of the actual tensor images. -/
@[simp] theorem topBaseChange_wedge (b : Basis (Fin n) R M) (v : Fin n → M) :
    topBaseChange (S := S) b (exteriorPower.ιMulti R n v) =
      exteriorPower.ιMulti S n (fun j => (1 : S) ⊗ₜ[R] v j) := by
  change algebraMap R S (topCoordinate b (exteriorPower.ιMulti R n v)) •
    exteriorPower.ιMulti S n (b.baseChange S) = _
  rw [topCoordinate_wedge, topWedge_eq_det_smul (b.baseChange S)
    (fun j => (1 : S) ⊗ₜ[R] v j), baseChange_matrix]
  change algebraMap R S ((b.toMatrix v).det) • _ =
    ((algebraMap R S).mapMatrix (b.toMatrix v)).det • _
  rw [← RingHom.map_det]

@[simp] theorem topBaseChange_coordinate (b : Basis (Fin n) R M) (w : ⋀[R]^n M) :
    topCoordinate (b.baseChange S) (topBaseChange (S := S) b w) =
      algebraMap R S (topCoordinate b w) := by
  change topCoordinate (b.baseChange S)
    (algebraMap R S (topCoordinate b w) • exteriorPower.ιMulti S n (b.baseChange S)) = _
  rw [map_smul, topCoordinate_basis, smul_eq_mul, mul_one]

/-- The construction uses no choice of a preferred top-form coordinate. -/
theorem topBaseChange_independent (b c : Basis (Fin n) R M) :
    topBaseChange (S := S) b = topBaseChange (S := S) c := by
  ext w
  conv_lhs => rw [← topCoordinate_smul_wedge b w]
  conv_rhs => rw [← topCoordinate_smul_wedge b w]
  rw [map_smulₛₗ, map_smulₛₗ, topBaseChange_wedge, topBaseChange_wedge]

end CycleQ2ExteriorTopBaseChange
end

#print axioms CycleQ2ExteriorTopBaseChange.topCoordinateEquiv
#print axioms CycleQ2ExteriorTopBaseChange.topBaseChange_wedge

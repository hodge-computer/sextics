import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra

/-!
# Base change on the two affine charts of the projective line

Over a coefficient algebra `D` the two restrictions to the intersection
are obtained by sending the affine coordinates to `T` and to `T⁻¹`.
The tensor product equivalences take both restriction maps over the
base to those over `D`.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section

open scoped Polynomial LaurentPolynomial TensorProduct

namespace HodgeComputer.CechDeRham.LaurentTensor

variable (k D : Type*) [CommRing k] [CommRing D] [Algebra k D]

/-- Base change of the polynomial affine chart. -/
def poly : D ⊗[k] k[X] ≃ₐ[k] D[X] := (polyEquivTensor k D).symm

/-- Base change of the intersection. -/
def laurent : D ⊗[k] k[T;T⁻¹] ≃ₐ[k] D[T;T⁻¹] :=
  (AddMonoidAlgebra.scalarTensorEquiv k D (M := ℤ)).restrictScalars k

/-- Restriction from the chart containing zero. -/
def zero : D[X] →ₐ[k] D[T;T⁻¹] := Polynomial.toLaurentAlg.restrictScalars k

/-- Restriction from the chart containing infinity. -/
def infty : D[X] →ₐ[k] D[T;T⁻¹] :=
  (LaurentPolynomial.invert.toAlgHom.comp Polynomial.toLaurentAlg).restrictScalars k

@[simp] theorem zero_apply (p : D[X]) : zero k D p = Polynomial.toLaurent p := rfl

@[simp] theorem infty_apply (p : D[X]) :
    infty k D p = LaurentPolynomial.invert (Polynomial.toLaurent p) := rfl

/-- The evaluation description of the overlap map used for Laurent residues. -/
theorem infty_eq_aeval :
    infty k D =
      (Polynomial.aeval (LaurentPolynomial.T (-1) : D[T;T⁻¹])).restrictScalars k := by
  have h : LaurentPolynomial.invert.toAlgHom.comp (Polynomial.toLaurentAlg (R := D)) =
      Polynomial.aeval (LaurentPolynomial.T (-1) : D[T;T⁻¹]) := by
    apply Polynomial.algHom_ext
    simp
  exact congrArg (AlgHom.restrictScalars k) h

/-- The zero chart includes in the Laurent ring by localization at its coordinate. -/
theorem zero_localization :
    letI : Algebra D[X] D[T;T⁻¹] := (zero k D).toRingHom.toAlgebra
    IsLocalization.Away (Polynomial.X : D[X]) D[T;T⁻¹] :=
  inferInstanceAs (IsLocalization.Away (Polynomial.X : D[X]) D[T;T⁻¹])

/-- Inversion transports the localization to the chart at infinity. -/
theorem infty_localization :
    letI : Algebra D[X] D[T;T⁻¹] := (infty k D).toRingHom.toAlgebra
    IsLocalization.Away (Polynomial.X : D[X]) D[T;T⁻¹] :=
  (IsLocalization.isLocalization_iff_of_ringEquiv (Submonoid.powers (Polynomial.X : D[X]))
    (LaurentPolynomial.invert (R := D)).toRingEquiv).mp inferInstance

@[simp] theorem poly_tmul (d : D) (p : k[X]) :
    poly k D (d ⊗ₜ[k] p) = d • p.map (algebraMap k D) := rfl

@[simp] theorem laurent_tmul (d : D) (p : k[T;T⁻¹]) :
    laurent k D (d ⊗ₜ[k] p) = d • AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k D) p :=
  AddMonoidAlgebra.scalarTensorEquiv_tmul d p

@[simp] theorem poly_tmul_one (d : D) :
    poly k D (d ⊗ₜ[k] 1) = Polynomial.C d := by
  rw [poly_tmul, Polynomial.smul_eq_C_mul, Polynomial.map_one, mul_one]

@[simp] theorem poly_one_tmul_X :
    poly k D (1 ⊗ₜ[k] Polynomial.X) = Polynomial.X := by
  rw [poly_tmul, Polynomial.map_X, one_smul]

@[simp] theorem laurent_tmul_one (d : D) :
    laurent k D (d ⊗ₜ[k] 1) = LaurentPolynomial.C d := by
  rw [laurent_tmul, map_one, Algebra.smul_def, mul_one, LaurentPolynomial.C_eq_algebraMap]

@[simp] theorem laurent_one_tmul_T (n : ℤ) :
    laurent k D (1 ⊗ₜ[k] LaurentPolynomial.T n) = LaurentPolynomial.T n := by
  rw [laurent_tmul, one_smul]
  change AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId k D) (.single n 1) = .single n 1
  rw [AddMonoidAlgebra.mapAlgHom_single, map_one]

@[simp] theorem poly_symm_C (d : D) : (poly k D).symm (Polynomial.C d) = d ⊗ₜ[k] 1 :=
  (poly k D).symm_apply_eq.mpr (poly_tmul_one k D d).symm

@[simp] theorem poly_symm_X : (poly k D).symm Polynomial.X = 1 ⊗ₜ[k] Polynomial.X :=
  (poly k D).symm_apply_eq.mpr (poly_one_tmul_X k D).symm

@[simp] theorem laurent_symm_C (d : D) :
    (laurent k D).symm (LaurentPolynomial.C d) = d ⊗ₜ[k] 1 :=
  (laurent k D).symm_apply_eq.mpr (laurent_tmul_one k D d).symm

@[simp] theorem laurent_symm_T (n : ℤ) :
    (laurent k D).symm (LaurentPolynomial.T n) = 1 ⊗ₜ[k] LaurentPolynomial.T n :=
  (laurent k D).symm_apply_eq.mpr (laurent_one_tmul_T k D n).symm

private theorem laurent_map (f : k[X] →ₐ[k] k[T;T⁻¹]) (g : D[X] →ₐ[k] D[T;T⁻¹])
    (n : ℤ) (hf : f Polynomial.X = LaurentPolynomial.T n)
    (hg : g Polynomial.X = LaurentPolynomial.T n)
    (hC : ∀ d : D, g (Polynomial.C d) = LaurentPolynomial.C d) :
    (laurent k D).toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id k D) f) =
      g.comp (poly k D).toAlgHom := by
  apply Algebra.TensorProduct.ext
  · apply AlgHom.ext
    intro d
    change laurent k D (Algebra.TensorProduct.map (AlgHom.id k D) f (d ⊗ₜ[k] 1)) =
      g (poly k D (d ⊗ₜ[k] 1))
    rw [Algebra.TensorProduct.map_tmul, map_one, laurent_tmul_one, poly_tmul_one, hC]
    rfl
  · apply Polynomial.algHom_ext
    change laurent k D (Algebra.TensorProduct.map (AlgHom.id k D) f (1 ⊗ₜ[k] Polynomial.X)) =
      g (poly k D (1 ⊗ₜ[k] Polynomial.X))
    rw [Algebra.TensorProduct.map_tmul, map_one, hf, laurent_one_tmul_T, poly_one_tmul_X, hg]

/-- The square of restriction maps from the zero chart commutes over `k`. -/
theorem laurent_map_zero :
    (laurent k D).toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id k D) (zero k k)) =
      (zero k D).comp (poly k D).toAlgHom :=
  laurent_map k D _ _ 1 Polynomial.toLaurent_X Polynomial.toLaurent_X Polynomial.toLaurent_C

/-- The square for the chart at infinity uses the inverse Laurent coordinate. -/
theorem laurent_map_infty :
    (laurent k D).toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id k D) (infty k k)) =
      (infty k D).comp (poly k D).toAlgHom :=
  laurent_map k D _ _ (-1) (by simp) (by simp) (by simp)

variable {k D} {D' : Type*} [CommRing D'] [Algebra k D'] (f : D →ₐ[k] D')

/-- Changing the coefficient algebra commutes with the polynomial identification. -/
theorem poly_natural :
    (poly k D').toAlgHom.comp (Algebra.TensorProduct.map f (AlgHom.id k k[X])) =
      (Polynomial.mapAlgHom f).comp (poly k D).toAlgHom := by
  apply Algebra.TensorProduct.ext
  · apply AlgHom.ext
    intro d
    change poly k D' (Algebra.TensorProduct.map f (AlgHom.id k k[X]) (d ⊗ₜ[k] 1)) =
      Polynomial.mapAlgHom f (poly k D (d ⊗ₜ[k] 1))
    rw [Algebra.TensorProduct.map_tmul, map_one, poly_tmul_one, poly_tmul_one,
      Polynomial.coe_mapAlgHom, Polynomial.map_C]
    rfl
  · apply Polynomial.algHom_ext
    change poly k D' (Algebra.TensorProduct.map f (AlgHom.id k k[X]) (1 ⊗ₜ[k] Polynomial.X)) =
      Polynomial.mapAlgHom f (poly k D (1 ⊗ₜ[k] Polynomial.X))
    rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply, poly_one_tmul_X,
      poly_one_tmul_X, Polynomial.coe_mapAlgHom, Polynomial.map_X]

/-- Changing the coefficient algebra commutes with the Laurent identification. -/
theorem laurent_natural :
    (laurent k D').toAlgHom.comp (Algebra.TensorProduct.map f (AlgHom.id k k[T;T⁻¹])) =
      (AddMonoidAlgebra.mapAlgHom ℤ f).comp (laurent k D).toAlgHom := by
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul d p =>
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [TensorProduct.tmul_add, map_add, map_add, hp, hq]
    | C_mul_T n a =>
      rw [← LaurentPolynomial.single_eq_C_mul_T]
      simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        AlgEquiv.coe_toAlgHom, laurent_tmul,
        AddMonoidAlgebra.mapAlgHom_single, AddMonoidAlgebra.smul_single', map_mul]
      exact congrArg (fun c => AddMonoidAlgebra.single n (f d * c)) (f.commutes a).symm

end HodgeComputer.CechDeRham.LaurentTensor

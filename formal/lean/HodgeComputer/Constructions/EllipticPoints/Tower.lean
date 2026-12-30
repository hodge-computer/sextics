import HodgeComputer.Constructions.EllipticPoints.Extension
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Changing the parameter field in a differential function field

The parameters may be embedded in the same overfield as the curve coordinate.
The parameter derivatives retain their prescribed values after this extension.
-/

noncomputable section
namespace EllipticPoints

variable {k K Ω : Type} [Field k] [Field K] [Field Ω]

/-- Choose an embedding of the algebraic closure of the parameters in the
algebraically closed overfield, compatible with the original inclusion. -/
theorem closure_tower (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] :
    ∃ _ : Algebra (AlgebraicClosure k) Ω, IsScalarTower k (AlgebraicClosure k) Ω := by
  let φ : AlgebraicClosure k →ₐ[k] Ω := IsAlgClosed.lift
  let := φ.toRingHom.toAlgebra
  exact ⟨this, IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm⟩

section Tower
variable [Algebra k K] [Algebra k Ω] [Algebra K Ω] [IsScalarTower k K Ω]

/-- Enlarging the coefficient field of k(t) to K preserves algebraicity of
the ambient field over the rational function field. -/
theorem tower_algebraic (t : Ω) (ht : Algebra.IsAlgebraic (IntermediateField.adjoin k {t}) Ω) :
    Algebra.IsAlgebraic (IntermediateField.adjoin K {t}) Ω := by
  let A := IntermediateField.adjoin k {t}
  let B := (IntermediateField.adjoin K {t}).restrictScalars k
  have h : A ≤ B := IntermediateField.adjoin_simple_le_iff.mpr
    (IntermediateField.mem_adjoin_simple_self K t)
  exact ⟨fun x => IsAlgebraic.tower_top_of_subalgebra_le
    (show A.toSubalgebra ≤ B.toSubalgebra from h) (ht.isAlgebraic x)⟩

variable [CharZero k] [CharZero K] [CharZero Ω] [Algebra.IsAlgebraic k K]

/-- The extension of a derivative to the ambient field agrees on all
algebraic parameters with its extension to the parameter field. -/
theorem tower_compatible (d : Derivation ℚ k k) (D : Derivation ℚ K K)
    (B : Derivation ℚ Ω Ω) (hD : ∀ x, D (algebraMap k K x) = algebraMap k K (d x))
    (hB : ∀ x, B (algebraMap k Ω x) = algebraMap k Ω (d x)) (x : K) :
    B (algebraMap K Ω x) = algebraMap K Ω (D x) := by
  let : Differential k := ⟨d.restrictScalars ℤ⟩
  let : Differential K := ⟨D.restrictScalars ℤ⟩
  let : Differential Ω := ⟨B.restrictScalars ℤ⟩
  let : DifferentialAlgebra k K := ⟨hD⟩
  let : DifferentialAlgebra k Ω := ⟨hB⟩
  let φ := IsScalarTower.toAlgHom k K Ω
  exact (Differential.algHom_deriv φ φ.injective x
    (minpoly.irreducible (Algebra.IsAlgebraic.isAlgebraic x).isIntegral).separable).symm

end Tower

/-- A coordinate with unit derivative cannot be algebraic over a subfield
of constants in characteristic zero. -/
theorem transcendental_of_deriv [CharZero K] [CharZero Ω] [Algebra K Ω]
    (dt : Derivation ℚ Ω Ω) (hk : ∀ x : K, dt (algebraMap K Ω x) = 0)
    (t : Ω) (ht : dt t = 1) : Transcendental K t := by
  intro halg
  let F := IntermediateField.adjoin K {t}
  have : FiniteDimensional K F := IntermediateField.adjoin.finiteDimensional halg.isIntegral
  have h : dt t = 0 := (tower_compatible (0 : Derivation ℚ K K) (0 : Derivation ℚ F F)
    dt (fun a => by simp) (fun a => by simp [hk]) (IntermediateField.AdjoinSimple.gen K t)).trans
    (map_zero (algebraMap F Ω))
  exact one_ne_zero (ht.symm.trans h)

end EllipticPoints

import Mathlib.FieldTheory.Differential.Basic
import Mathlib.FieldTheory.NormalizedTrace
import Mathlib.RingTheory.Trace.Basic
import HodgeComputer.Constructions.ResidueCalculus.Piola

/-!
Generic algebra for a prospective rational-curve construction for holdout.
This file proves trace compatibility only; it does not assert a certificate
or the existence of a curve family. Prepared with OpenAI ChatGPT assistance
for a contribution through GitHub account fqlx.
-/

noncomputable section

namespace ResidueCalculus

open Differential
open scoped BigOperators

variable {K L : Type*} [Field K] [Field L] [CharZero K]
variable [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- Trace commutes with compatible derivations on a finite Galois extension. -/
theorem trace_derivation
    (D : Derivation ℤ K K) (E : Derivation ℤ L L)
    (compatible : ∀ x, E (algebraMap K L x) = algebraMap K L (D x))
    (x : L) :
    Algebra.trace K L (E x) = D (Algebra.trace K L x) := by
  let : Differential K := ⟨D⟩
  let : Differential L := ⟨E⟩
  let : DifferentialAlgebra K L := ⟨compatible⟩
  apply (algebraMap K L).injective
  calc
    algebraMap K L (Algebra.trace K L (E x)) =
        ∑ σ : L ≃ₐ[K] L, σ (E x) := trace_eq_sum_automorphisms _
    _ = ∑ σ : L ≃ₐ[K] L, E (σ x) := by
      apply Finset.sum_congr rfl
      intro σ _
      exact Differential.algEquiv_deriv' σ x
    _ = E (∑ σ : L ≃ₐ[K] L, σ x) := (map_sum E _ _).symm
    _ = E (algebraMap K L (Algebra.trace K L x)) := by
      rw [trace_eq_sum_automorphisms]
    _ = algebraMap K L (D (Algebra.trace K L x)) := compatible _

/-- Normalizing trace preserves compatibility because the extension degree is constant. -/
theorem normalizedTrace_derivation
    (D : Derivation ℤ K K) (E : Derivation ℤ L L)
    (compatible : ∀ x, E (algebraMap K L x) = algebraMap K L (D x))
    (x : L) :
    Algebra.normalizedTrace K L (E x) = D (Algebra.normalizedTrace K L x) := by
  rw [Algebra.normalizedTrace_eq_of_finiteDimensional_apply,
      Algebra.normalizedTrace_eq_of_finiteDimensional_apply]
  simp only [smul_eq_mul]
  rw [D.leibniz]
  have hconstant : D ((Module.finrank K L : K)⁻¹) = 0 := by
    rw [D.leibniz_inv, D.map_natCast, smul_zero]
  simp only [smul_eq_mul, hconstant, mul_zero, add_zero]
  exact congrArg (fun y => (Module.finrank K L : K)⁻¹ * y)
    (trace_derivation D E compatible x)

omit [FiniteDimensional K L] in
theorem normalizedTrace_mul_algebraMap (x : L) (c : K) :
    Algebra.normalizedTrace K L (x * algebraMap K L c) =
      Algebra.normalizedTrace K L x * c := by
  calc
    Algebra.normalizedTrace K L (x * algebraMap K L c) =
        Algebra.normalizedTrace K L (c • x) := by
      simp only [Algebra.smul_def, mul_comm]
    _ = c • Algebra.normalizedTrace K L x := map_smul _ _ _
    _ = Algebra.normalizedTrace K L x * c := mul_comm _ _

/-- Normalized trace descends an inhomogeneous first-order equation, including
the weighted divergence associated to a rational volume form. -/
theorem normalizedTrace_firstOrder
    {ι : Type*} [Fintype ι]
    (D : ι → Derivation ℤ K K) (E : ι → Derivation ℤ L L)
    (compatible : ∀ i x, E i (algebraMap K L x) = algebraMap K L (D i x))
    (coefficient : ι → K) (source : K) (v : ι → L)
    (equation : ∑ i, (E i (v i) + v i * algebraMap K L (coefficient i)) =
      algebraMap K L source) :
    ∑ i, (D i (Algebra.normalizedTrace K L (v i)) +
      Algebra.normalizedTrace K L (v i) * coefficient i) = source := by
  calc
    _ = ∑ i, Algebra.normalizedTrace K L
        (E i (v i) + v i * algebraMap K L (coefficient i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [map_add, normalizedTrace_mul_algebraMap,
        normalizedTrace_derivation (D i) (E i) (compatible i)]
    _ = Algebra.normalizedTrace K L
        (∑ i, (E i (v i) + v i * algebraMap K L (coefficient i))) :=
      (map_sum _ _ _).symm
    _ = source := by
      rw [equation, Algebra.normalizedTrace_algebraMap_apply_eq_self]

/-- Normalized trace descends a strict source equation and zero divergence.

No rational-curve existence, denominator legality, homogeneity, or target
binding is assumed or concluded here. Those are separate construction data.
-/
theorem normalizedTrace_strict_field
    {ι : Type*} [Fintype ι]
    (D : ι → Derivation ℤ K K) (E : ι → Derivation ℤ L L)
    (compatible : ∀ i x, E i (algebraMap K L x) = algebraMap K L (D i x))
    (gradient : ι → K) (source : K) (v : ι → L)
    (normal : ∑ i, v i * algebraMap K L (gradient i) = algebraMap K L source)
    (divergence : ∑ i, E i (v i) = 0) :
    (∑ i, Algebra.normalizedTrace K L (v i) * gradient i = source) ∧
    (∑ i, D i (Algebra.normalizedTrace K L (v i)) = 0) := by
  constructor
  · have h := congrArg (Algebra.normalizedTrace K L) normal
    simpa only [map_sum, normalizedTrace_mul_algebraMap,
      Algebra.normalizedTrace_algebraMap_apply_eq_self] using h
  · calc
      _ = ∑ i, Algebra.normalizedTrace K L (E i (v i)) := by
        apply Finset.sum_congr rfl
        intro i _
        exact (normalizedTrace_derivation (D i) (E i) (compatible i) (v i)).symm
      _ = Algebra.normalizedTrace K L (∑ i, E i (v i)) := (map_sum _ _ _).symm
      _ = 0 := by rw [divergence, map_zero]

end ResidueCalculus

end

/-!
Removing the Galois hypothesis from differential trace descent by passing to
a finite normal closure. This is generic algebra for the holdout construction,
not an assertion of `HasCertificate`. Prepared with OpenAI ChatGPT assistance
for a contribution through GitHub account fqlx.
-/

noncomputable section

namespace ResidueCalculus

open Differential
open scoped BigOperators

variable {K L : Type*} [Field K] [Field L] [CharZero K]
variable [Algebra K L] [FiniteDimensional K L]

/-- The normalized trace of any finite extension in characteristic zero
commutes with compatible derivations. A finite normal closure is used only
inside the proof. -/
theorem finiteNormalizedTrace_derivation
    (D : Derivation ℤ K K) (E : Derivation ℤ L L)
    (compatible : ∀ x, E (algebraMap K L x) = algebraMap K L (D x))
    (x : L) :
    Algebra.normalizedTrace K L (E x) = D (Algebra.normalizedTrace K L x) := by
  let : Differential K := ⟨D⟩
  let : Differential L := ⟨E⟩
  let : DifferentialAlgebra K L := ⟨compatible⟩
  let N := IntermediateField.normalClosure K L (AlgebraicClosure L)
  let : Differential N := Differential.differentialFiniteDimensional K N
  let : DifferentialAlgebra K N := Differential.differentialAlgebraFiniteDimensional
  let φ : L →ₐ[K] N :=
    (normalClosure.algHomEquiv K L (AlgebraicClosure L)).symm
      (IsScalarTower.toAlgHom K L (AlgebraicClosure L))
  have hφ (y : L) : φ (E y) = Differential.deriv (φ y) :=
    Differential.algHom_deriv' φ φ.injective y
  have hN (y : K) : Differential.deriv (algebraMap K N y) =
      algebraMap K N (D y) := deriv_algebraMap y
  calc
    Algebra.normalizedTrace K L (E x) =
        Algebra.normalizedTrace K N (φ (E x)) :=
      (Algebra.normalizedTrace_map K N φ (E x)).symm
    _ = Algebra.normalizedTrace K N (Differential.deriv (φ x)) := by rw [hφ]
    _ = D (Algebra.normalizedTrace K N (φ x)) :=
      normalizedTrace_derivation D Differential.deriv hN (φ x)
    _ = D (Algebra.normalizedTrace K L x) := by rw [Algebra.normalizedTrace_map]

private theorem finiteNormalizedTrace_mul_algebraMap (x : L) (c : K) :
    Algebra.normalizedTrace K L (x * algebraMap K L c) =
      Algebra.normalizedTrace K L x * c := by
  calc
    Algebra.normalizedTrace K L (x * algebraMap K L c) =
        Algebra.normalizedTrace K L (c • x) := by
      simp only [Algebra.smul_def, mul_comm]
    _ = c • Algebra.normalizedTrace K L x := map_smul _ _ _
    _ = Algebra.normalizedTrace K L x * c := mul_comm _ _

/-- A first-order weighted divergence equation descends through any finite
extension in characteristic zero. The field quotient produced from the étale
incidence algebra can therefore be used without assuming it is Galois. -/
theorem finiteNormalizedTrace_firstOrder
    {ι : Type*} [Fintype ι]
    (D : ι → Derivation ℤ K K) (E : ι → Derivation ℤ L L)
    (compatible : ∀ i x, E i (algebraMap K L x) = algebraMap K L (D i x))
    (coefficient : ι → K) (source : K) (v : ι → L)
    (equation : ∑ i, (E i (v i) + v i * algebraMap K L (coefficient i)) =
      algebraMap K L source) :
    ∑ i, (D i (Algebra.normalizedTrace K L (v i)) +
      Algebra.normalizedTrace K L (v i) * coefficient i) = source := by
  calc
    _ = ∑ i, Algebra.normalizedTrace K L
        (E i (v i) + v i * algebraMap K L (coefficient i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [map_add, finiteNormalizedTrace_mul_algebraMap,
        finiteNormalizedTrace_derivation (D i) (E i) (compatible i)]
    _ = Algebra.normalizedTrace K L
        (∑ i, (E i (v i) + v i * algebraMap K L (coefficient i))) :=
      (map_sum _ _ _).symm
    _ = source := by
      rw [equation, Algebra.normalizedTrace_algebraMap_apply_eq_self]

end ResidueCalculus

end

/-!
Normalized trace descends a solved residue equation from a finite extension.
The logarithmic correction in residue divergence is retained explicitly.
-/

noncomputable section

namespace ResidueCalculus

open scoped BigOperators

section FirstOrder

variable {K ι : Type*} [Field K] [Fintype ι]

theorem residueDivergence_firstOrder
    (D : ι → Derivation ℤ K K) (g : K) (w : ι → K) :
    residueDivergence D g w =
      ∑ i, (D i (w i) + w i * (-(D i g)/g)) := by
  simp only [residueDivergence, fieldDivergence, div_eq_mul_inv,
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

end FirstOrder

section FiniteTrace

variable {K L ι : Type*} [Field K] [CharZero K] [Field L]
variable [Algebra K L] [FiniteDimensional K L] [Fintype ι]

theorem finiteNormalizedTrace_residue_solution
    (D : ι → Derivation ℤ K K) (E : ι → Derivation ℤ L L)
    (compatible : ∀ i x, E i (algebraMap K L x) = algebraMap K L (D i x))
    (g r : K) (w : ι → L)
    (equation : residueDivergence E (algebraMap K L g) w = algebraMap K L r) :
    residueDivergence D g (fun i => Algebra.normalizedTrace K L (w i)) = r := by
  rw [residueDivergence_firstOrder] at equation ⊢
  apply finiteNormalizedTrace_firstOrder D E compatible
    (fun i => -(D i g)/g) r w
  simpa only [map_div₀, map_neg, compatible] using equation

theorem residue_solution_descends_finite
    (D : ι → Derivation ℤ K K) (E : ι → Derivation ℤ L L)
    (compatible : ∀ i x, E i (algebraMap K L x) = algebraMap K L (D i x))
    (g r : K)
    (h : ∃ w : ι → L, residueDivergence E (algebraMap K L g) w = algebraMap K L r) :
    ∃ w : ι → K, residueDivergence D g w = r := by
  obtain ⟨w,hw⟩ := h
  exact ⟨fun i => Algebra.normalizedTrace K L (w i),
    finiteNormalizedTrace_residue_solution D E compatible g r w hw⟩

end FiniteTrace

section DeckTrace

variable {K L : Type*} [Field K] [Field L] [CharZero K]
variable [Algebra K L] [FiniteDimensional K L]

/-- A nontrivial eigencharacter of any base-preserving self-embedding has
zero normalized trace. -/
theorem normalizedTrace_eigen_zero (σ : L →ₐ[K] L) (c : K) (hc : c ≠ 1)
    (x : L) (eigen : σ x = algebraMap K L c * x) :
    Algebra.normalizedTrace K L x = 0 := by
  have hσ := Algebra.normalizedTrace_map K L σ x
  have hlinear : Algebra.normalizedTrace K L (algebraMap K L c * x) =
      c * Algebra.normalizedTrace K L x := by
    calc
      _ = Algebra.normalizedTrace K L (c • x) := by rw [Algebra.smul_def]
      _ = c • Algebra.normalizedTrace K L x := map_smul _ _ _
      _ = c * Algebra.normalizedTrace K L x := rfl
  rw [eigen, hlinear] at hσ
  have hzero : (c - 1) * Algebra.normalizedTrace K L x = 0 := by
    linear_combination hσ
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hc)

/-- A deck homomorphism scaling T by a scalar with nontrivial fourth power
kills T^(-4) under normalized trace. No exact extension-rank hypothesis is
needed beyond finiteness. -/
theorem normalizedTrace_inv_fourth_zero
    (σ : L →ₐ[K] L) (zeta : K) (hzeta : zeta^4 ≠ 1)
    (T : L) (scale : σ T = algebraMap K L zeta * T) :
    Algebra.normalizedTrace K L ((T^4)⁻¹) = 0 := by
  apply normalizedTrace_eigen_zero σ ((zeta^4)⁻¹)
  · intro h
    apply hzeta
    have hi := congrArg (fun x : K => x⁻¹) h
    simpa only [inv_inv, inv_one] using hi
  · simp only [map_inv₀, map_pow, scale, mul_pow, mul_inv_rev]
    ring

/-- The original source and its distinguished normal derivative both have
this form. The nontrivial deck term disappears exactly. -/
theorem normalizedTrace_deck_correction
    (σ : L →ₐ[K] L) (zeta : K) (hzeta : zeta^4 ≠ 1)
    (T : L) (scale : σ T = algebraMap K L zeta * T) (A c : K) :
    Algebra.normalizedTrace K L
      (algebraMap K L A * (1 - algebraMap K L c * (T^4)⁻¹)) = A := by
  have hT := normalizedTrace_inv_fourth_zero σ zeta hzeta T scale
  have hlin : Algebra.normalizedTrace K L
      (algebraMap K L A * algebraMap K L c * (T^4)⁻¹) = 0 := by
    have heq : algebraMap K L A * algebraMap K L c * (T^4)⁻¹ =
        (A * c) • (T^4)⁻¹ := by
      simp only [Algebra.smul_def, map_mul]
    rw [heq, map_smul, hT, smul_zero]
  rw [mul_sub, mul_one, ← mul_assoc, map_sub, Algebra.normalizedTrace_algebraMap_apply_eq_self,
    hlin, sub_zero]

/-- A deck homomorphism scaling `T` by a scalar whose `n`-th power is nontrivial
kills `T^(-n)` under normalized trace. -/
theorem normalizedTrace_inv_pow_zero
    (σ : L →ₐ[K] L) (zeta : K) (n : ℕ) (hzeta : zeta ^ n ≠ 1)
    (T : L) (scale : σ T = algebraMap K L zeta * T) :
    Algebra.normalizedTrace K L ((T ^ n)⁻¹) = 0 := by
  apply normalizedTrace_eigen_zero σ ((zeta ^ n)⁻¹)
  · intro h
    apply hzeta
    have hi := congrArg (fun x : K => x⁻¹) h
    simpa only [inv_inv, inv_one] using hi
  · simp only [map_inv₀, map_pow, scale, mul_pow, mul_inv_rev]
    ring

/-- The same deck homomorphism kills the positive power `T^n`. -/
theorem normalizedTrace_pow_zero
    (σ : L →ₐ[K] L) (zeta : K) (n : ℕ) (hzeta : zeta ^ n ≠ 1)
    (T : L) (scale : σ T = algebraMap K L zeta * T) :
    Algebra.normalizedTrace K L (T ^ n) = 0 := by
  apply normalizedTrace_eigen_zero σ (zeta ^ n) hzeta
  simp only [map_pow, scale, mul_pow]

/-- A source of the form `r - c * E` with trace-free `E` has normalized trace `r`. -/
theorem normalizedTrace_deck_difference
    (E : L) (hE : Algebra.normalizedTrace K L E = 0) (r c : K) :
    Algebra.normalizedTrace K L (algebraMap K L r - algebraMap K L c * E) = r := by
  have hlin : Algebra.normalizedTrace K L (algebraMap K L c * E) = 0 := by
    have heq : algebraMap K L c * E = c • E := by
      simp only [Algebra.smul_def]
    rw [heq, map_smul, hE, smul_zero]
  rw [map_sub, Algebra.normalizedTrace_algebraMap_apply_eq_self, hlin, sub_zero]

end DeckTrace

end ResidueCalculus

end

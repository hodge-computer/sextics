import HodgeComputer.Constructions.DoubleOctic.Fiber
import HodgeComputer.Constructions.DoubleOctic.Directions

/-!
# Coefficientwise linear projection

Linear functionals on the coefficient field detect membership in a spatial
ideal after extension of scalars. They intertwine spatial derivatives and
can remove a coefficient derivative. Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Projection

open Module MvPolynomial DoubleOctic.Fiber DoubleOctic.Directions
noncomputable section

variable {K L σ : Type*} [Field K] [Field L] [Algebra K L]

/-- Apply a functional to every coefficient. -/
def project (m : L →ₗ[K] K) : MvPolynomial σ L →ₗ[K] MvPolynomial σ K :=
  (basisMonomials σ K).repr.symm.toLinearMap.comp
    ((Finsupp.mapRange.linearMap m).comp
      ((basisMonomials σ L).repr.toLinearMap.restrictScalars K))

@[simp] theorem project_coeff (m : L →ₗ[K] K) (p : MvPolynomial σ L) (a : σ →₀ ℕ) :
    (project m p).coeff a = m (p.coeff a) := rfl

@[simp] theorem project_monomial (m : L →ₗ[K] K) (a : σ →₀ ℕ) (c : L) :
    project m (monomial a c) = monomial a (m c) := by
  classical
  ext b
  by_cases h : a = b <;> simp [coeff_monomial, h]

theorem project_mul (m : L →ₗ[K] K) (p : MvPolynomial σ K) (q : MvPolynomial σ L) :
    project m (MvPolynomial.map (algebraMap K L) p * q) = p * project m q := by
  classical
  ext a
  simp only [project_coeff, coeff_mul, map_sum, coeff_map, ← Algebra.smul_def, map_smul,
    smul_eq_mul]

theorem project_partial (m : L →ₗ[K] K) (i : σ) (p : MvPolynomial σ L) :
    project m (partialD L i p) = partialD K i (project m p) := by
  ext a
  change m ((pderiv i p).coeff a) = (pderiv i (project m p)).coeff a
  rw [coeff_pderiv, coeff_pderiv, project_coeff, mul_comm, mul_comm (m _)]
  have h : (a i : L) + 1 = algebraMap K L ((a i : K) + 1) := by simp
  rw [h, ← Algebra.smul_def, map_smul, smul_eq_mul]

theorem vertical_monomial (d : Derivation ℤ L L) (a : σ →₀ ℕ) (c : L) :
    vertical d (monomial a c) = monomial a (d c) := by
  have h : vertical d (monomial a (1 : L)) = 0 := by
    have hm := vertical_map_zero (K := ℤ) d (fun n => d.map_algebraMap n) (monomial a 1)
    rwa [map_monomial, map_one] at hm
  rw [show monomial a c = C c * monomial a 1 by rw [C_mul_monomial, mul_one],
    Derivation.leibniz, vertical_C, h, smul_zero, zero_add, smul_eq_mul, mul_comm,
    C_mul_monomial, mul_one]

theorem project_vertical (d : Derivation ℤ L L) (m : L →ₗ[K] K) (hm : ∀ x, m (d x) = 0)
    (p : MvPolynomial σ L) : project m (vertical d p) = 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial a c => rw [vertical_monomial, project_monomial, hm, map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]

/-- The two operations on coefficients commute. -/
theorem project_coord (m : L →ₗ[K] K) (ℓ : MvPolynomial σ K →ₗ[K] K)
    (p : MvPolynomial σ L) : ℓ (project m p) = m (coord L ℓ p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial a c =>
    have h : monomial a (m c) = m c • monomial a 1 := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [project_monomial, h, map_smul, coord_monomial, mul_comm c, ← Algebra.smul_def,
      map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]

/-- Only finitely many coordinates of the field basis occur, even for
an infinite extension. -/
theorem reconstruct {ι : Type*} (b : Basis ι K L) (p : MvPolynomial σ L) :
    ∃ t : Finset ι, ∑ i ∈ t, b i • MvPolynomial.map (algebraMap K L) (project (b.coord i) p)
      = p := by
  classical
  let t := p.support.biUnion fun a => (b.repr (p.coeff a)).support
  refine ⟨t, ?_⟩
  ext a
  have ht : (b.repr (p.coeff a)).support ⊆ t := by
    intro i hi
    refine Finset.mem_biUnion.mpr ⟨a, mem_support_iff.mpr ?_, hi⟩
    intro h
    simp [h] at hi
  rw [coeff_sum]
  simp only [coeff_smul, coeff_map, project_coeff, Basis.coord_apply, smul_eq_mul]
  refine Eq.trans ?_ (b.linearCombination_repr (p.coeff a))
  conv_rhs => rw [Finsupp.linearCombination_apply, Finsupp.sum]
  rw [Finset.sum_subset ht]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Algebra.smul_def, mul_comm]
  · intro i _ hi
    rw [Finsupp.notMem_support_iff.mp hi, zero_smul]

theorem exists_projection (I : Ideal (MvPolynomial σ K)) {p : MvPolynomial σ L}
    (hp : p ∉ Ideal.map (MvPolynomial.map (algebraMap K L)) I) :
    ∃ m : L →ₗ[K] K, project m p ∉ I := by
  by_contra! h
  let b := Module.Free.chooseBasis K L
  obtain ⟨t, ht⟩ := reconstruct b p
  apply hp
  rw [← ht]
  apply Ideal.sum_mem
  intro i _
  rw [smul_eq_C_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (h _))

/-- Detect a nonzero class using a functional on its base-field quotient. -/
theorem exists_coordinate (I : Ideal (MvPolynomial σ K)) {p : MvPolynomial σ L}
    (hp : p ∉ Ideal.map (MvPolynomial.map (algebraMap K L)) I) :
    ∃ ℓ : (MvPolynomial σ K ⧸ I) →ₗ[K] K,
      coord L (ℓ.comp (Ideal.Quotient.mkₐ K I).toLinearMap) p ≠ 0 := by
  obtain ⟨m, hm⟩ := exists_projection I hp
  have h : Ideal.Quotient.mk I (project m p) ≠ 0 :=
    mt Ideal.Quotient.eq_zero_iff_mem.mp hm
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one K h
  refine ⟨ℓ, fun h0 => ?_⟩
  have he := project_coord m (ℓ.comp (Ideal.Quotient.mkₐ K I).toLinearMap) p
  rw [h0, map_zero] at he
  exact one_ne_zero (hℓ.symm.trans he)

end
end DoubleOctic.Projection

import HodgeComputer.Constructions.DoubleOctic.Projection
import HodgeComputer.Constructions.DoubleOctic.Nonexact
import HodgeComputer.Constructions.DoubleOctic.Homotopy

/-!
# Separation of the moving determinant

Combine the five-factor trace identity, non-exactness over a function
field of one variable, and separation by algebraic linear functionals.
This yields the coefficient functional needed for the deformation,
without a basis or a primitive as input. Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Separation

open DoubleOctic.Fiber DoubleOctic.Directions DoubleOctic.Trace DoubleOctic.Homotopy DoubleOctic.CliffordMatrix DoubleOctic.Nonexact
  DoubleOctic.Parameters DoubleOctic.Projection DoubleOctic.Euler MvPolynomial
noncomputable section

section Identity
variable {R : Type*} [CommRing R]

theorem cliff_derivative (d : Derivation ℤ R R) (Y : Fin 5 → R) :
    (cliff Y).map d = cliff (fun i => d (Y i)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cliff]

/-- Match the row-order trace computation to the column Jacobian. -/
theorem value_cliff (D : Fin 5 → Derivation ℤ R R) (Y : Fin 5 → R) :
    value D (cliff Y) = (jac D Y).det := by
  rw [← Matrix.det_transpose, ← trace_five]
  simp only [value, product5, cliff_derivative]
  rfl

end Identity

universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]

/-- The spatial gradient ideal. -/
def gradient (f : Poly K) : Ideal (Poly K) :=
  Ideal.span (Set.range fun i => partialD K i f)

theorem derivative_mem (f : Poly K) (i : Fin 4) : partialD K i f ∈ gradient f :=
  Ideal.subset_span ⟨i, rfl⟩

/-- In the Jacobian quotient the kernel of evaluation consists of
nilpotents, by the hypothesis on the radical. -/
theorem local_quotient (I : Ideal (Poly K))
    (hI : I.radical = RingHom.ker (zeroEval K (Fin 4)).toRingHom) :
    ∃ e : (Poly K ⧸ I) →ₐ[K] K,
      (∀ p, e (Ideal.Quotient.mkₐ K I p) = zeroEval K (Fin 4) p) ∧
      ∀ c, e c = 0 → IsNilpotent c := by
  let ε := zeroEval K (Fin 4)
  have hk : I ≤ RingHom.ker ε.toRingHom := Ideal.le_radical.trans_eq hI
  let e := Ideal.Quotient.liftₐ I ε fun p hp => hk hp
  refine ⟨e, fun _ => rfl, ?_⟩
  intro c
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective K I c
  intro hp
  have h : p ∈ I.radical := by
    rw [hI]
    exact hp
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp h
  exact ⟨n, (map_pow (Ideal.Quotient.mk I) p n).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr hn)⟩

variable [CharZero K] [Algebra.EssFiniteType K L]

/-- Separation for arbitrary matrices whose square is a scalar. -/
theorem project_trace (hL : Algebra.trdeg K L ≤ 1) (d : Derivation K L L)
    (f : Poly K) (I : Ideal (Poly K))
    (hI : I.radical = RingHom.ker (zeroEval K (Fin 4)).toRingHom)
    (hf : ∀ i, partialD K i f ∈ I)
    {n : Type} [Fintype n] [DecidableEq n] (B : Matrix n n (Poly L))
    (hB : B * B = MvPolynomial.map (algebraMap K L) f • (1 : Matrix n n (Poly L)))
    (hn : value (five (d.restrictScalars ℤ)) B ∉ Ideal.map (MvPolynomial.map (algebraMap K L)) I) :
    ∃ m : L →ₗ[K] K, (∀ x, m (d x) = 0) ∧
      project m (value (five (d.restrictScalars ℤ)) B) ∉ I := by
  obtain ⟨e, hπ, he⟩ := local_quotient I hI
  obtain ⟨ℓ, hℓ⟩ := exists_coordinate I hn
  let π := Ideal.Quotient.mkₐ K I
  have hz (i : Fin 4) : π (partialD K i f) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hf i)
  have hne := trace_nonexact hL e π hπ he ℓ d f hz B hB hℓ
  obtain ⟨m, hm, h⟩ := select_coefficient d.toLinearMap hne
  refine ⟨m, hm, fun h' => ?_⟩
  rw [← project_coord] at h
  exact zero_ne_one ((map_zero ℓ).symm.trans
    ((congrArg ℓ (Ideal.Quotient.eq_zero_iff_mem.mpr h')).symm.trans h))

/-- A nonboundary determinant for a presentation over a function field
of one variable survives projection to the base field modulo the gradient
ideal. The projection kills all parameter derivatives. -/
theorem separate (hL : Algebra.trdeg K L ≤ 1) (d : Derivation K L L)
    (f : Poly K) (hI : (gradient f).radical = RingHom.ker (zeroEval K (Fin 4)).toRingHom)
    (Y : Fin 5 → Poly L) (hy : quad Y = MvPolynomial.map (algebraMap K L) f)
    (hn : (jac (five (d.restrictScalars ℤ)) Y).det ∉
      Ideal.map (MvPolynomial.map (algebraMap K L)) (gradient f)) :
    ∃ m : L →ₗ[K] K, (∀ x, m (d x) = 0) ∧
      project m (jac (five (d.restrictScalars ℤ)) Y).det ∉ gradient f := by
  have hh (i : Fin 4) : partialD K i (-f) ∈ gradient f := by
    rw [map_neg]
    exact (gradient f).neg_mem (derivative_mem f i)
  rw [← value_cliff (five (d.restrictScalars ℤ)) Y] at hn ⊢
  exact project_trace hL d (-f) (gradient f) hI hh (cliff Y)
    (by rw [cliff_square, hy, map_neg]) hn

end
end DoubleOctic.Separation

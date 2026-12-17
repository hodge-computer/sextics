import HodgeComputer.Constructions.KoszulTrace.GradedChart
import HodgeComputer.Constructions.DoubleOctic.Nonexact
import HodgeComputer.Constructions.DoubleOctic.Projection
import HodgeComputer.Constructions.DoubleOctic.Homotopy

/-!
# Non-exactness and coefficient separation for six-factor Koszul supertraces

Combines the six-factor Koszul supertrace identity, the six-step graded
syzygy obstruction at infinity over a one-variable function field `L / K`,
and algebraic linear projection to separate a non-ideal determinant from
exact parameter derivatives.
-/

set_option autoImplicit false

namespace KoszulTrace.GradedNonexact

open Polynomial Module MvPolynomial DoubleOctic.Parameters DoubleOctic.Directions
  DoubleOctic.Fiber DoubleOctic.Projection DoubleOctic.Euler DoubleOctic.Nonexact
  DoubleOctic.Homotopy KoszulTrace.KoszulMatrix KoszulTrace.Supertrace KoszulTrace.GradedChart

noncomputable section

section Identity

variable {R : Type*} [CommRing R]

theorem koszulP_derivative (d : Derivation ℤ R R) (Y : Fin 6 → R) :
    (koszulP Y).map d = koszulP (fun i => d (Y i)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [koszulP]

theorem koszulQ_derivative (d : Derivation ℤ R R) (Y : Fin 6 → R) :
    (koszulQ Y).map d = koszulQ (fun i => d (Y i)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [koszulQ]

/-- Match the six-factor Koszul supertrace to the `6 × 6` column Jacobian determinant. -/
theorem sval_koszul (D : Fin 6 → Derivation ℤ R R) (Y : Fin 6 → R) :
    sval D (koszulP Y) (koszulQ Y) = (jac D Y).det := by
  rw [← Matrix.det_transpose, ← supertrace_six]
  simp only [sval, sprod, koszulP_derivative, koszulQ_derivative]
  rfl

end Identity

universe u

variable {K L E : Type u} [Field K] [Field L] [Field E] [Algebra K L]

private theorem sval_scale_aux {R : Type*} [CommRing R]
    {n m : Type*} [Fintype n] [Fintype m]
    (a b : Fin 6 → Derivation ℤ R R) (c : R) (P : Matrix n m R) (Q : Matrix m n R)
    (h0 : b 0 = a 0) (h1 : b 1 = a 1) (h2 : b 2 = a 2) (h3 : b 3 = a 3) (h4 : b 4 = a 4)
    (hP5 : P.map (b 5) = c • P.map (a 5)) (hQ5 : Q.map (b 5) = c • Q.map (a 5)) :
    sval b P Q = c • sval a P Q := by
  simp only [sval, sprod, h0, h1, h2, h3, h4, hP5, hQ5, Matrix.mul_smul, Matrix.trace_smul,
    smul_sub]

/-- Scaling the vertical derivation scales the six-factor supertrace by the same scalar. -/
theorem sval_scale {n m : Type*} [Fintype n] [Fintype m]
    (d : Derivation ℤ L L) (c : L) (P : Matrix n m (Poly5 L)) (Q : Matrix m n (Poly5 L)) :
    sval (six (c • d)) P Q = (MvPolynomial.C c : Poly5 L) • sval (six d) P Q := by
  have hs (j : Fin 5) : six (c • d) j.castSucc = six d j.castSucc := by simp
  have hP5 : P.map (six (c • d) 5) = (MvPolynomial.C c : Poly5 L) • P.map (six d 5) := by
    change P.map (six (c • d) (Fin.last 5)) = (MvPolynomial.C c : Poly5 L) • P.map (six d (Fin.last 5))
    rw [six_last, six_last, vertical_smul]; ext i j; rfl
  have hQ5 : Q.map (six (c • d) 5) = (MvPolynomial.C c : Poly5 L) • Q.map (six d 5) := by
    change Q.map (six (c • d) (Fin.last 5)) = (MvPolynomial.C c : Poly5 L) • Q.map (six d (Fin.last 5))
    rw [six_last, six_last, vertical_smul]; ext i j; rfl
  exact sval_scale_aux _ _ _ P Q (hs 0) (hs 1) (hs 2) (hs 3) (hs 4) hP5 hQ5

/-- No nonzero coordinate of the six-factor supertrace modulo a local quotient at the
origin annihilating `∂ f` can be exact for `d`. -/
theorem sval_nonexact [CharZero K] [Algebra.EssFiniteType K L]
    {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (hL : Algebra.trdeg K L ≤ 1)
    {R : Type*} [CommRing R] [Algebra K R] (e : R →ₐ[K] K) (π : Poly5 K →ₐ[K] R)
    (hπ : ∀ p, e (π p) = zeroEval K (Fin 5) p) (he : ∀ c, e c = 0 → IsNilpotent c)
    (ℓ : R →ₗ[K] K) (d : Derivation K L L)
    (f : Poly5 K) (hf : ∀ i : Fin 5, π (partialD K i f) = 0)
    (P : Matrix n m (Poly5 L)) (Q : Matrix m n (Poly5 L))
    (hPQ : P * Q = MvPolynomial.map (algebraMap K L) f • (1 : Matrix n n (Poly5 L)))
    (hQP : Q * P = MvPolynomial.map (algebraMap K L) f • (1 : Matrix m m (Poly5 L)))
    (hn : coord L (ℓ.comp π.toLinearMap) (sval (six (d.restrictScalars ℤ)) P Q) ≠ 0) :
    coord L (ℓ.comp π.toLinearMap) (sval (six (d.restrictScalars ℤ)) P Q) ∉
      LinearMap.range d.toLinearMap := by
  rintro ⟨g, hg⟩
  change d g = _ at hg
  have hd : d g ≠ 0 := hg.symm ▸ hn
  have hg₀ : g ≠ 0 := fun h => hd (h ▸ map_zero d)
  let t := g⁻¹
  let δ := (g / d g) • d
  have ht : δ t = -t := by
    change g / d g * d (g⁻¹) = -g⁻¹
    rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp
  have ht₀ : δ t ≠ 0 := by rw [ht]; exact neg_ne_zero.mpr (inv_ne_zero hg₀)
  have htr := transcendental_iff_injective.mp (transcendental δ ht₀)
  let E := FractionRing K[X]
  let i : E →ₐ[K] L := IsFractionRing.liftAlgHom htr
  let : Algebra E L := i.toRingHom.toAlgebra
  have : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq fun c => (i.commutes c).symm
  have hi (p : K[X]) : algebraMap E L (algebraMap K[X] E p) = aeval t p :=
    IsFractionRing.lift_algebraMap htr p
  have : Module.Finite E L := finite_over_line (E := E) hL
  have hfin : (finrank E L : K) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  have hx : algebraMap K[X] E X ≠ 0 :=
    fun h => X_ne_zero ((IsFractionRing.injective K[X] E) (h.trans (map_zero _).symm))
  have hc : coord L (ℓ.comp π.toLinearMap) (sval (six (δ.restrictScalars ℤ)) P Q) =
      algebraMap E L (algebraMap K[X] E X)⁻¹ := by
    have hd' : δ.restrictScalars ℤ = (g / d g) • d.restrictScalars ℤ := rfl
    rw [hd', sval_scale, smul_eq_mul, ← MvPolynomial.smul_eq_C_mul, map_smul, ← hg, smul_eq_mul,
      div_mul_cancel₀ _ hd, map_inv₀, hi, Polynomial.aeval_X, show t = g⁻¹ from rfl, inv_inv]
  apply hfin
  refine no_residue6 e π hπ he ℓ (finBasis E L) (δ.restrictScalars ℤ)
    (logarithmic δ ht hi) f hf P Q hPQ hQP ?_
  rw [hc, Algebra.trace_algebraMap, nsmul_eq_mul, map_natCast, map_natCast,
    mul_left_comm, mul_inv_cancel₀ hx, mul_one]

/-- In any quotient by an ideal whose radical is the origin, the kernel of
evaluation at the origin consists of nilpotents. -/
theorem local_quotient5 (I : Ideal (Poly5 K))
    (hI : I.radical = RingHom.ker (zeroEval K (Fin 5)).toRingHom) :
    ∃ e : (Poly5 K ⧸ I) →ₐ[K] K,
      (∀ p, e (Ideal.Quotient.mkₐ K I p) = zeroEval K (Fin 5) p) ∧
      ∀ c, e c = 0 → IsNilpotent c := by
  let ε := zeroEval K (Fin 5)
  have hk : I ≤ RingHom.ker ε.toRingHom := Ideal.le_radical.trans_eq hI
  let e := Ideal.Quotient.liftₐ I ε fun p hp => hk hp
  refine ⟨e, fun _ => rfl, ?_⟩
  intro c
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective K I c
  intro hp
  have h : p ∈ I.radical := by rw [hI]; exact hp
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp h
  exact ⟨n, (map_pow (Ideal.Quotient.mk I) p n).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr hn)⟩

/-- Separation for arbitrary graded matrix factorizations `(P, Q)` of `f` over `L / K`. -/
theorem project_sval [CharZero K] [Algebra.EssFiniteType K L]
    (hL : Algebra.trdeg K L ≤ 1) (d : Derivation K L L)
    (f : Poly5 K) (I : Ideal (Poly5 K))
    (hI : I.radical = RingHom.ker (zeroEval K (Fin 5)).toRingHom)
    (hf : ∀ i : Fin 5, partialD K i f ∈ I)
    {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (P : Matrix n m (Poly5 L)) (Q : Matrix m n (Poly5 L))
    (hPQ : P * Q = MvPolynomial.map (algebraMap K L) f • (1 : Matrix n n (Poly5 L)))
    (hQP : Q * P = MvPolynomial.map (algebraMap K L) f • (1 : Matrix m m (Poly5 L)))
    (hn : sval (six (d.restrictScalars ℤ)) P Q ∉
      Ideal.map (MvPolynomial.map (algebraMap K L)) I) :
    ∃ m : L →ₗ[K] K, (∀ x, m (d x) = 0) ∧
      project m (sval (six (d.restrictScalars ℤ)) P Q) ∉ I := by
  obtain ⟨e, hπ, he⟩ := local_quotient5 I hI
  obtain ⟨ℓ, hℓ⟩ := exists_coordinate I hn
  let π := Ideal.Quotient.mkₐ K I
  have hz (i : Fin 5) : π (partialD K i f) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hf i)
  have hne := sval_nonexact hL e π hπ he ℓ d f hz P Q hPQ hQP hℓ
  obtain ⟨m, hm, h⟩ := select_coefficient d.toLinearMap hne
  refine ⟨m, hm, fun h' => ?_⟩
  rw [← project_coord] at h
  exact zero_ne_one ((map_zero ℓ).symm.trans
    ((congrArg ℓ (Ideal.Quotient.eq_zero_iff_mem.mpr h')).symm.trans h))

/-- Separation for a six-entry presentation `qform Y = f` modulo an ideal `I`
containing the gradient of `f` and having radical equal to the origin. -/
theorem separate6 [CharZero K] [Algebra.EssFiniteType K L]
    (hL : Algebra.trdeg K L ≤ 1) (d : Derivation K L L)
    (f : Poly5 K) (I : Ideal (Poly5 K))
    (hI : I.radical = RingHom.ker (zeroEval K (Fin 5)).toRingHom)
    (hf : ∀ i : Fin 5, partialD K i f ∈ I)
    (Y : Fin 6 → Poly5 L) (hy : qform Y = MvPolynomial.map (algebraMap K L) f)
    (hn : (jac (six (d.restrictScalars ℤ)) Y).det ∉
      Ideal.map (MvPolynomial.map (algebraMap K L)) I) :
    ∃ m : L →ₗ[K] K, (∀ x, m (d x) = 0) ∧
      project m (jac (six (d.restrictScalars ℤ)) Y).det ∉ I := by
  rw [← sval_koszul (six (d.restrictScalars ℤ)) Y] at hn ⊢
  exact project_sval hL d f I hI hf (koszulP Y) (koszulQ Y)
    (by rw [koszul_PQ, hy]) (by rw [koszul_QP, hy]) hn

end

end KoszulTrace.GradedNonexact

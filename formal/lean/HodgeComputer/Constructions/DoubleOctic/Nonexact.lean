import HodgeComputer.Constructions.DoubleOctic.AtInfinity
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.Perfect
import Mathlib.Tactic.FieldSimp

/-!
# The trace lemma on a function field of one variable

An antiderivative g of a nonzero coordinate would put the coefficient
g into the invariant for the logarithmic derivative. Taking u = 1/g
contradicts the proven local regularity theorem. Prepared with OpenAI Codex. Generalized to polynomial vector fields with Lean Beam.
-/

namespace DoubleOctic.Nonexact

open Polynomial Module DoubleOctic.LocalCalculus DoubleOctic.Euler DoubleOctic.Trace DoubleOctic.Fiber
  DoubleOctic.AtInfinity DoubleOctic.Directions DoubleOctic.Parameters

noncomputable section
universe u
variable {K L E : Type u} [Field K] [Field L] [Field E] [Algebra K L]
  {n : Type} [Fintype n]

/-- In characteristic zero, a nonzero derivative implies transcendence. -/
theorem transcendental [CharZero K] (d : Derivation K L L) {x : L} (hd : d x ≠ 0) :
    Transcendental K x := by
  intro hx
  have h := d.map_aeval (minpoly K x) x
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h
  have hn := (minpoly.irreducible hx.isIntegral).separable.aeval_derivative_ne_zero
    (minpoly.aeval K x)
  exact mul_ne_zero hn hd h.symm

private theorem value_scale_aux {R : Type*} [CommRing R]
    (a b : Fin 5 → Derivation ℤ R R) (c : R) (B : Matrix n n R)
    (h0 : b 0 = a 0) (h1 : b 1 = a 1) (h2 : b 2 = a 2) (h3 : b 3 = a 3)
    (h4 : B.map (b 4) = c • B.map (a 4)) : value b B = c • value a B := by
  simp only [value, product5, h0, h1, h2, h3, h4, Matrix.mul_smul, Matrix.trace_smul]

/-- Scaling the last derivation scales the ordered trace by the same scalar. -/
theorem value_scale_fields {σ : Type} (w : Fields L σ) (d : Derivation ℤ L L) (c : L)
    (B : Matrix n n (MvPolynomial σ L)) :
    value (w.five (c • d)) B = (MvPolynomial.C c : MvPolynomial σ L) • value (w.five d) B := by
  have hs (j : Fin 4) : w.five (c • d) j.castSucc = w.five d j.castSucc := by simp
  have h4 : B.map (w.five (c • d) 4) = (MvPolynomial.C c : MvPolynomial σ L) • B.map (w.five d 4) := by
    change B.map (w.five (c • d) (Fin.last 4)) =
      (MvPolynomial.C c : MvPolynomial σ L) • B.map (w.five d (Fin.last 4))
    rw [Fields.five_last, Fields.five_last, vertical_smul]
    ext i j
    rfl
  exact value_scale_aux _ _ _ B (hs 0) (hs 1) (hs 2) (hs 3) h4

/-- Scaling the last derivation scales the ordered trace by the same scalar. -/
theorem value_scale (d : Derivation ℤ L L) (c : L) (B : Matrix n n (Poly L)) :
    value (five (c • d)) B = (MvPolynomial.C c : Poly L) • value (five d) B :=
  value_scale_fields (Fields.standard L) d c B

section Subfield
variable [Algebra K[X] E] [IsFractionRing K[X] E]
    [Algebra K E] [IsScalarTower K K[X] E] [Algebra E L] [IsScalarTower K E L]

/-- In transcendence degree at most one, the finite generation hypothesis
makes L finite over any embedded K(u). -/
theorem finite_over_line [Algebra.EssFiniteType K L] (hL : Algebra.trdeg K L ≤ 1) :
    Module.Finite E L := by
  have hE : 1 ≤ Algebra.trdeg K E := by
    have h := trdeg_add_le (R := K) (S := K[X]) (A := E)
    rw [Polynomial.trdeg_of_isDomain] at h
    exact le_trans (le_self_add) h
  have h : Algebra.IsAlgebraic E L := by
    rw [← trdeg_eq_zero_iff]
    by_contra hn
    have h₂ : 2 ≤ Algebra.trdeg K L := by
      rw [← one_add_one_eq_two]
      exact (add_le_add hE (Cardinal.one_le_iff_ne_zero.mpr hn)).trans trdeg_add_le
    exact Cardinal.one_lt_two.not_ge (h₂.trans hL)
  have := Algebra.EssFiniteType.of_comp K E L
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

omit [Algebra K E] [IsScalarTower K K[X] E] [IsScalarTower K E L] in
theorem logarithmic (δ : Derivation K L L) {u : L} (hu : δ u = -u)
    (hi : ∀ p, algebraMap E L (algebraMap K[X] E p) = aeval u p) (c : E) :
    δ.restrictScalars ℤ (algebraMap E L c) = algebraMap E L (logField K E c) := by
  apply intertwine (nonZeroDivisors K[X])
  intro p
  rw [hi, Derivation.restrictScalars_apply, Derivation.map_aeval, logField_apply, hi,
    hu, smul_eq_mul, map_mul, map_neg, aeval_X, mul_comm]

/-- A coordinate equal to the reciprocal of the parameter contradicts
the pole test because the extension degree is nonzero in K. -/
theorem reciprocal_fields [CharZero K] [Module.Finite E L] [DecidableEq n]
    {σ : Type} [Fintype σ] {v : Fields K σ} {w : Fields L σ} (hv : v.Compatible w)
    {R : Type*} [CommRing R] [Algebra K R] (e : R →ₐ[K] K) (π : MvPolynomial σ K →ₐ[K] R)
    (hπ : ∀ p, e (π p) = zeroEval K σ p) (he : ∀ c, e c = 0 → IsNilpotent c)
    (ℓ : R →ₗ[K] K) (δ : Derivation ℤ L L)
    (hd : ∀ c, δ (algebraMap E L c) = algebraMap E L (logField K E c))
    (f : MvPolynomial σ K) (hf : ∀ i, π (v.act i f) = 0)
    (B : Matrix n n (MvPolynomial σ L))
    (hB : B * B = MvPolynomial.map (algebraMap K L) f • (1 : Matrix n n (MvPolynomial σ L)))
    (hc : coord L (ℓ.comp π.toLinearMap) (value (w.five δ) B) =
      algebraMap E L (algebraMap K[X] E X)⁻¹) : False := by
  have hn : (finrank E L : K) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  have hx : algebraMap K[X] E X ≠ 0 :=
    fun h => X_ne_zero ((IsFractionRing.injective K[X] E) (h.trans (map_zero _).symm))
  apply hn
  refine no_residue_fields hv e π hπ he ℓ (finBasis E L) δ hd f hf B hB ?_
  rw [hc, Algebra.trace_algebraMap, nsmul_eq_mul, map_natCast, map_natCast,
    mul_left_comm, mul_inv_cancel₀ hx, mul_one]

/-- A coordinate equal to the reciprocal of the parameter contradicts
the pole test because the extension degree is nonzero in K. -/
theorem reciprocal [CharZero K] [Module.Finite E L] [DecidableEq n]
    {R : Type*} [CommRing R] [Algebra K R] (e : R →ₐ[K] K) (π : Poly K →ₐ[K] R)
    (hπ : ∀ p, e (π p) = zeroEval K (Fin 4) p) (he : ∀ c, e c = 0 → IsNilpotent c)
    (ℓ : R →ₗ[K] K) (δ : Derivation ℤ L L)
    (hd : ∀ c, δ (algebraMap E L c) = algebraMap E L (logField K E c))
    (f : Poly K) (hf : ∀ i, π (partialD K i f) = 0)
    (B : Matrix n n (Poly L))
    (hB : B * B = MvPolynomial.map (algebraMap K L) f • (1 : Matrix n n (Poly L)))
    (hc : coord L (ℓ.comp π.toLinearMap) (value (five δ) B) =
      algebraMap E L (algebraMap K[X] E X)⁻¹) : False :=
  reciprocal_fields Fields.standard_compatible e π hπ he ℓ δ hd f hf B hB hc

end Subfield

/-- Main trace lemma. No nonzero coefficient of the invariant modulo a
local quotient at the origin annihilating the gradient can be exact. -/
theorem trace_nonexact_fields [CharZero K] [Algebra.EssFiniteType K L] [DecidableEq n]
    {σ : Type} [Fintype σ] {v : Fields K σ} {w : Fields L σ} (hv : v.Compatible w)
    (hL : Algebra.trdeg K L ≤ 1)
    {R : Type*} [CommRing R] [Algebra K R] (e : R →ₐ[K] K) (π : MvPolynomial σ K →ₐ[K] R)
    (hπ : ∀ p, e (π p) = zeroEval K σ p) (he : ∀ c, e c = 0 → IsNilpotent c)
    (ℓ : R →ₗ[K] K) (d : Derivation K L L)
    (f : MvPolynomial σ K) (hf : ∀ i, π (v.act i f) = 0)
    (B : Matrix n n (MvPolynomial σ L))
    (hB : B * B = MvPolynomial.map (algebraMap K L) f • (1 : Matrix n n (MvPolynomial σ L)))
    (hn : coord L (ℓ.comp π.toLinearMap) (value (w.five (d.restrictScalars ℤ)) B) ≠ 0) :
    coord L (ℓ.comp π.toLinearMap) (value (w.five (d.restrictScalars ℤ)) B) ∉
      LinearMap.range d.toLinearMap := by
  rintro ⟨g, hg⟩
  change d g = _ at hg
  have hd : d g ≠ 0 := hg.symm ▸ hn
  have hg₀ : g ≠ 0 := fun h => hd (h ▸ map_zero d)
  let u := g⁻¹
  let δ := (g / d g) • d
  have hu : δ u = -u := by
    change g / d g * d (g⁻¹) = -g⁻¹
    rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp
  have hu₀ : δ u ≠ 0 := by rw [hu]; exact neg_ne_zero.mpr (inv_ne_zero hg₀)
  have ht := transcendental_iff_injective.mp (transcendental δ hu₀)
  let E := FractionRing K[X]
  let i : E →ₐ[K] L := IsFractionRing.liftAlgHom ht
  let : Algebra E L := i.toRingHom.toAlgebra
  have : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq fun c => (i.commutes c).symm
  have hi (p : K[X]) : algebraMap E L (algebraMap K[X] E p) = aeval u p :=
    IsFractionRing.lift_algebraMap ht p
  have : Module.Finite E L := finite_over_line (E := E) hL
  apply reciprocal_fields hv e π hπ he ℓ (δ.restrictScalars ℤ) (logarithmic δ hu hi) f hf B hB
  have hd' : δ.restrictScalars ℤ = (g / d g) • d.restrictScalars ℤ := rfl
  rw [hd', value_scale_fields, smul_eq_mul, ← MvPolynomial.smul_eq_C_mul, map_smul, ← hg, smul_eq_mul,
    div_mul_cancel₀ _ hd, map_inv₀, hi, aeval_X, show u = g⁻¹ from rfl, inv_inv]

/-- Main trace lemma. No nonzero coefficient of the invariant modulo a
local quotient at the origin annihilating the gradient can be exact. -/
theorem trace_nonexact [CharZero K] [Algebra.EssFiniteType K L] [DecidableEq n]
    (hL : Algebra.trdeg K L ≤ 1)
    {R : Type*} [CommRing R] [Algebra K R] (e : R →ₐ[K] K) (π : Poly K →ₐ[K] R)
    (hπ : ∀ p, e (π p) = zeroEval K (Fin 4) p) (he : ∀ c, e c = 0 → IsNilpotent c)
    (ℓ : R →ₗ[K] K) (d : Derivation K L L)
    (f : Poly K) (hf : ∀ i, π (partialD K i f) = 0)
    (B : Matrix n n (Poly L))
    (hB : B * B = MvPolynomial.map (algebraMap K L) f • (1 : Matrix n n (Poly L)))
    (hn : coord L (ℓ.comp π.toLinearMap) (value (five (d.restrictScalars ℤ)) B) ≠ 0) :
    coord L (ℓ.comp π.toLinearMap) (value (five (d.restrictScalars ℤ)) B) ∉
      LinearMap.range d.toLinearMap :=
  trace_nonexact_fields Fields.standard_compatible hL e π hπ he ℓ d f hf B hB hn

end
end DoubleOctic.Nonexact

import HodgeComputer.Constructions.DoubleOctic.Block
import HodgeComputer.Constructions.DoubleOctic.Coordinate

/-!
# Reading the restricted trace in a fixed spatial coordinate

Transport a K-linear coefficient functional to polynomials over L.
Upon replacing coefficients by multiplication matrices, the scalar
coordinate of the matrix trace is exactly the field trace of the
original coordinate. Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Fiber

open MvPolynomial Module Matrix DoubleOctic.Block DoubleOctic.Pole DoubleOctic.Coordinate
noncomputable section

variable {K L σ : Type*} [Field K] [Field L]

/-- Extend a base-field functional to the polynomial ring over an extension. -/
def coord (L : Type*) [Field L] [Algebra K L] (ℓ₀ : MvPolynomial σ K →ₗ[K] K) :
    MvPolynomial σ L →ₗ[L] L :=
  (basisMonomials σ L).constr L fun a => algebraMap K L (ℓ₀ (monomial a 1))

theorem coord_monomial [Algebra K L] (ℓ₀ : MvPolynomial σ K →ₗ[K] K)
    (a : σ →₀ ℕ) (c : L) :
    coord L ℓ₀ (monomial a c) = c * algebraMap K L (ℓ₀ (monomial a 1)) := by
  have h : monomial a c = c • basisMonomials σ L a := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, coord, Basis.constr_basis, smul_eq_mul]

variable {S E R : Type*} [CommRing S] [Field E] [CommRing R]
  [Algebra (Polynomial K) E] [IsFractionRing (Polynomial K) E]
  [Algebra K E] [IsScalarTower K (Polynomial K) E] [Algebra E L]
  [Algebra K L] [IsScalarTower K E L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coefficient action via multiplication matrices. -/
def action (b : Basis ι E L) (j : E →+* S) : L →+* Matrix ι ι S :=
  j.mapMatrix.comp (Algebra.leftMulMatrix b).toRingHom

theorem trace_action (b : Basis ι E L) (j : E →+* S) (x : L) :
    (action b j x).trace = j (Algebra.trace E L x) := by
  rw [Algebra.trace_eq_matrix_trace b, AddMonoidHom.map_trace]
  rfl

theorem action_base (b : Basis ι E L) (j : E →+* S) (c : E) :
    action b j (algebraMap E L c) = j c • (1 : Matrix ι ι S) := by
  change (Algebra.leftMulMatrix b (algebraMap E L c)).map j = _
  rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  ext r s
  by_cases h : r = s <;> simp [h]

/-- Include the spatial polynomial ring in the parameter chart. -/
def spatial (P S : Type*) [CommRing P] [CommRing S] [Algebra (Polynomial P) S] : P →+* S :=
  (algebraMap (Polynomial P) S).comp Polynomial.C

variable [Algebra K R] (ε : MvPolynomial σ K →ₐ[K] K)
  [Algebra (Polynomial (MvPolynomial σ K)) S]
  [IsLocalization.AtPrime S (generic ε)]

theorem scalar_constant (c : K) :
    scalar ε E S (algebraMap K E c) = spatial (MvPolynomial σ K) S (C c) := by
  rw [IsScalarTower.algebraMap_apply K (Polynomial K) E, scalar_poly]
  change algebraMap _ S ((Polynomial.C c).map (algebraMap K (MvPolynomial σ K))) = _
  rw [Polynomial.map_C, MvPolynomial.algebraMap_eq]
  rfl

theorem spatial_base (b : Basis ι E L) (c : K) :
    action b (scalar ε E S) (algebraMap K L c) =
      spatial (MvPolynomial σ K) S (C c) • (1 : Matrix ι ι S) := by
  rw [IsScalarTower.algebraMap_apply K E L, action_base, scalar_constant]

/-- The reduced scalar coordinate of the restricted trace, on any polynomial. -/
theorem trace_coordinate (e : R →ₐ[K] K) (π : MvPolynomial σ K →ₐ[K] R)
    (hπ : ∀ p, e (π p) = ε p) (ℓ : R →ₗ[K] K)
    (b : Basis ι E L) (p : MvPolynomial σ L) :
    Has (algebraMap (Polynomial R) (Localization.AtPrime (generic e))) ℓ
      (reduceAt ε e π S hπ
        (rep (spatial (MvPolynomial σ K) S) (action b (scalar ε E S)) p).trace)
      (Algebra.trace E L (coord L (ℓ.comp π.toLinearMap) p)) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, trace_add, map_add, map_add, map_add]
    exact hp.add hq
  | monomial a c =>
    rw [rep_monomial, trace_smul, smul_eq_mul, trace_action, mul_comm, _root_.map_mul,
      reduce_scalar, coord_monomial, IsScalarTower.algebraMap_apply K E L,
      mul_comm c, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm _ (Algebra.trace E L c)]
    unfold spatial
    rw [RingHom.comp_apply, reduceAt_apply, Polynomial.map_C,
      IsScalarTower.algebraMap_apply K (Polynomial K) E]
    exact scalar_has e (ℓ := ℓ) (Algebra.trace E L c) (π (monomial a 1))

end
end DoubleOctic.Fiber

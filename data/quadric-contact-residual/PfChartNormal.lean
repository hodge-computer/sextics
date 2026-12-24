import Proposal.PfChartSignal
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# A row annihilating the full Jacobian ideal

Use the derivative words of the sextic normal form argument. We normalize
each derivative by an integer so that all six leading terms are monic at
the diagonal point modulo seven. Each degree matrix is then the identity
at that point. Its adjugate has integral coefficients and its marked row
specializes to coefficient extraction with no scalar factor.
Prepared with OpenAI Codex assistance.
-/

set_option autoImplicit false

namespace PfaffianCurrent.Separation.Presentation.Normal
open Matrix MvPolynomial
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
noncomputable section

abbrev Exponent := Fin 6 →₀ ℕ
abbrev Level (d : ℕ) := {a : Exponent // Finsupp.degree a = d}
local instance (d : ℕ) : Fintype (Level d) :=
  (Finsupp.finite_of_degree_eq (σ := Fin 6) d).fintype

def target : Level 18 := ⟨mark, by simp [Finsupp.degree_eq_sum, Fin.sum_univ_succ, mark]⟩

def scale (i : Fin 6) : ℕ := ![6,3,3,6,3,3] i

variable {R S : Type} [CommRing R] [CommRing S]

def gen (f : Poly R) (i : Fin 6) : Poly R := C (scale i : R) * pderiv i f

def factor (f : Poly R) (i : Fin 6) (n : ℕ) : Poly R :=
  X i ^ (n % 5) * gen f i ^ (n / 5)

def word (f : Poly R) (a : Exponent) : Poly R := ∏ i, factor f i (a i)

theorem step (f : Poly R) (a : Exponent) (i : Fin 6) :
    word f (a + Finsupp.single i 5) = word f a * gen f i := by
  have h (j : Fin 6) : factor f j ((a + Finsupp.single i 5 : Exponent) j) =
      factor f j (a j) * if j = i then gen f j else 1 := by
    by_cases hj : j = i
    · subst j
      simp [factor, Nat.add_div_right _ (by decide : 0 < 5), pow_succ, mul_assoc]
    · simp [hj]
  simp only [word, h, Finset.prod_mul_distrib, Fintype.prod_ite_eq']

theorem homogeneous {f : Poly R} (hf : f.IsHomogeneous 6) (a : Exponent) :
    (word f a).IsHomogeneous (Finsupp.degree a) := by
  rw [Finsupp.degree_eq_sum]
  apply IsHomogeneous.prod
  intro i _
  have hg : (gen f i).IsHomogeneous 5 :=
    (isHomogeneous_C _ _).mul (hf.pderiv (i := i))
  have h := ((isHomogeneous_X R i).pow (a i % 5)).mul (hg.pow (a i / 5))
  rwa [one_mul, Nat.mod_add_div] at h

theorem word_map (φ : R →+* S) (f : Poly R) (a : Exponent) :
    MvPolynomial.map φ (word f a) = word (MvPolynomial.map φ f) a := by
  simp only [word, factor, gen, map_prod, map_mul, map_pow, map_X,
    map_natCast, pderiv_map]

theorem diagonal_gen (i : Fin 6) : gen (family diagonalData) i = X i ^ 5 := by
  rw [gen, diagonal_eval, map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · have h : ∀ j : Fin 6, (scale j : ZMod 7) * Pivot.diagonal (ZMod 7) j * (↑(6 : ℕ)) = 1 :=
      by decide +kernel
    rw [pderiv_C_mul, pderiv_pow, pderiv_X_self, mul_one,
      ← map_natCast (C (σ := Fin 6) (R := ZMod 7)), ← mul_assoc, ← mul_assoc, ← map_mul,
      ← map_mul, h, map_one, one_mul]
  · intro j _ hj
    rw [pderiv_C_mul, pderiv_pow, pderiv_X_of_ne hj, mul_zero, mul_zero]

theorem diagonal_word (a : Exponent) : word (family diagonalData) a = monomial a 1 := by
  simp only [word, factor, diagonal_gen, ← pow_mul, ← pow_add, Nat.mod_add_div,
    monomial_eq, map_one, one_mul, Finsupp.prod_pow]

def table (f : Poly R) (d : ℕ) : Matrix (Level d) (Level d) R :=
  Matrix.of fun i j => (word f j.val).coeff i.val

theorem table_map (φ : R →+* S) (f : Poly R) (d : ℕ) :
    φ.mapMatrix (table f d) = table (MvPolynomial.map φ f) d := by
  ext i j
  simp only [table, RingHom.mapMatrix_apply, Matrix.map_apply, of_apply, ← word_map, coeff_map]

theorem table_diagonal (d : ℕ) : table (family diagonalData) d = 1 := by
  ext i j
  simp only [table, of_apply, diagonal_word, coeff_monomial, Matrix.one_apply]
  simp [Subtype.val_inj, eq_comm]

/-- The distinguished adjugate row as an integral linear form. -/
def row (f : Poly R) : Poly R →ₗ[R] R where
  toFun p := ∑ i, (table f 18).adjugate target i * p.coeff i.val
  map_add' p q := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_add]
  map_smul' c p := by
    simp only [coeff_smul, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem row_map (φ : R →+* S) (f p : Poly R) :
    φ (row f p) = row (MvPolynomial.map φ f) (MvPolynomial.map φ p) := by
  have h := (φ.map_adjugate (table f 18)).trans (congrArg Matrix.adjugate (table_map φ f 18))
  have hi (i : Level 18) :
      φ ((table f 18).adjugate target i) = (table (MvPolynomial.map φ f) 18).adjugate target i :=
    congrArg (fun A => A target i) h
  simp only [row, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul, hi, coeff_map]

theorem row_diagonal (p : Poly (ZMod 7)) :
    row (family diagonalData) p = p.coeff mark := by
  simp only [row, LinearMap.coe_mk, AddHom.coe_mk, table_diagonal, Matrix.adjugate_one,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rfl

theorem row_word {f : Poly R} (hf : f.IsHomogeneous 6) (a : Exponent)
    (ha : a ≠ mark) : row f (word f a) = 0 := by
  by_cases h : Finsupp.degree a = 18
  · let j : Level 18 := ⟨a, h⟩
    have hj : target ≠ j := fun he => ha (congrArg Subtype.val he.symm)
    change ((table f 18).adjugate * table f 18) target j = 0
    rw [Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply_ne hj, smul_zero]
  · apply Finset.sum_eq_zero
    intro i _
    rw [(homogeneous hf a).coeff_eq_zero (fun he => h (he.symm.trans i.property)), mul_zero]

variable {K : Type} [Field K] {f : Poly K}

theorem expansion_at (hf : f.IsHomogeneous 6) (d : ℕ) (hu : IsUnit (table f d).det)
    {p : Poly K} (hp : p.IsHomogeneous d) :
    ∃ v : Level d → K, p = ∑ a, v a • word f a.val := by
  let w (i : Level d) := p.coeff i.val
  let v := (table f d)⁻¹ *ᵥ w
  have he : table f d *ᵥ v = w := by
    unfold v
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  refine ⟨v, ?_⟩
  ext a
  rw [MvPolynomial.coeff_sum]
  by_cases h : Finsupp.degree a = d
  · have ha := congrFun he ⟨a,h⟩
    refine ha.symm.trans ?_
    unfold Matrix.mulVec dotProduct
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_smul, smul_eq_mul, mul_comm]
    rfl
  · rw [hp.coeff_eq_zero h]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [coeff_smul, (homogeneous hf _).coeff_eq_zero (fun he => h (he.trans i.property)), smul_zero]

theorem annihilates_gen (hf : f.IsHomogeneous 6) (hu : ∀ d, IsUnit (table f d).det)
    (i : Fin 6) (p : Poly K) : row f (p * gen f i) = 0 := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [add_mul, map_add, hp, hq, zero_add]
  | monomial a c =>
    obtain ⟨v, hv⟩ := expansion_at hf _ (hu _) (isHomogeneous_monomial (d := a) c rfl)
    rw [hv, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h : j.val + Finsupp.single i 5 ≠ mark := by
      intro he
      have ht : mark i < 5 := by fin_cases i <;> decide +kernel
      rw [← he, Finsupp.add_apply, Finsupp.single_eq_same] at ht
      omega
    rw [smul_mul_assoc, ← step, map_smul, row_word hf _ h, smul_zero]

theorem annihilates [CharZero K] (hf : f.IsHomogeneous 6) (hu : ∀ d, IsUnit (table f d).det)
    (p : Poly K) (hp : p ∈ gradient f) : row f p = 0 := by
  obtain ⟨v, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hp
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h := annihilates_gen hf hu i (v i)
  rw [gen, mul_left_comm, C_mul', map_smul, smul_eq_mul] at h
  have hs : scale i ≠ 0 := by fin_cases i <;> decide +kernel
  exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hs)

/-- The matrix determinant need only be nonzero over the generic
coefficient field. Its specialization proves this in every degree. -/
theorem units_of_reduction (f₀ : Poly R) (φ : R →+* S) (ψ : R →+* ZMod 7)
    (hφ : Function.Injective φ) (hψ : MvPolynomial.map ψ f₀ = family diagonalData)
    (ι : K →+* S) (hι : MvPolynomial.map ι f = MvPolynomial.map φ f₀) (d : ℕ) :
    IsUnit (table f d).det := by
  rw [isUnit_iff_ne_zero]
  intro hz
  have he := congrArg ι hz
  rw [RingHom.map_det, table_map, hι, ← table_map, ← RingHom.map_det, map_zero] at he
  have he' := congrArg ψ (hφ (he.trans (map_zero φ).symm))
  rw [RingHom.map_det, table_map, hψ, table_diagonal, Matrix.det_one, map_zero] at he'
  exact one_ne_zero he'

end
end PfaffianCurrent.Separation.Presentation.Normal

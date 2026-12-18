import HodgeComputer.Constructions.DoubleOctic.Universal
import Mathlib.RingTheory.MvPolynomial.Localization

/-!
# Clear all parameter and spatial denominators together

The universal theorem supplies a rational vector. We work in the
fraction field of the polynomial ring in both groups of variables.
This makes the denominator to be avoided on a specialization line a
single nonzero polynomial, even before selecting the target field.
Prepared with OpenAI Codex. Generalized with Lean Beam.
-/

namespace DoubleOctic.ClearDenom

open MvPolynomial DoubleOctic.Euler DoubleOctic.Grading DoubleOctic.Kernel DoubleOctic.Twist DoubleOctic.OddFrame
  DoubleOctic.Family DoubleOctic.SeedRelation DoubleOctic.Slice DoubleOctic.Seed DoubleOctic.Directions DoubleOctic.Labels
  DoubleOctic.Presentation DoubleOctic.Normal DoubleOctic.Differential

noncomputable section

section Coefficients
variable {R : Type*} [CommRing R]

/-- A numerator of the twisted divergence after multiplication by
twice the polynomial and the square of the common denominator. -/
def current (H D : Poly R) (N : Fin 4 → Poly R) : Poly R :=
  ∑ i, (2 * H * (D * pderiv i (N i) - N i * pderiv i D) -
    D * pderiv i H * N i)

def Cleared (j : ℕ) (H A D : Poly R) (N : Fin 4 → Poly R) : Prop :=
  current H D N * H ^ j = -(A * (2 * H * D ^ 2))

section Evaluation
variable {F : Type*} [Field F] [CharZero F]

theorem one_term (d : Derivation ℤ F F) {H D : F} (h : H ≠ 0) (hd : D ≠ 0) (a : F) :
    TwistedDeRham.op (1 / 2 : ℚ) H d (a / D) * (2 * H * D ^ 2) =
      2 * H * (D * d a - a * d D) - D * d H * a := by
  rw [TwistedDeRham.op_apply, show ((1 / 2 : ℚ) : F) = 1 / 2 by rw [Rat.cast_def]; norm_num,
    Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem evaluate (f : Poly R →+* F) (d : Fin 4 → Derivation ℤ F F)
    (hf : ∀ i q, d i (f q) = f (pderiv i q)) (j : ℕ) (H A D : Poly R)
    (N : Fin 4 → Poly R) (h : f H ≠ 0) (hd : f D ≠ 0) :
    (f (current H D N * H ^ j) = f (-(A * (2 * H * D ^ 2)))) ↔
      ∑ i, TwistedDeRham.op (1 / 2 : ℚ) (f H) (d i) (f (N i) / f D) = -(f A / f H ^ j) := by
  have he : (∑ i, TwistedDeRham.op (1 / 2 : ℚ) (f H) (d i) (f (N i) / f D)) * (2 * f H * f D ^ 2) =
      f (current H D N) := by
    rw [Finset.sum_mul, current, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [one_term _ h hd]
    simp only [hf, map_sub, map_mul, map_ofNat]
  rw [map_mul, map_pow, ← he, map_neg, map_mul, map_mul, map_mul, map_ofNat, map_pow,
    ← neg_div, eq_div_iff (pow_ne_zero _ h), mul_right_comm, ← neg_mul]
  exact mul_left_inj' (mul_ne_zero (mul_ne_zero (by norm_num) h) (pow_ne_zero _ hd))

end Evaluation

end Coefficients

def universal : Poly Params :=
  MvPolynomial.map (algebraMap ℚ Params) (fermat ℚ) +
    ∑ a : Label octic, monomial a.val (X (Sum.inl a))

theorem universal_map {k : Type*} [Field k] (f : Params →+* k) :
    MvPolynomial.map f universal = family (fun i => f (X i)) := by
  rw [universal, map_add, map_sum, MvPolynomial.map_map, fermat_map]
  simp only [map_monomial, family, assemble, LinearMap.coe_mk, AddHom.coe_mk]

attribute [local instance] MvPolynomial.algebraMvPolynomial

section Clearing
variable {R : Type} [CommRing R] [IsDomain R]
variable (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]

abbrev coeffsOf (R : Type) [CommRing R] := (nonZeroDivisors R).map (C (σ := Fin 4))

variable (F : Type*) [Field F] [CharZero F]
  [Algebra (Poly R) F] [IsFractionRing (Poly R) F]

omit [CharZero F] in
theorem bridgeOf : ∃ g : Poly K →+* F,
    ∀ p, g (algebraMap (Poly R) (Poly K) p) = algebraMap (Poly R) F p := by
  have h (q : coeffsOf R) : IsUnit (algebraMap (Poly R) F q.val) := by
    obtain ⟨p, hp, he⟩ := q.property
    rw [← he, isUnit_iff_ne_zero, Ne,
      map_eq_zero_iff _ (IsFractionRing.injective (Poly R) F), C_eq_zero]
    exact mem_nonZeroDivisors_iff_ne_zero.mp hp
  exact ⟨IsLocalization.lift h, fun p => IsLocalization.lift_eq h p⟩

omit [IsFractionRing R K] in
/-- Clear all four spatial components over a domain of parameters. -/
theorem of_exact [Algebra (Poly K) F] [IsScalarTower (Poly R) (Poly K) F]
    [IsFractionRing (Poly K) F] (j : ℕ) (H A : Poly R)
    (hnH : MvPolynomial.map (algebraMap R K) H ≠ 0)
    (hy : Exact K (algebraMap (Poly K) F (MvPolynomial.map (algebraMap R K) H))
      (-(algebraMap (Poly K) F (MvPolynomial.map (algebraMap R K) A) /
        algebraMap (Poly K) F (MvPolynomial.map (algebraMap R K) H) ^ j))) :
    ∃ (D : Poly R) (N : Fin 4 → Poly R), D ≠ 0 ∧ Cleared j H A D N := by
  let f := algebraMap (Poly R) F
  have hf (q : Poly R) :
      f q = algebraMap (Poly K) F (MvPolynomial.map (algebraMap R K) q) :=
    IsScalarTower.algebraMap_apply (Poly R) (Poly K) F q
  have ht (i : Fin 4) (q : Poly R) :
      dx K F i (f q) = f (pderiv i q) := by
    rw [hf, hf, dx_map]
    exact congrArg _ pderiv_map
  have hH : f H ≠ 0 := by
    rw [hf]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (Poly K) F)).mpr hnH
  obtain ⟨w, hw⟩ := hy
  obtain ⟨D, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (Poly R)) w
  have hd' : D.val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp D.property
  have hn : f D.val ≠ 0 := (map_ne_zero_iff f (IsFractionRing.injective _ _)).mpr hd'
  choose N hN using hd
  have he (i : Fin 4) : f (N i) / f D.val = w i := by
    apply (div_eq_iff hn).mpr
    exact (hN i).trans (by rw [Algebra.smul_def, mul_comm])
  refine ⟨D.val, N, hd', IsFractionRing.injective (Poly R) F ?_⟩
  apply (evaluate f (dx K F) ht _ _ _ _ _ hH hn).mpr
  simp only [he, hf H, hf A]
  exact hw

/-- A field-independent version suitable for coefficient specialization. -/
theorem clear [CharZero R] (j : ℕ) (H A : Poly R)
    (hnH : MvPolynomial.map (algebraMap R K) H ≠ 0)
    (hy : ∀ (B : Type) [Field B] [CharZero B] [Algebra (Poly K) B] [IsFractionRing (Poly K) B],
      Exact K (algebraMap (Poly K) B (MvPolynomial.map (algebraMap R K) H))
        (-(algebraMap (Poly K) B (MvPolynomial.map (algebraMap R K) A) /
          algebraMap (Poly K) B (MvPolynomial.map (algebraMap R K) H) ^ j))) :
    ∃ (D : Poly R) (N : Fin 4 → Poly R), D ≠ 0 ∧ Cleared j H A D N := by
  let L := FractionRing (Poly R)
  obtain ⟨g, hg⟩ := bridgeOf (R := R) K L
  let : Algebra (Poly K) L := g.toAlgebra
  have : IsScalarTower (Poly R) (Poly K) L :=
    IsScalarTower.of_algebraMap_eq fun x => (hg x).symm
  have : IsFractionRing (Poly K) L :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (coeffsOf R) (Poly K) L
  exact of_exact K L j H A hnH (hy L)

end Clearing

variable (K : Type) [Field K] [CharZero K] [Algebra Params K] [IsFractionRing Params K]

abbrev coeffs := coeffsOf Params

variable (F : Type*) [Field F] [CharZero F]
  [Algebra (Poly Params) F] [IsFractionRing (Poly Params) F]

omit [CharZero K] [CharZero F] in
theorem bridge : ∃ g : Poly K →+* F,
    ∀ p, g (algebraMap (Poly Params) (Poly K) p) = algebraMap (Poly Params) F p :=
  bridgeOf K F

theorem from_field [Algebra (Poly K) F] [IsScalarTower (Poly Params) (Poly K) F]
    [IsFractionRing (Poly K) F] (j : ℕ) (a : Exp) (ha : wt a = pole j) :
    ∃ (D : Poly Params) (N : Fin 4 → Poly Params), D ≠ 0 ∧
      Cleared j universal (monomial a 1) D N := by
  apply of_exact K F
  · rw [universal_map]
    intro hz
    have hn : generic K F ≠ 0 := generic_ne
    exact hn (congrArg (algebraMap (Poly K) F) hz |>.trans (map_zero _))
  · rw [universal_map, map_monomial, map_one]
    exact numerator K F (DoubleOctic.Universal.full K F) j (monomial a 1)
      (by rw [← ha]; exact pure_monomial _ _)

theorem exists_cleared (j : ℕ) (a : Exp) (ha : wt a = pole j) :
    ∃ (D : Poly Params) (N : Fin 4 → Poly Params), D ≠ 0 ∧
      Cleared j universal (monomial a 1) D N := by
  let k := FractionRing Params
  let L := FractionRing (Poly Params)
  obtain ⟨g, hg⟩ := bridge k L
  let : Algebra (Poly k) L := g.toAlgebra
  have : IsScalarTower (Poly Params) (Poly k) L :=
    IsScalarTower.of_algebraMap_eq fun x => (hg x).symm
  have : IsFractionRing (Poly k) L :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization coeffs (Poly k) L
  exact from_field k L j a ha

end
end DoubleOctic.ClearDenom

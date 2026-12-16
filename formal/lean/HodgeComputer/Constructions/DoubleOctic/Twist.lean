import HodgeComputer.Constructions.DoubleOctic.Seed

/-!
# Normalized symbols modulo twisted divergence

The same logarithmic correction in every direction makes the parameter
and spatial operators commute. We work directly with rational functions.
Only their classes modulo the sum of the four spatial images are used.
Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Twist

open MvPolynomial ResidueCalculus DoubleOctic.SeedRelation DoubleOctic.Directions DoubleOctic.Euler
  DoubleOctic.Seed DoubleOctic.Slice DoubleOctic.Grading DoubleOctic.Presentation DoubleOctic.Rank DoubleOctic.Separation
noncomputable section

variable {F : Type*} [Field F]

/-- The flat rank-one connection for an inverse square root of H. -/
def op (H : F) (d : Derivation ℤ F F) : F →+ F where
  toFun x := d x - d H * x / (2 * H)
  map_zero' := by simp
  map_add' x y := by rw [map_add, mul_add, add_div]; abel

theorem op_apply (H : F) (d : Derivation ℤ F F) (x : F) :
    op H d x = d x - d H * x / (2 * H) := rfl

theorem op_mul (H : F) (d : Derivation ℤ F F) (a x : F) :
    op H d (a*x) = d a * x + a * op H d x := by
  rw [op_apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul, op_apply]
  ring

theorem commute (H : F) (d e : Derivation ℤ F F) (h : Function.Commute d e) :
    Function.Commute (op H d) (op H e) := by
  intro x
  have hd (D : Derivation ℤ F F) : D 2 = 0 := by simpa using D.map_natCast 2
  simp only [op_apply, map_sub, div_eq_mul_inv, Derivation.leibniz_inv, Derivation.leibniz, smul_eq_mul,
    hd, h H, h x]
  ring

/-- Rising factorial with the normalization fixed at pole zero. -/
def rise (F : Type*) [Field F] : ℕ → F
  | 0 => 1
  | n+1 => rise F n * ((n : F) + 1/2)

theorem rise_ne [CharZero F] (j : ℕ) : rise F j ≠ 0 := by
  induction j with
  | zero => exact one_ne_zero
  | succ j ih =>
    apply mul_ne_zero ih
    have h : (j : F) + 1/2 = ((↑(2*j+1 : ℕ) : F) / 2) := by
      push_cast
      ring
    rw [h]
    exact div_ne_zero (by exact_mod_cast (by omega : 2*j+1 ≠ 0)) (by norm_num)

theorem d_rise (d : Derivation ℤ F F) (j : ℕ) : d (rise F j) = 0 := by
  have hd : d 2 = 0 := by simpa using d.map_natCast 2
  induction j with
  | zero => exact d.map_one_eq_zero
  | succ j ih =>
    simp [rise, Derivation.leibniz, ih, Derivation.leibniz_inv, hd]

/-- Normalized representative of a pole of order j. -/
def symb (H : F) (j : ℕ) (P : F) : F := rise F j * P / H ^ j

theorem op_symb [CharZero F] {H : F} (hH : H ≠ 0) (d : Derivation ℤ F F) (j : ℕ) (P : F) :
    op H d (symb H j P) = symb H j (d P) - symb H (j+1) (P * d H) := by
  have he : H ^ j * d H * (j : F) = H * d (H^j) := by
    rcases j with _ | j
    · simp
    · rw [Derivation.leibniz_pow, Nat.succ_sub_one, smul_eq_mul, nsmul_eq_mul, pow_succ]
      ring
  rw [op_apply, symb, Derivation.leibniz_div, Derivation.leibniz, d_rise,
    symb, symb, rise, pow_succ]
  simp only [smul_eq_mul, mul_zero, add_zero]
  field_simp
  linear_combination (2 * rise F j * P * H * H ^ j) * he

variable (K : Type) [Field K] [Algebra (Poly K) F] [IsFractionRing (Poly K) F]

def Exact (H x : F) : Prop :=
  ∃ w : Fin 4 → F, (∑ i, op H (dx K F i) (w i)) = x

variable {K} {H x y : F}

theorem exact_zero : Exact K H 0 := ⟨0, by simp⟩

theorem Exact.add (hx : Exact K H x) (hy : Exact K H y) : Exact K H (x + y) := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  exact ⟨u+v, by simp [Finset.sum_add_distrib]⟩

theorem Exact.neg (hx : Exact K H x) : Exact K H (-x) := by
  obtain ⟨u, rfl⟩ := hx
  exact ⟨-u, by simp⟩

theorem Exact.sub (hx : Exact K H x) (hy : Exact K H y) : Exact K H (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem exact_sum {ι : Type*} (s : Finset ι) {f : ι → F}
    (h : ∀ i ∈ s, Exact K H (f i)) : Exact K H (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact exact_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun k hk => h _ (Finset.mem_insert_of_mem hk))

theorem exact_one (i : Fin 4) (x : F) : Exact K H (op H (dx K F i) x) := by
  refine ⟨Pi.single i x, ?_⟩
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _), Pi.single_eq_same]
  intro j _ hn
  rw [Pi.single_eq_of_ne hn, map_zero]

theorem Exact.apply (hx : Exact K H x) (d : Derivation ℤ F F)
    (h : ∀ i, Function.Commute d (dx K F i)) : Exact K H (op H d x) := by
  obtain ⟨w, rfl⟩ := hx
  refine ⟨fun i => op H d (w i), ?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => (commute _ _ _ (h i) _).symm

theorem Exact.scale (hx : Exact K H x) (c : F) (hc : ∀ i, dx K F i c = 0) :
    Exact K H (c*x) := by
  obtain ⟨w, rfl⟩ := hx
  refine ⟨fun i => c * w i, ?_⟩
  simp only [op_mul, hc, zero_mul, zero_add, Finset.mul_sum]

theorem exact_iff : Exact K H x ↔
    ∃ w : Fin 4 → F, (∑ i, dx K F i (w i)) - (∑ i, dx K F i H * w i) / (2 * H) = x := by
  simp only [Exact, op_apply, Finset.sum_sub_distrib, ← Finset.sum_div]

/-- Spatially constant elements of the rational function field. -/
def inc (F : Type*) [Field F] [Algebra (Poly K) F] : K →+* F :=
  (algebraMap (Poly K) F).comp C

@[simp] theorem dx_inc (c : K) (i : Fin 4) : dx K F i (inc F c) = 0 := by
  simp [inc]

theorem Exact.mul (hx : Exact K H x) (c : K) : Exact K H (inc F c * x) :=
  hx.scale _ (dx_inc c)

theorem Exact.cancel (hx : Exact K H (inc F (K := K) 1 * x)) : Exact K H x := by
  simpa using hx

theorem Exact.unscale (c : K) (hc : c ≠ 0) (hx : Exact K H (inc F c * x)) : Exact K H x := by
  have h := hx.mul c⁻¹
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at h

/-- The rational realization of a polynomial numerator at a specified pole. -/
def letter (H : F) (j : ℕ) : Poly K →+ F where
  toFun p := symb H j (algebraMap (Poly K) F p)
  map_zero' := by simp [symb]
  map_add' p q := by simp [symb, mul_add, add_div]

omit [IsFractionRing (Poly K) F] in
theorem letter_apply (j : ℕ) (p : Poly K) :
    letter H j p = symb H j (algebraMap (Poly K) F p) := rfl

omit [IsFractionRing (Poly K) F] in
theorem letter_smul (j : ℕ) (c : K) (p : Poly K) :
    letter H j (c • p) = inc F c * letter H j p := by
  rw [letter_apply, letter_apply, smul_eq_C_mul, map_mul, symb, symb, inc, RingHom.comp_apply]
  ring

omit [IsFractionRing (Poly K) F] in
theorem letter_monomial (j : ℕ) (c : K) (a : Exp) :
    letter H j (monomial a c) = inc F c * letter H j (monomial a (1 : K)) := by
  rw [← letter_smul, smul_monomial, smul_eq_mul, mul_one]

theorem lower [CharZero F] {f : Poly K} (h : H = algebraMap (Poly K) F f) (hH : H ≠ 0)
    (j : ℕ) (i : Fin 4) (B : Poly K) :
    Exact K H (letter H (j+1) (B * partialD K i f) - letter H j (partialD K i B)) := by
  subst H
  have he := (exact_one (K := K) (H := algebraMap (Poly K) F f) i
    (symb (algebraMap (Poly K) F f) j (algebraMap (Poly K) F B))).neg
  rw [op_symb hH, dx_map, dx_map, neg_sub, ← map_mul] at he
  exact he

/-- Extend a parameter derivative by fixing all spatial coordinates. -/
def param (F : Type*) [Field F] [Algebra (Poly K) F] [IsFractionRing (Poly K) F]
    (d : Derivation ℤ K K) : Derivation ℤ F F :=
  extendRingDerivation (vertical d (σ := Fin 4))

theorem param_dx (d : Derivation ℤ K K) (i : Fin 4) :
    Function.Commute (param F d) (dx K F i) :=
  extendRingDerivation_commute (vertical d) (integerPartial i) (vertical_commute d i)

theorem param_letter [CharZero F] {f : Poly K} (h : H = algebraMap (Poly K) F f) (hH : H ≠ 0)
    (d : Derivation ℤ K K) (j : ℕ) (P : Poly K) :
    op H (param F d) (letter H j P) =
      letter H j (vertical d P) - letter H (j+1) (P * vertical d f) := by
  subst H
  have he (p : Poly K) : param F d (algebraMap (Poly K) F p) =
      algebraMap (Poly K) F (vertical d p) :=
    extendRingDerivation_apply (P := Poly K) (L := F) (vertical d) p
  rw [letter_apply, op_symb hH, he, he, ← map_mul]
  rfl

section Universal

variable [Algebra (MvPolynomial Base ℚ) K] [IsFractionRing (MvPolynomial Base ℚ) K]
  [CharZero K]

def generic (K : Type) (F : Type*) [Field K] [Field F] [Algebra (MvPolynomial Base ℚ) K]
    [Algebra (Poly K) F] : F := algebraMap (Poly K) F (oct K)

theorem generic_ne : generic K F ≠ 0 := by
  have h := DoubleOctic.Family.at_zero (DoubleOctic.Differential.free (ι := Base) (F := K))
  have h0 : DoubleOctic.Normal.fermat ℚ ≠ 0 := by
    intro he
    have hx := DoubleOctic.Normal.fermat_partial (K := ℚ) 0
    rw [he, map_zero] at hx
    exact (pow_ne_zero 7 (X_ne_zero _)) hx.symm
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
    (DoubleOctic.Specializes.Test.poly_nonzero _ h h0)

theorem seed_exact : ∃ G : Poly K, Pure (16, 1) G ∧ G ∉ gradient (oct K) ∧
    Exact K (generic K F) (letter (generic K F) 2 G) := by
  obtain ⟨G, w, hp, hg, hw⟩ := first_relation (K := K) (F := F)
  refine ⟨G, hp, hg, ?_⟩
  have he : Exact K (generic K F)
      (algebraMap (Poly K) F G / generic K F ^ 2) := exact_iff.mpr ⟨w, hw⟩
  rw [letter_apply, symb, mul_div_assoc]
  exact he.scale _ fun i => d_rise _ _

end Universal
end
end DoubleOctic.Twist

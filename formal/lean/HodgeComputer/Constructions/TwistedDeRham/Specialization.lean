import HodgeComputer.Constructions.TwistedDeRham.Connection
import HodgeComputer.Constructions.ResidueCalculus.FiniteDifferentials

/-!
# Unconditional singular specialization along a rational line

For any characteristic-zero field `B` with derivations `D : ι → Derivation ℤ B B`,
any rational twist `α : ℚ`, and any `H(s)` over `L = FractionRing B[X]` regular
at `s = 0` with nonzero specialization `H(0) = h ≠ 0`, a twisted-divergence
primitive over `L` specializes unconditionally to a twisted-divergence primitive
at `h` over `B`, even when `h` is singular or reducible and the generic primitive
has an arbitrary pole at `s = 0`.
-/

set_option autoImplicit false

namespace TwistedDeRham.Specialization

open Polynomial ResidueCalculus TwistedDeRham
noncomputable section

variable {B L : Type*} [Field B] [Field L] [Algebra B[X] L] [IsFractionRing B[X] L]

/-- Regularity at `s = 0` in `L = FractionRing B[X]`, recording the specialized value `b : B`. -/
def At (x : L) (b : B) : Prop :=
  ∃ n d : B[X], constantCoeff d ≠ 0 ∧
    x = algebraMap B[X] L n / algebraMap B[X] L d ∧ b = constantCoeff n / constantCoeff d

theorem unit (L : Type*) [Field L] [Algebra B[X] L] [IsFractionRing B[X] L]
    {d : B[X]} (hd : constantCoeff d ≠ 0) : algebraMap B[X] L d ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective B[X] L)).mpr fun h => hd (by rw [h, map_zero])

variable {x y H : L} {b c h : B}

omit [IsFractionRing B[X] L] in
theorem At.polynomial (L : Type*) [Field L] [Algebra B[X] L] (n : B[X]) :
    At (algebraMap B[X] L n) (constantCoeff n) :=
  ⟨n, 1, by simp, by simp, by simp⟩

theorem At.add (hx : At x b) (hy : At y c) : At (x + y) (b + c) := by
  obtain ⟨n, d, hd, rfl, rfl⟩ := hx
  obtain ⟨m, e, he, rfl, rfl⟩ := hy
  refine ⟨n * e + d * m, d * e, by rw [map_mul]; exact mul_ne_zero hd he, ?_, ?_⟩
  · rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ (unit L hd) (unit L he)]
  · rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hd he]

omit [IsFractionRing B[X] L] in
theorem At.mul (hx : At x b) (hy : At y c) : At (x * y) (b * c) := by
  obtain ⟨n, d, hd, rfl, rfl⟩ := hx
  obtain ⟨m, e, he, rfl, rfl⟩ := hy
  refine ⟨n * m, d * e, by rw [map_mul]; exact mul_ne_zero hd he, ?_, ?_⟩ <;>
    rw [map_mul, map_mul, div_mul_div_comm]

omit [IsFractionRing B[X] L] in
theorem At.inv (hx : At x b) (hb : b ≠ 0) : At x⁻¹ b⁻¹ := by
  obtain ⟨n, d, hd, rfl, rfl⟩ := hx
  exact ⟨d, n, fun he => hb (by rw [he, zero_div]), inv_div _ _, inv_div _ _⟩

omit [IsFractionRing B[X] L] in
theorem At.div (hx : At x b) (hy : At y c) (hc : c ≠ 0) : At (x / y) (b / c) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact hx.mul (hy.inv hc)

omit [IsFractionRing B[X] L] in
theorem At.neg (hx : At x b) : At (-x) (-b) := by
  obtain ⟨n, d, hd, rfl, rfl⟩ := hx
  exact ⟨-n, d, hd, by rw [map_neg, neg_div], by rw [map_neg, neg_div]⟩

theorem At.sub (hx : At x b) (hy : At y c) : At (x - y) (b - c) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact hx.add hy.neg

omit [IsFractionRing B[X] L] in
theorem At.nat (n : ℕ) : At (n : L) (n : B) := by
  simpa only [map_natCast] using At.polynomial L (n : B[X])

omit [IsFractionRing B[X] L] in
theorem At.int (n : ℤ) : At (n : L) (n : B) := by
  simpa only [map_intCast] using At.polynomial L (n : B[X])

omit [IsFractionRing B[X] L] in
theorem At.rat [CharZero B] (α : ℚ) : At (α : L) (α : B) := by
  rw [Rat.cast_def, Rat.cast_def]
  exact (At.int (B := B) (L := L) α.num).div (At.nat (B := B) (L := L) α.den)
    (Nat.cast_ne_zero.mpr α.den_nz)

omit [IsFractionRing B[X] L] in
theorem At.pow (hx : At x b) (n : ℕ) : At (x ^ n) (b ^ n) := by
  induction n with
  | zero => simpa using (At.nat (B := B) (L := L) 1)
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hx

theorem At.sum {ι : Type*} (s : Finset ι) {f : ι → L} {g : ι → B}
    (hf : ∀ i, At (f i) (g i)) : At (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (At.nat (B := B) (L := L) 0)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hf i).add ih

theorem At.zero (hx : At (0 : L) b) : b = 0 := by
  obtain ⟨n, d, hd, he, rfl⟩ := hx
  have hn : n = 0 := (map_eq_zero_iff _ (IsFractionRing.injective B[X] L)).mp
    ((div_eq_zero_iff.mp he.symm).resolve_right (unit L hd))
  rw [hn, map_zero, zero_div]

theorem At.unique (hx : At x b) (hy : At x c) : b = c := by
  have hz := hx.sub hy
  rw [sub_self] at hz
  exact sub_eq_zero.mp hz.zero

variable (B L)

/-- The line parameter `s = X` in `L = FractionRing B[X]`. -/
def s : L := algebraMap B[X] L X

/-- Spatial derivation on `L = FractionRing B[X]` acting coefficientwise on `B[X]`. -/
def space (D : Derivation ℤ B B) : Derivation ℤ L L :=
  extendRingDerivation (coefficientPolynomialDerivation D)

/-- Parameter derivation `∂_s` on `L = FractionRing B[X]`. -/
def time : Derivation ℤ L L :=
  extendRingDerivation (timePolynomialDerivation (E := B))

theorem time_s : time B L (s B L) = 1 := by
  exact (extendRingDerivation_apply (L := L) (P := B[X])
    (timePolynomialDerivation (E := B)) X).trans (by
      change algebraMap B[X] L (derivative X) = 1
      rw [derivative_X, map_one])

theorem space_s (D : Derivation ℤ B B) : space B L D (s B L) = 0 := by
  exact (extendRingDerivation_apply (L := L) (P := B[X]) (coefficientPolynomialDerivation D) X).trans
    ((congrArg (algebraMap B[X] L) (coefficientPolynomialDerivation_X D)).trans (map_zero _))

theorem commute (D : Derivation ℤ B B) : Function.Commute (time B L) (space B L D) :=
  extendRingDerivation_commute _ _ (time_coefficientPolynomialDerivation_commute D)

omit [IsFractionRing B[X] L] in
theorem at_s : At (s B L) (0 : B) := by
  simpa [s, constantCoeff_apply] using At.polynomial L (X : B[X])

variable {B L}

theorem regularize {ι : Type*} [Finite ι] (w : ι → L) :
    ∃ m : ℕ, ∀ i, ∃ a : B, At (s B L ^ m * w i) a := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors B[X]) w
  obtain ⟨q, hq, hu⟩ := d.val.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    (mem_nonZeroDivisors_iff_ne_zero.mp d.property) 0
  rw [map_zero, sub_zero] at hq hu
  rw [X_dvd_iff, ← constantCoeff_apply] at hu
  refine ⟨rootMultiplicity 0 d.val, fun i => ?_⟩
  obtain ⟨n, hn⟩ := hd i
  rw [Algebra.smul_def, hq, map_mul, map_pow] at hn
  refine ⟨_, n, q, hu, ?_, rfl⟩
  rw [eq_div_iff (unit L hu), hn, s, mul_right_comm]

theorem At.differentiate (D : Derivation ℤ B[X] B[X]) (n d : B[X])
    (hd : constantCoeff d ≠ 0) :
    At (extendRingDerivation D (algebraMap B[X] L n / algebraMap B[X] L d))
      ((constantCoeff d)⁻¹ ^ 2 *
        (constantCoeff d * constantCoeff (D n) - constantCoeff n * constantCoeff (D d))) := by
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    extendRingDerivation_apply (P := B[X]) (L := L) D n,
    extendRingDerivation_apply (P := B[X]) (L := L) D d]
  have hn := At.polynomial L n
  have he := At.polynomial L d
  exact ((he.inv hd).pow 2).mul ((he.mul (At.polynomial L (D n))).sub
    (hn.mul (At.polynomial L (D d))))

theorem At.spatial (hx : At x b) (D : Derivation ℤ B B) :
    At (space B L D x) (D b) := by
  obtain ⟨n, d, hd, rfl, rfl⟩ := hx
  rw [Derivation.leibniz_div D, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  exact At.differentiate (L := L) (coefficientPolynomialDerivation D) n d hd

theorem At.parameter (hx : At x b) : ∃ c : B, At (time B L x) c := by
  obtain ⟨n, d, hd, rfl, rfl⟩ := hx
  exact ⟨_, At.differentiate (timePolynomialDerivation (E := B)) _ _ hd⟩

section Removal

variable [CharZero B] {ι : Type*} [Fintype ι] {α : ℚ} {D : ι → Derivation ℤ B B}

theorem At.twisted (α : ℚ) (hx : At x b) (hH : At H h) (hh : h ≠ 0) (D : Derivation ℤ B B) :
    At (op α H (space B L D) x) (op α h D b) := by
  exact (hx.spatial D).sub ((((At.rat (B := B) (L := L) α).mul (hH.spatial D)).mul hx).div hH hh)

theorem At.twisted_time (α : ℚ) (hx : At x b) (hH : At H h) (hh : h ≠ 0) :
    ∃ c : B, At (op α H (time B L) x) c := by
  obtain ⟨v, hv⟩ := hx.parameter
  obtain ⟨u, hu⟩ := hH.parameter
  exact ⟨_, hv.sub ((((At.rat (B := B) (L := L) α).mul hu).mul hx).div hH hh)⟩

omit [CharZero B] in
theorem lower (α : ℚ) (n : ℕ) (H y : L) :
    op α H (time B L) (s B L ^ (n + 1) * y) =
      s B L ^ n * (((n + 1 : ℕ) : L) * y + s B L * op α H (time B L) y) := by
  rw [op_mul, Derivation.leibniz_pow, time_s, Nat.add_sub_cancel, smul_eq_mul,
    mul_one, nsmul_eq_mul, pow_succ]
  ring

/-- Iterated twisted parameter differentiation lowers a vanishing order `s^n` one step at a time. -/
theorem remove (hH : At H h) (hh : h ≠ 0)
    (n : ℕ) (hy : At y b) (w : ι → L) (hw : ∀ i, ∃ c : B, At (w i) c)
    (he : ∑ i, op α H (space B L (D i)) (w i) = s B L ^ n * y) :
    TwistedExact α D h b := by
  induction n generalizing y b w with
  | zero =>
    rw [pow_zero, one_mul] at he
    choose v hv using hw
    have hz := At.sum Finset.univ (fun i => (hv i).twisted α hH hh (D i))
    rw [he] at hz
    exact ⟨v, hz.unique hy⟩
  | succ n ih =>
    let t := op α H (time B L)
    have ht (i : ι) : ∃ c : B, At (t (w i)) c := by
      obtain ⟨c, hc⟩ := hw i
      exact hc.twisted_time α hH hh
    have hc (i : ι) :
        t (op α H (space B L (D i)) (w i)) = op α H (space B L (D i)) (t (w i)) :=
      TwistedDeRham.commute α H _ _ (Specialization.commute B L (D i)) _
    have hp := congrArg t he
    rw [map_sum] at hp
    simp_rw [hc] at hp
    rw [show t (s B L ^ (n + 1) * y) = _ from lower (B := B) α n H y] at hp
    obtain ⟨c, hd⟩ := hy.twisted_time α hH hh
    have hy' := ((At.nat (L := L) (B := B) (n + 1)).mul hy).add ((at_s B L).mul hd)
    rw [zero_mul, add_zero] at hy'
    exact TwistedExact.cancel_nat (Nat.succ_ne_zero n) (ih hy' _ ht hp)

/-- Unconditional singular specialization theorem: any twisted-divergence primitive
over `L = FractionRing B[X]` specializes at `s = 0` whenever `H(0) = h ≠ 0`, with
no smoothness or squarefreeness assumption on `h`. -/
theorem specialize (hH : At H h) (hh : h ≠ 0) (hy : At y b)
    (hs : TwistedExact α (fun i => space B L (D i)) H y) :
    TwistedExact α D h b := by
  obtain ⟨w, hw⟩ := hs
  obtain ⟨n, hn⟩ := regularize (B := B) w
  refine remove hH hh n hy _ hn ?_
  have hd (i : ι) : space B L (D i) (s B L ^ n) = 0 := by
    rw [Derivation.leibniz_pow, space_s, smul_zero, smul_zero]
  simp only [op_mul, hd, zero_mul, zero_add, ← Finset.mul_sum, hw]

end Removal

end

end TwistedDeRham.Specialization

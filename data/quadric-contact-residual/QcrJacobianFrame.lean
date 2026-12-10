import Proposal.QcrMonomials
import Proposal.QcrSymbols
import Proposal.QcrFermatPcurv
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Tactic

/-! # Integral Jacobian frames for the paired-exchange character sector -/

set_option autoImplicit false
noncomputable section

namespace QcrJacobianFrame

open MvPolynomial Matrix QcrMonomials QcrSymbols
open scoped BigOperators

section LocalizedDerivations

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
variable [Algebra ℤ R] [Algebra ℤ S] [Algebra ℤ T] [Algebra R S]

private def locRep (M : Submonoid R) [IsLocalization M S] (z : S) : R × M :=
  Classical.choose (IsLocalization.surj M z)

omit [Algebra ℤ R] [Algebra ℤ S] in
private theorem locRep_spec (M : Submonoid R) [IsLocalization M S] (z : S) :
    z * algebraMap R S ((locRep M z).2 : R) = algebraMap R S (locRep M z).1 :=
  Classical.choose_spec (IsLocalization.surj M z)

private def quotDFun (M : Submonoid R) [IsLocalization M S]
    (D : Derivation ℤ R R) (z : S) : S :=
  let a := (locRep M z).1
  let s := (locRep M z).2
  let u := (IsLocalization.map_units S s).unit
  (algebraMap R S (D a) * algebraMap R S (s : R) -
    algebraMap R S a * algebraMap R S (D (s : R))) * (↑u⁻¹ : S) ^ 2

omit [Algebra ℤ S] in
private theorem quotDFun_spec (M : Submonoid R) [IsLocalization M S]
    (D : Derivation ℤ R R) (z : S) (b : R) (t : M)
    (hbt : z * algebraMap R S (t : R) = algebraMap R S b) :
    quotDFun M D z * algebraMap R S (t : R) ^ 2 =
      algebraMap R S (D b) * algebraMap R S (t : R) -
        algebraMap R S b * algebraMap R S (D (t : R)) := by
  let a := (locRep M z).1
  let s := (locRep M z).2
  let ι := algebraMap R S
  have hs : z * ι (s : R) = ι a := locRep_spec M z
  have hbt' : z * ι (t : R) = ι b := hbt
  have h1_mul : ι (a * (t : R)) = ι (b * (s : R)) := by
    simp only [map_mul, ← hs, ← hbt']; ring
  obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists M S).mp h1_mul
  have hdu := congrArg (fun r => ι (D r)) hu
  simp only [D.leibniz, map_add, map_mul, smul_eq_mul] at hdu
  have h1 : ι a * ι (t : R) = ι b * ι (s : R) := by
    simpa only [map_mul] using h1_mul
  have hdu' : ι (u : R) * (ι (D a) * ι (t : R) + ι a * ι (D (t : R))) =
      ι (u : R) * (ι (D b) * ι (s : R) + ι b * ι (D (s : R))) := by
    have hcancel : ι (D (u : R)) * (ι a * ι (t : R)) = ι (D (u : R)) * (ι b * ι (s : R)) := by
      rw [h1]
    linear_combination hdu - hcancel
  have h2 : ι (D a) * ι (t : R) + ι a * ι (D (t : R)) =
      ι (D b) * ι (s : R) + ι b * ι (D (s : R)) :=
    (IsLocalization.map_units S u).mul_left_cancel hdu'
  have hus : IsUnit (ι (s : R) ^ 2) := (IsLocalization.map_units S s).pow 2
  apply hus.mul_right_cancel
  have hinv : (↑(IsLocalization.map_units S s).unit⁻¹ : S) * ι (s : R) = 1 :=
    (IsLocalization.map_units S s).unit.inv_mul
  have hlhs : quotDFun M D z * ι (t : R) ^ 2 * ι (s : R) ^ 2 =
      (ι (D a) * ι (s : R) - ι a * ι (D (s : R))) * ι (t : R) ^ 2 := by
    change ((ι (D a) * ι (s : R) - ι a * ι (D (s : R))) *
        (↑(IsLocalization.map_units S s).unit⁻¹ : S) ^ 2) * ι (t : R) ^ 2 * ι (s : R) ^ 2 = _
    calc
      _ = (ι (D a) * ι (s : R) - ι a * ι (D (s : R))) *
            ((↑(IsLocalization.map_units S s).unit⁻¹ : S) * ι (s : R)) ^ 2 *
              ι (t : R) ^ 2 := by ring
      _ = _ := by rw [hinv, one_pow, mul_one]
  rw [hlhs]
  linear_combination ι (s : R) * ι (t : R) * h2 -
    (ι (t : R) * ι (D (s : R)) + ι (s : R) * ι (D (t : R))) * h1

omit [Algebra ℤ S] in
private theorem quotDFun_algebraMap (M : Submonoid R) [IsLocalization M S]
    (D : Derivation ℤ R R) (a : R) :
    quotDFun M D (algebraMap R S a) = algebraMap R S (D a) := by
  have h := quotDFun_spec M D (algebraMap R S a) a 1 (by simp)
  simpa only [Submonoid.coe_one, map_one, one_pow, mul_one, Derivation.map_one_eq_zero,
    map_zero, mul_zero, sub_zero] using h

omit [Algebra ℤ S] in
private theorem quotDFun_add (M : Submonoid R) [IsLocalization M S]
    (D : Derivation ℤ R R) (x y : S) :
    quotDFun M D (x + y) = quotDFun M D x + quotDFun M D y := by
  obtain ⟨⟨a, s⟩, hx⟩ := IsLocalization.surj M x
  obtain ⟨⟨b, t⟩, hy⟩ := IsLocalization.surj M y
  let ι := algebraMap R S
  have hxy : (x + y) * ι ((s * t : M) : R) = ι (a * (t : R) + b * (s : R)) := by
    simp only [Submonoid.coe_mul, map_add, map_mul]
    calc
      (x + y) * (ι (s : R) * ι (t : R)) =
          (x * ι (s : R)) * ι (t : R) + (y * ι (t : R)) * ι (s : R) := by ring
      _ = ι a * ι (t : R) + ι b * ι (s : R) := by rw [hx, hy]
  have hu : IsUnit (ι (s : R) ^ 2 * ι (t : R) ^ 2) :=
    ((IsLocalization.map_units S s).pow 2).mul ((IsLocalization.map_units S t).pow 2)
  apply hu.mul_right_cancel
  have h1 := quotDFun_spec M D (x + y) (a * (t : R) + b * (s : R)) (s * t) hxy
  have h2 := quotDFun_spec M D x a s hx
  have h3 := quotDFun_spec M D y b t hy
  simp only [Submonoid.coe_mul, map_add, map_mul, D.leibniz, smul_eq_mul] at h1
  calc
    quotDFun M D (x + y) * (ι (s : R) ^ 2 * ι (t : R) ^ 2) =
        quotDFun M D (x + y) * (ι (s : R) * ι (t : R)) ^ 2 := by ring
    _ = (ι a * ι (D (t : R)) + ι (t : R) * ι (D a) + (ι b * ι (D (s : R)) + ι (s : R) * ι (D b))) *
          (ι (s : R) * ι (t : R)) -
        (ι a * ι (t : R) + ι b * ι (s : R)) *
          (ι (s : R) * ι (D (t : R)) + ι (t : R) * ι (D (s : R))) := h1
    _ = (ι (D a) * ι (s : R) - ι a * ι (D (s : R))) * ι (t : R) ^ 2 +
        (ι (D b) * ι (t : R) - ι b * ι (D (t : R))) * ι (s : R) ^ 2 := by ring
    _ = (quotDFun M D x * ι (s : R) ^ 2) * ι (t : R) ^ 2 +
        (quotDFun M D y * ι (t : R) ^ 2) * ι (s : R) ^ 2 := by rw [h2, h3]
    _ = (quotDFun M D x + quotDFun M D y) * (ι (s : R) ^ 2 * ι (t : R) ^ 2) := by ring

omit [Algebra ℤ S] in
private theorem quotDFun_mul (M : Submonoid R) [IsLocalization M S]
    (D : Derivation ℤ R R) (x y : S) :
    quotDFun M D (x * y) = x • quotDFun M D y + y • quotDFun M D x := by
  obtain ⟨⟨a, s⟩, hx⟩ := IsLocalization.surj M x
  obtain ⟨⟨b, t⟩, hy⟩ := IsLocalization.surj M y
  let ι := algebraMap R S
  have hxy : (x * y) * ι ((s * t : M) : R) = ι (a * b) := by
    simp only [Submonoid.coe_mul, map_mul]
    calc
      x * y * (ι (s : R) * ι (t : R)) = (x * ι (s : R)) * (y * ι (t : R)) := by ring
      _ = ι a * ι b := by rw [hx, hy]
  have hu : IsUnit (ι (s : R) ^ 2 * ι (t : R) ^ 2) :=
    ((IsLocalization.map_units S s).pow 2).mul ((IsLocalization.map_units S t).pow 2)
  apply hu.mul_right_cancel
  have h1 := quotDFun_spec M D (x * y) (a * b) (s * t) hxy
  have h2 := quotDFun_spec M D x a s hx
  have h3 := quotDFun_spec M D y b t hy
  simp only [Submonoid.coe_mul, map_add, map_mul, D.leibniz, smul_eq_mul] at h1
  simp only [smul_eq_mul]
  calc
    quotDFun M D (x * y) * (ι (s : R) ^ 2 * ι (t : R) ^ 2) =
        quotDFun M D (x * y) * (ι (s : R) * ι (t : R)) ^ 2 := by ring
    _ = (ι a * ι (D b) + ι b * ι (D a)) * (ι (s : R) * ι (t : R)) -
        ι a * ι b * (ι (s : R) * ι (D (t : R)) + ι (t : R) * ι (D (s : R))) := h1
    _ = (ι a * ι (s : R)) * (ι (D b) * ι (t : R) - ι b * ι (D (t : R))) +
        (ι b * ι (t : R)) * (ι (D a) * ι (s : R) - ι a * ι (D (s : R))) := by ring
    _ = (x * ι (s : R) * ι (s : R)) * (quotDFun M D y * ι (t : R) ^ 2) +
        (y * ι (t : R) * ι (t : R)) * (quotDFun M D x * ι (s : R) ^ 2) := by rw [hx, hy, h2, h3]
    _ = (x * quotDFun M D y + y * quotDFun M D x) * (ι (s : R) ^ 2 * ι (t : R) ^ 2) := by ring

/-- Extension of any `ℤ`-derivation `D : Derivation ℤ R R` across an arbitrary localization
`IsLocalization M S` (valid without integral-domain assumptions). -/
def localizedDerivation (M : Submonoid R) [IsLocalization M S]
    (D : Derivation ℤ R R) : Derivation ℤ S S :=
  mkIntDeriv
    { toFun := quotDFun M D
      map_zero' := by
        simpa only [map_zero] using quotDFun_algebraMap (S := S) M D 0
      map_add' := quotDFun_add M D }
    (by
      change quotDFun M D 1 = 0
      simpa only [map_one, Derivation.map_one_eq_zero, map_zero] using
        quotDFun_algebraMap (S := S) M D 1)
    (quotDFun_mul M D)

@[simp] theorem localizedDerivation_algebraMap (M : Submonoid R) [IsLocalization M S]
    (D : Derivation ℤ R R) (a : R) :
    localizedDerivation M D (algebraMap R S a) = algebraMap R S (D a) :=
  quotDFun_algebraMap M D a

omit [Algebra ℤ R] in
/-- Any ring homomorphism intertwining two derivations on the base ring intertwines them
on the entire localization. -/
theorem derivation_commutes_of_algebraMap (M : Submonoid R) [IsLocalization M S]
    (D : Derivation ℤ S S) (E : Derivation ℤ T T) (φ : S →+* T)
    (h : ∀ a : R, E (φ (algebraMap R S a)) = φ (D (algebraMap R S a))) (z : S) :
    E (φ z) = φ (D z) := by
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj M z
  have h1 := congrArg (fun x => E (φ x)) hs
  have h2 := congrArg (fun x => φ (D x)) hs
  simp only [map_mul, E.leibniz, D.leibniz, map_add, smul_eq_mul, h] at h1 h2
  have heq : φ (algebraMap R S (s : R)) * E (φ z) = φ (algebraMap R S (s : R)) * φ (D z) := by
    linear_combination h1 - h2
  exact ((IsLocalization.map_units S s).map φ).mul_left_cancel heq

end LocalizedDerivations

/-- Canonical orbit representatives in the required character sector. -/
abbrev Index (n : ℕ) :=
  {t : Fin 6 → Fin (n + 1) //
    totalDeg (fun i ↦ (t i).val) = n ∧
    yParity (fun i ↦ (t i).val) = 1 ∧
    pairedEven (fun i ↦ (t i).val) ∧
    canonical (fun i ↦ (t i).val) = (fun i ↦ (t i).val)}

noncomputable instance (n : ℕ) : Fintype (Index n) := Fintype.ofFinite _

def tuple {n : ℕ} (e : Index n) : Tuple := fun i ↦ (e.val i).val

def exp {n : ℕ} (e : Index n) : Exp := toExp (tuple e)

theorem tuple_injective {n : ℕ} : Function.Injective (tuple (n := n)) := by
  intro a b h
  apply Subtype.ext
  funext i
  exact Fin.ext (congrFun h i)

theorem exp_injective {n : ℕ} : Function.Injective (exp (n := n)) :=
  toExp_injective.comp tuple_injective

def Standard {n : ℕ} (e : Index n) : Prop := ∀ i, tuple e i < 5

/-- Number of coordinates contributing a Jacobian generator. -/
def largeCount (t : Tuple) : ℕ := ∑ i : Fin 6, if 5 ≤ t i then 1 else 0

private theorem largeCount_sw0 (t : Tuple) : largeCount (sw0 t) = largeCount t := by
  have h (i : Fin 6) : sw0 t i = t ((Equiv.swap (0 : Fin 6) 3) i) := by
    fin_cases i <;> rfl
  simp only [largeCount, h]
  exact Equiv.sum_comp (Equiv.swap (0 : Fin 6) 3) (fun i ↦ if 5 ≤ t i then 1 else 0)

private theorem largeCount_sw1 (t : Tuple) : largeCount (sw1 t) = largeCount t := by
  have h (i : Fin 6) : sw1 t i = t ((Equiv.swap (1 : Fin 6) 4) i) := by
    fin_cases i <;> rfl
  simp only [largeCount, h]
  exact Equiv.sum_comp (Equiv.swap (1 : Fin 6) 4) (fun i ↦ if 5 ≤ t i then 1 else 0)

private theorem largeCount_orbit {t a : Tuple} (ha : a ∈ orbitFinset t) :
    largeCount a = largeCount t := by
  simp only [orbitFinset, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · rfl
  · exact largeCount_sw0 t
  · exact largeCount_sw1 t
  · rw [largeCount_sw0, largeCount_sw1]

/-- Standard columns are scaled by six. Nonstandard columns sum over all large coordinates,
so the construction respects both exchanges and has integral coefficients. -/
def column (R : Type*) [CommRing R] {n : ℕ} (e : Index n) :
    MvPolynomial (Fin 6) (MvPolynomial (Fin 40) R) := by
  classical
  exact if Standard e then 6 * orbitPoly _ (tuple e) else
    ∑ a ∈ orbitFinset (tuple e), ∑ i : Fin 6,
      if 5 ≤ a i then
        monomial (toExp a - Finsupp.single i 5) 1 * pderiv i (universalF R)
      else 0

def diagonal {n : ℕ} (e : Index n) : ℕ := by
  classical
  exact if Standard e then 6 else 6 * largeCount (tuple e)

private theorem pderiv_fermatF (R : Type*) [CommRing R] (i : Fin 6) :
    pderiv i (fermatF R) = monomial (Finsupp.single i 5) (6 : R) := by
  simp only [fermatF, map_sum]
  rw [Finset.sum_eq_single i]
  · simp [X_pow_eq_monomial, ← Finsupp.single_tsub]
  · intro j _ hji
    simp [Derivation.leibniz_pow, hji]
  · simp

theorem fermat_column (R : Type*) [CommRing R] {n : ℕ} (e : Index n) :
    map (eval (fermatPoint R)) (column R e) =
      C (diagonal e : R) * orbitPoly R (tuple e) := by
  classical
  unfold column diagonal
  split_ifs with h
  · simp only [map_mul, map_ofNat, orbitPoly_map]
    exact congrArg (· * orbitPoly R (tuple e)) (map_natCast C 6).symm
  · simp only [map_sum, apply_ite, map_mul, map_monomial, map_one, map_zero,
      ← pderiv_map, map_universalF_fermat, pderiv_fermatF]
    have ht (a : Tuple) (i : Fin 6) (hi : 5 ≤ a i) :
        monomial (toExp a - Finsupp.single i 5) (1 : R) *
          monomial (Finsupp.single i 5) (6 : R) = C (6 : R) * monomial (toExp a) 1 := by
      rw [monomial_mul_monomial, one_mul,
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi), C_mul_monomial, mul_one]
    have hterm (a : Tuple) (i : Fin 6) :
        (if 5 ≤ a i then monomial (toExp a - Finsupp.single i 5) (1 : R) *
          monomial (Finsupp.single i 5) (6 : R) else 0) =
        (if 5 ≤ a i then C (6 : R) * monomial (toExp a) 1 else 0) := by
      split_ifs with hi
      · exact ht a i hi
      · rfl
    simp only [hterm]
    have hs (a : Tuple) :
        (∑ i : Fin 6, if 5 ≤ a i then C (6 : R) * monomial (toExp a) 1 else 0) =
          C ((6 * largeCount a : ℕ) : R) * monomial (toExp a) 1 := by
      simp only [largeCount, Nat.cast_mul, Nat.cast_sum, map_mul, map_sum,
        Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> simp
    rw [show (∑ a ∈ orbitFinset (tuple e),
        ∑ i : Fin 6, if 5 ≤ a i then C (6 : R) * monomial (toExp a) 1 else 0) =
        ∑ a ∈ orbitFinset (tuple e),
          C ((6 * largeCount (tuple e) : ℕ) : R) * monomial (toExp a) 1 by
      apply Finset.sum_congr rfl
      intro a ha
      rw [hs, largeCount_orbit ha]]
    rw [← Finset.mul_sum]
    rfl

/-- The integral square Jacobian frame, recorded by coefficients at canonical representatives. -/
def frameMatrix (R : Type*) [CommRing R] (n : ℕ) :
    Matrix (Index n) (Index n) (MvPolynomial (Fin 40) R) :=
  fun i j ↦ (column R j).coeff (exp i)

private theorem coeff_orbit_index (R : Type*) [CommRing R] {n : ℕ} (i j : Index n) :
    (orbitPoly R (tuple j)).coeff (exp i) = if i = j then 1 else 0 := by
  classical
  have hmem : tuple i ∈ orbitFinset (tuple j) ↔ i = j := by
    constructor
    · intro h
      apply tuple_injective
      exact i.property.2.2.2.symm.trans ((canonical_of_mem h).trans j.property.2.2.2)
    · rintro rfl
      simp [orbitFinset]
  simp only [orbitPoly, coeff_sum, coeff_monomial, exp, toExp_injective.eq_iff]
  rw [Finset.sum_ite_eq']
  simp [hmem]

theorem fermat_frameMatrix (R : Type*) [CommRing R] (n : ℕ) :
    (frameMatrix R n).map (eval (fermatPoint R)) =
      Matrix.diagonal (fun e ↦ (diagonal e : R)) := by
  classical
  ext i j
  change eval (fermatPoint R) ((column R j).coeff (exp i)) = _
  rw [← coeff_map, fermat_column, coeff_C_mul, coeff_orbit_index]
  by_cases h : i = j
  · subst j
    simp
  · simp [h]

def frameDet (R : Type*) [CommRing R] (n : ℕ) : MvPolynomial (Fin 40) R :=
  (frameMatrix R n).det

theorem fermat_frameDet (R : Type*) [CommRing R] (n : ℕ) :
    eval (fermatPoint R) (frameDet R n) = ∏ e : Index n, (diagonal e : R) := by
  classical
  rw [frameDet, RingHom.map_det]
  change ((frameMatrix R n).map (eval (fermatPoint R))).det = _
  rw [fermat_frameMatrix, Matrix.det_diagonal]

private theorem largeCount_bound (t : Tuple) : 5 * largeCount t ≤ totalDeg t := by
  have h (i : Fin 6) : 5 * (if 5 ≤ t i then 1 else 0) ≤ t i := by
    split_ifs with hi <;> omega
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 6))) ↦ h i)
  simpa only [← Finset.mul_sum, largeCount, Fin.sum_univ_succ, Fin.sum_univ_zero,
    add_zero, totalDeg, Fin.reduceSucc, add_assoc] using hs

theorem diagonal_bounds {n : ℕ} (hn : n ≤ 24) (e : Index n) :
    6 ≤ diagonal e ∧ diagonal e ≤ 24 := by
  classical
  unfold diagonal
  split_ifs with h
  · omega
  · have hbound := largeCount_bound (tuple e)
    have hd : totalDeg (tuple e) = n := e.property.1
    rw [hd] at hbound
    have hpos : 1 ≤ largeCount (tuple e) := by
      obtain ⟨i, hi⟩ := not_forall.mp h
      have hi' : 5 ≤ tuple e i := by omega
      have hs := Finset.single_le_sum
        (f := fun j : Fin 6 ↦ if 5 ≤ tuple e j then 1 else 0)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      simpa only [largeCount, ite_eq_left hi'] using hs
    omega

theorem diagonal_ne_zero {n : ℕ} (e : Index n) : diagonal e ≠ 0 := by
  classical
  unfold diagonal
  split_ifs with h
  · decide
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have hi' : 5 ≤ tuple e i := by omega
    have hs := Finset.single_le_sum
      (f := fun j : Fin 6 ↦ if 5 ≤ tuple e j then 1 else 0)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hpos : 0 < largeCount (tuple e) := by
      exact lt_of_lt_of_le Nat.zero_lt_one (by simpa only [largeCount, ite_eq_left hi'] using hs)
    exact mul_ne_zero (by decide) (Nat.ne_of_gt hpos)

theorem fermat_frameDet_ne_zero (n : ℕ) :
    eval (fermatPoint ℂ) (frameDet ℂ n) ≠ 0 := by
  classical
  rw [fermat_frameDet]
  exact Finset.prod_ne_zero_iff.mpr fun e _ ↦ Nat.cast_ne_zero.mpr (diagonal_ne_zero e)

theorem fermat_frameDet_mod_ne_zero {p : ℕ} [Fact p.Prime] (hp : 6 < p)
    {n : ℕ} (hn : n ≤ 24) : eval (fermatPoint (ZMod p)) (frameDet (ZMod p) n) ≠ 0 := by
  classical
  rw [fermat_frameDet]
  apply Finset.prod_ne_zero_iff.mpr
  intro e _
  have h6 : (6 : ZMod p) ≠ 0 := by
    exact (ZMod.natCast_eq_zero_iff 6 p).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) hp)
  unfold diagonal
  split_ifs with h
  · exact h6
  · rw [Nat.cast_mul]
    apply mul_ne_zero h6
    have hb := largeCount_bound (tuple e)
    have hd : totalDeg (tuple e) = n := e.property.1
    rw [hd] at hb
    have hpos : largeCount (tuple e) ≠ 0 := by
      have hd := diagonal_ne_zero e
      intro hz
      apply hd
      simp only [diagonal, ite_eq_right h, hz, mul_zero]
    apply (ZMod.natCast_eq_zero_iff _ p).not.mpr
    exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hpos) (by omega)

/-- There is no bounded degree-24 orbit in the odd character sector. -/
theorem no_standard_top (e : Index 24) : ¬ Standard e := by
  intro h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have hd := e.property.1
  have hp := e.property.2.1
  change totalDeg (tuple e) = 24 at hd
  change yParity (tuple e) = 1 at hp
  unfold totalDeg at hd
  unfold yParity at hp
  omega

theorem column_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {n : ℕ} (e : Index n) : map (map φ) (column R e) = column S e := by
  classical
  have hF : map (map φ) (universalF R) = universalF S := by
    simp only [universalF, map_sum, map_mul, map_C, map_X, orbitPoly_map]
  unfold column
  split_ifs with h
  · simp only [map_mul, map_ofNat, orbitPoly_map]
  · simp only [map_sum, apply_ite, map_mul, map_monomial, map_one, map_zero,
      ← pderiv_map, hF]

theorem frameMatrix_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) :
    (frameMatrix R n).map (map φ) = frameMatrix S n := by
  apply Matrix.ext
  intro i j
  change map φ ((column R j).coeff (exp i)) = (column S j).coeff (exp i)
  rw [← coeff_map, column_map]

theorem frameDet_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) :
    map φ (frameDet R n) = frameDet S n := by
  rw [frameDet, RingHom.map_det]
  change ((frameMatrix R n).map (map φ)).det = _
  rw [frameMatrix_map]
  rfl

/-- The multiplier for the `i`th partial in a nonstandard integral frame column. -/
def jacobianMultiplier (R : Type*) [CommRing R] {n : ℕ} (e : Index n) (i : Fin 6) :
    MvPolynomial (Fin 6) (MvPolynomial (Fin 40) R) :=
  ∑ a ∈ orbitFinset (tuple e),
    if 5 ≤ a i then monomial (toExp a - Finsupp.single i 5) 1 else 0

theorem column_jacobian (R : Type*) [CommRing R] {n : ℕ} (e : Index n)
    (h : ¬ Standard e) :
    column R e = ∑ i : Fin 6, jacobianMultiplier R e i * pderiv i (universalF R) := by
  classical
  simp only [column, ite_eq_right h, jacobianMultiplier, Finset.sum_mul,
    ite_mul, zero_mul]
  rw [Finset.sum_comm]

theorem column_mem_jacobian (R : Type*) [CommRing R] {n : ℕ} (e : Index n)
    (h : ¬ Standard e) :
    column R e ∈ Ideal.span (Set.range fun i : Fin 6 ↦ pderiv i (universalF R)) := by
  rw [column_jacobian R e h]
  apply Ideal.sum_mem
  intro i _
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i))

/-- Nonstandard columns lower the normalized ordinary pole by one. -/
theorem column_lower {R : Type*} [CommRing R] (φ : ParamPoly →+* R)
    {n : ℕ} (e : Index n) (h : ¬ Standard e) (k : ℕ) :
    symbol R (map φ (universalF ℂ)) (k + 1) (map φ (column ℂ e)) =
      symbol R (map φ (universalF ℂ)) k
        (∑ i : Fin 6, pderiv i (map φ (jacobianMultiplier ℂ e i))) := by
  rw [column_jacobian ℂ e h, map_sum]
  simp only [map_mul, ← pderiv_map]
  rw [symbol_sum, symbol_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact divergence R (map φ (universalF ℂ)) k i _

/-- Inverting the integral frame solves all equations for canonical coefficients. -/
theorem exists_frame_coordinates {R : Type*} [CommRing R] (φ : ParamPoly →+* R)
    (n : ℕ) (hd : IsUnit (φ (frameDet ℂ n))) (P : MvPolynomial (Fin 6) R) :
    ∃ c : Index n → R, ∀ i : Index n,
      (∑ j : Index n, c j • map φ (column ℂ j)).coeff (exp i) = P.coeff (exp i) := by
  classical
  let A := (frameMatrix ℂ n).map φ
  have hA : IsUnit A.det := by
    rw [frameDet, RingHom.map_det] at hd
    exact hd
  obtain ⟨c, hc⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr
    (A.isUnit_iff_isUnit_det.mpr hA)) (fun i ↦ P.coeff (exp i))
  refine ⟨c, fun i ↦ ?_⟩
  simpa only [A, Matrix.mulVec, dotProduct, frameMatrix, Matrix.map_apply, coeff_sum,
    coeff_smul, smul_eq_mul, coeff_map, mul_comm] using congrFun hc i

/-- Integral equation of the open where all four character-sector frames are invertible. -/
def denominatorZ : MvPolynomial (Fin 40) ℤ :=
  frameDet ℤ 6 * frameDet ℤ 12 * frameDet ℤ 18 * frameDet ℤ 24

def denominator : ParamPoly := map (Int.castRingHom ℂ) denominatorZ

theorem denominator_eq : denominator =
    frameDet ℂ 6 * frameDet ℂ 12 * frameDet ℂ 18 * frameDet ℂ 24 := by
  simp only [denominator, denominatorZ, map_mul, frameDet_map]

def fermatEvalParam : ParamPoly →+* ℂ := eval (fermatPoint ℂ)

theorem fermat_denominator : fermatEvalParam denominator ≠ 0 := by
  rw [denominator_eq]
  simp only [fermatEvalParam, map_mul, ne_eq, mul_eq_zero, fermat_frameDet_ne_zero,
    or_self, not_false_eq_true]

theorem denominator_ne_zero : denominator ≠ 0 := by
  intro h
  exact fermat_denominator (by rw [h, map_zero])

theorem fermat_denominatorZ_mod_ne_zero {p : ℕ} [Fact p.Prime] (hp : 6 < p) :
    eval (fermatPoint (ZMod p)) (map (Int.castRingHom (ZMod p)) denominatorZ) ≠ 0 := by
  simp only [denominatorZ, map_mul, frameDet_map]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (fermat_frameDet_mod_ne_zero hp (by omega : 6 ≤ 24))
    (fermat_frameDet_mod_ne_zero hp (by omega : 12 ≤ 24)))
    (fermat_frameDet_mod_ne_zero hp (by omega : 18 ≤ 24)))
    (fermat_frameDet_mod_ne_zero hp (by omega : 24 ≤ 24))

/-- Reduction of the integral Fermat determinant is nonzero at every prime greater than six. -/
theorem fermat_denominatorZ_cast_ne_zero {p : ℕ} [Fact p.Prime] (hp : 6 < p) :
    (Int.castRingHom (ZMod p)) (eval (fermatPoint ℤ) denominatorZ) ≠ 0 := by
  have hpoint : (Int.castRingHom (ZMod p)) ∘ fermatPoint ℤ = fermatPoint (ZMod p) := by
    funext e
    simp [fermatPoint]
  rw [eval₂_comp, hpoint, ← eval_map]
  exact fermat_denominatorZ_mod_ne_zero hp

abbrev OpenCoefficients := Localization.Away denominator

abbrev toOpen : ParamPoly →+* OpenCoefficients := algebraMap ParamPoly OpenCoefficients

abbrev openF : MvPolynomial (Fin 6) OpenCoefficients := map toOpen (universalF ℂ)

theorem open_frame_units :
    IsUnit (toOpen (frameDet ℂ 6)) ∧ IsUnit (toOpen (frameDet ℂ 12)) ∧
    IsUnit (toOpen (frameDet ℂ 18)) ∧ IsUnit (toOpen (frameDet ℂ 24)) := by
  have h : IsUnit (toOpen denominator) := IsLocalization.Away.algebraMap_isUnit denominator
  simpa only [denominator_eq, map_mul, IsUnit.mul_iff, and_assoc] using h

/-- Coordinate partial extended to the Fermat coefficient open. -/
def openPartial (e : Fin 40) : Derivation ℤ OpenCoefficients OpenCoefficients :=
  localizedDerivation (Submonoid.powers denominator) (pderivInt e)

@[simp] theorem openPartial_toOpen (e : Fin 40) (p : ParamPoly) :
    openPartial e (toOpen p) = toOpen (pderiv e p) := by
  unfold openPartial
  rw [localizedDerivation_algebraMap, pderivInt_apply]

/-- The Fermat point extends across the integral Jacobian open. -/
def fermatEvaluation : OpenCoefficients →+* ℂ :=
  IsLocalization.Away.lift denominator (isUnit_iff_ne_zero.mpr fermat_denominator)

@[simp] theorem fermatEvaluation_toOpen (p : ParamPoly) :
    fermatEvaluation (toOpen p) = fermatEvalParam p :=
  IsLocalization.Away.lift_eq denominator _ p

theorem openF_atFermat : map fermatEvaluation openF = fermatF ℂ := by
  rw [openF, MvPolynomial.map_map]
  have h : fermatEvaluation.comp toOpen = fermatEvalParam :=
    RingHom.ext fermatEvaluation_toOpen
  rw [h]
  exact map_universalF_fermat ℂ

theorem denominators_regular :
    Submonoid.powers denominator ≤ nonZeroDivisors ParamPoly :=
  Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr denominator_ne_zero)

theorem toOpen_injective : Function.Injective toOpen :=
  IsLocalization.injective OpenCoefficients denominators_regular

/-- Embedding of `OpenCoefficients` into `GenericField = FractionRing ParamPoly`. -/
def toGeneric : OpenCoefficients →ₐ[ParamPoly] GenericField :=
  Localization.mapToFractionRing GenericField (Submonoid.powers denominator)
    OpenCoefficients denominators_regular

@[simp] theorem toGeneric_toOpen (p : ParamPoly) :
    toGeneric (toOpen p) = algebraMap ParamPoly GenericField p :=
  toGeneric.commutes p

theorem toGeneric_injective : Function.Injective toGeneric := by
  change Function.Injective
    (IsLocalization.lift (S := OpenCoefficients)
      (Localization.map_isUnit_of_le GenericField (Submonoid.powers denominator)
        denominators_regular))
  apply (IsLocalization.lift_injective_iff _).mpr
  intro a b
  exact ⟨fun h => congrArg (algebraMap ParamPoly GenericField)
      (IsLocalization.injective OpenCoefficients denominators_regular h),
    fun h => congrArg toOpen (IsFractionRing.injective ParamPoly GenericField h)⟩

theorem toGeneric_comp :
    toGeneric.toRingHom.comp toOpen = algebraMap ParamPoly GenericField :=
  RingHom.ext toGeneric_toOpen

theorem openF_toGeneric : MvPolynomial.map toGeneric.toRingHom openF = genericF := by
  rw [openF, MvPolynomial.map_map, toGeneric_comp, genericF]

theorem partial_toGeneric (e : Fin 40) (a : OpenCoefficients) :
    genericPartial e (toGeneric a) = toGeneric (openPartial e a) := by
  apply derivation_commutes_of_algebraMap (Submonoid.powers denominator)
    (openPartial e) (genericPartial e) toGeneric.toRingHom
  intro p
  change genericPartial e (toGeneric (toOpen p)) = toGeneric (openPartial e (toOpen p))
  rw [toGeneric_toOpen, genericPartial_algebraMap, openPartial_toOpen, toGeneric_toOpen]

/-- Coordinatewise embedding of `Label → OpenCoefficients` into `Label → GenericField`. -/
def toGenericVector : (Label → OpenCoefficients) →ₛₗ[toGeneric.toRingHom]
    (Label → GenericField) where
  toFun v i := toGeneric (v i)
  map_add' v w := funext fun i => map_add toGeneric (v i) (w i)
  map_smul' a v := funext fun i => map_mul toGeneric a (v i)

@[simp] theorem toGenericVector_apply (v : Label → OpenCoefficients) (i : Label) :
    toGenericVector v i = toGeneric (v i) := rfl

theorem toGenericVector_mulVec {s : Type*} [Fintype s]
    (P : Matrix Label s OpenCoefficients) (v : s → OpenCoefficients) :
    toGenericVector (P.mulVec v) = (P.map toGeneric).mulVec (fun j => toGeneric (v j)) := by
  classical
  funext i
  change toGeneric (∑ j, P i j * v j) = ∑ j, toGeneric (P i j) * toGeneric (v j)
  simp only [map_sum, map_mul]

def regularLattice (W : Submodule GenericField (Label → GenericField)) :
    Submodule OpenCoefficients (Label → OpenCoefficients) :=
  W.comap toGenericVector

theorem exists_vector_denominator (w : Label → GenericField) :
    ∃ (a : nonZeroDivisors ParamPoly) (v : Label → OpenCoefficients),
      toGenericVector v = (algebraMap ParamPoly GenericField (a : ParamPoly)) • w := by
  classical
  obtain ⟨a, ha⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors ParamPoly) w
  change ∀ i, ∃ b : ParamPoly, algebraMap ParamPoly GenericField b = (a : ParamPoly) • w i at ha
  choose b hb using ha
  refine ⟨a, fun i => toOpen (b i), ?_⟩
  funext i
  change toGeneric (toOpen (b i)) = algebraMap ParamPoly GenericField (a : ParamPoly) * w i
  rw [toGeneric_toOpen]
  simpa only [Algebra.smul_def] using hb i

theorem mapped_generator_range {s : Type*} [Fintype s]
    (W : Submodule GenericField (Label → GenericField))
    (P : Matrix Label s OpenCoefficients)
    (hP : LinearMap.range P.mulVecLin = regularLattice W) :
    LinearMap.range (P.map toGeneric).mulVecLin = W := by
  classical
  apply le_antisymm
  · rw [Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    have hcol : (fun i => P i j) ∈ regularLattice W := by
      rw [← hP, Matrix.range_mulVecLin]
      exact Submodule.subset_span ⟨j, rfl⟩
    exact hcol
  · intro w hw
    obtain ⟨a, v, hv⟩ := exists_vector_denominator w
    have hvW : v ∈ regularLattice W := by
      change toGenericVector v ∈ W
      rw [hv]
      exact W.smul_mem _ hw
    rw [← hP] at hvW
    obtain ⟨c, hc⟩ := hvW
    change P.mulVec c = v at hc
    have he := congrArg toGenericVector hc
    rw [toGenericVector_mulVec, hv] at he
    apply (Submodule.smul_mem_iff_of_isUnit _
      (IsLocalization.map_units GenericField a)).mp
    exact ⟨fun j => toGeneric (c j), he⟩

/-- The regular pullback of the generic rational frame kernel. -/
def regularFrameKernel : Submodule OpenCoefficients (Label → OpenCoefficients) :=
  regularLattice genericFrameKernel

/-- Every generic kernel vector becomes a regular kernel vector after a nonzero
parameter scalar multiplication. -/
theorem regularFrameKernel_spans :
    Submodule.span GenericField
      (Set.range fun v : regularFrameKernel ↦ toGenericVector v.val) = genericFrameKernel := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨v, rfl⟩
    exact v.property
  · intro w hw
    obtain ⟨a, v, hv⟩ := exists_vector_denominator w
    have hvW : v ∈ regularFrameKernel := by
      change toGenericVector v ∈ genericFrameKernel
      rw [hv]
      exact genericFrameKernel.smul_mem _ hw
    have hm : toGenericVector v ∈ Submodule.span GenericField
        (Set.range fun x : regularFrameKernel ↦ toGenericVector x.val) :=
      Submodule.subset_span ⟨⟨v, hvW⟩, rfl⟩
    rw [hv] at hm
    exact (Submodule.smul_mem_iff_of_isUnit _
      (IsLocalization.map_units GenericField a)).mp hm

/-- Compatibility of the localized and generic connections for any regular matrix. -/
theorem toGenericVector_connection (e : Fin 40) (B : Matrix Label Label OpenCoefficients)
    (v : Label → OpenCoefficients) :
    toGenericVector (fun i ↦ openPartial e (v i) + B.mulVec v i) =
      fun i ↦ genericPartial e (toGenericVector v i) +
        (B.map toGeneric).mulVec (toGenericVector v) i := by
  classical
  funext i
  change toGeneric (openPartial e (v i) + ∑ j, B i j * v j) =
    genericPartial e (toGeneric (v i)) + ∑ j, toGeneric (B i j) * toGeneric (v j)
  simp only [map_add, map_sum, map_mul, partial_toGeneric]

/-- A regular matrix realizing the generic symbol connection preserves the pullback kernel. -/
theorem regularFrameKernel_stable_of_connection (e : Fin 40)
    (B : Matrix Label Label OpenCoefficients)
    (hB : ∀ v : Label → GenericField,
      vectorRealize genericF (fun i ↦ genericPartial e (v i) + (B.map toGeneric).mulVec v i) =
        connection (genericPartial e) genericF (vectorRealize genericF v))
    (v : Label → OpenCoefficients) (hv : v ∈ regularFrameKernel) :
    (fun i ↦ openPartial e (v i) + B.mulVec v i) ∈ regularFrameKernel := by
  change toGenericVector _ ∈ genericFrameKernel
  rw [toGenericVector_connection]
  exact genericFrameKernel_stable e (B.map toGeneric) hB _ hv

/-- The specialization of the 168 symbols at the Fermat point is independent. -/
theorem fermat_specialized_linearIndependent :
    LinearIndependent ℂ
      (fun i ↦ specialize fermatEvaluation openF (basisSymbol openF i)) := by
  have : NeZero (6 : ℂ) := ⟨by norm_num⟩
  let heq : Symbols ℂ (map fermatEvaluation openF) ≃ₗ[ℂ] Symbols ℂ (fermatF ℂ) :=
    Submodule.quotEquivOfEq _ _ (congrArg (relations ℂ) openF_atFermat)
  have hbase (l : Label) : heq (specialize fermatEvaluation openF (basisSymbol openF l)) =
      basisSymbol (fermatF ℂ) l := by
    rw [basisSymbol, specialize_symbol, orbitPoly_map]
    exact Submodule.quotEquivOfEq_mk _ _ (congrArg (relations ℂ) openF_atFermat)
      (Finsupp.single (labelPole l - 1) (orbitPoly ℂ (labelTuple l)))
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc l
  have h0 := congrArg heq hc
  simp only [map_sum, map_smul, hbase, map_zero] at h0
  exact Fintype.linearIndependent_iff.mp
    (QcrFermatPcurv.fermat_basisSymbol_linearIndependent ℂ) c h0 l

private def timePartial : Derivation ℤ (Polynomial ℂ) (Polynomial ℂ) :=
  mkIntDeriv
    { toFun := Polynomial.derivative
      map_zero' := Polynomial.derivative_zero
      map_add' := fun _ _ ↦ Polynomial.derivative_add }
    Polynomial.derivative_one
    (fun f g ↦ by
      change Polynomial.derivative (f * g) =
        f • Polynomial.derivative g + g • Polynomial.derivative f
      simp only [smul_eq_mul]
      rw [Polynomial.derivative_mul]
      ring)

private theorem timePartial_X_pow (m : ℕ) :
    timePartial (Polynomial.X ^ (m + 1)) =
      ((m + 1 : ℕ) : Polynomial ℂ) * Polynomial.X ^ m := by
  change Polynomial.derivative _ = _
  simp only [Polynomial.derivative_X_pow_succ, map_add, map_natCast, map_one,
    Nat.cast_add, Nat.cast_one]

/-- A connection removes scalar torsion before evaluation on the parameter line. -/
theorem specialize_zero_of_X_pow_smul_eq_zero
    (F : MvPolynomial (Fin 6) (Polynomial ℂ)) (m : ℕ)
    (x : Symbols (Polynomial ℂ) F)
    (hx : (Polynomial.X ^ m : Polynomial ℂ) • x = 0) :
    specialize (Polynomial.evalRingHom (0 : ℂ)) F x = 0 := by
  induction m generalizing x with
  | zero =>
    simpa only [pow_zero, one_smul, map_zero] using
      congrArg (specialize (Polynomial.evalRingHom (0 : ℂ)) F) hx
  | succ m ih =>
    let y : Symbols (Polynomial ℂ) F := ((m + 1 : ℕ) : Polynomial ℂ) • x +
      (Polynomial.X : Polynomial ℂ) • connection timePartial F x
    have h : (Polynomial.X ^ m : Polynomial ℂ) • y = 0 := by
      have he := congrArg (connection timePartial F) hx
      rw [connection_smul, map_zero, timePartial_X_pow] at he
      dsimp only [y]
      rw [smul_add, smul_smul, smul_smul]
      rw [pow_succ] at he
      convert he using 1; module
    have h0 := ih y h
    have h1 : ((m + 1 : ℕ) : ℂ) •
        specialize (Polynomial.evalRingHom (0 : ℂ)) F x = 0 := by
      simpa only [y, map_add, map_smulₛₗ, map_natCast, Polynomial.coe_evalRingHom,
        Polynomial.eval_X, zero_smul, add_zero] using h0
    exact (smul_eq_zero.mp h1).resolve_left
      (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))

/-- Independence in a fiber of a polynomial parameter line implies independence of
sections carrying the ordinary symbol connection. -/
theorem linearIndependent_of_line_specialization {ι : Type*} [Fintype ι]
    (F : MvPolynomial (Fin 6) (Polynomial ℂ)) (b : ι → Symbols (Polynomial ℂ) F)
    (hi : LinearIndependent ℂ
      (fun i ↦ specialize (Polynomial.evalRingHom (0 : ℂ)) F (b i))) :
    LinearIndependent (Polynomial ℂ) b := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  by_contra hci
  have hex : ∃ m : ℕ, ∃ j : ι, (c j).coeff m ≠ 0 := by
    by_contra h
    push Not at h
    apply hci
    ext m
    exact h m i
  let m := Nat.find hex
  have hcommon (j : ι) : (Polynomial.X ^ m : Polynomial ℂ) ∣ c j := by
    apply Polynomial.X_pow_dvd_iff.mpr
    intro k hk
    by_contra hbad
    exact (Nat.find_min hex hk) ⟨j, hbad⟩
  choose q hq using hcommon
  let x : Symbols (Polynomial ℂ) F := ∑ j : ι, q j • b j
  have hx : (Polynomial.X ^ m : Polynomial ℂ) • x = 0 := by
    simpa only [x, Finset.smul_sum, smul_smul, ← hq] using hc
  have hzero := specialize_zero_of_X_pow_smul_eq_zero F m x hx
  have hcoeff (j : ι) : (Polynomial.evalRingHom (0 : ℂ)) (q j) = 0 := by
    apply Fintype.linearIndependent_iff.mp hi _ _ j
    simpa only [x, map_sum, map_smulₛₗ] using hzero
  obtain ⟨j, hj⟩ := Nat.find_spec hex
  apply hj
  rw [hq j]
  have he := Polynomial.coeff_X_pow_mul (q j) m 0
  have hqzero : (q j).coeff 0 = 0 := by
    simpa only [Polynomial.coe_evalRingHom, ← Polynomial.coeff_zero_eq_eval_zero] using hcoeff j
  simpa only [zero_add] using he.trans hqzero

private theorem independent_fermat_fiber {R : Type*} [CommRing R]
    (ρ : R →+* ℂ) (F : MvPolynomial (Fin 6) R)
    (hF : map ρ F = fermatF ℂ) :
    LinearIndependent ℂ (fun i ↦ specialize ρ F (basisSymbol F i)) := by
  have : NeZero (6 : ℂ) := ⟨by norm_num⟩
  let E : Symbols ℂ (map ρ F) ≃ₗ[ℂ] Symbols ℂ (fermatF ℂ) := symbolsEquiv hF
  have hbase (i : Label) : E (specialize ρ F (basisSymbol F i)) =
      basisSymbol (fermatF ℂ) i := by
    simp only [E, basisSymbol, specialize_symbol, orbitPoly_map, symbolsEquiv_symbol]
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h := congrArg E hc
  simp only [map_sum, map_smul, hbase, map_zero] at h
  exact Fintype.linearIndependent_iff.mp
    (QcrFermatPcurv.fermat_basisSymbol_linearIndependent ℂ) c h i

/-- Universal symbol independence follows directly from the symbol connection on
parameter lines through the Fermat point. -/
theorem poly_basisSymbol_linearIndependent :
    LinearIndependent ParamPoly (basisSymbol (universalF ℂ)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  by_contra hci
  obtain ⟨t1, ht1⟩ : ∃ t1 : Fin 40 → ℂ, eval t1 (c i) ≠ 0 := by
    by_contra h
    push Not at h
    exact hci (MvPolynomial.funext fun t ↦ by simpa using h t)
  let θ : ParamPoly →+* Polynomial ℂ := eval₂Hom Polynomial.C
    (fun e ↦ Polynomial.C (fermatPoint ℂ e) +
      Polynomial.C (t1 e - fermatPoint ℂ e) * Polynomial.X)
  have hline0 (p : ParamPoly) : (θ p).eval 0 = eval (fermatPoint ℂ) p := by
    induction p using MvPolynomial.induction_on with
    | C c => simp [θ]
    | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
    | mul_X p e hp =>
      rw [map_mul, map_mul, Polynomial.eval_mul, hp]
      simp [θ]
  have hline1 (p : ParamPoly) : (θ p).eval 1 = eval t1 p := by
    induction p using MvPolynomial.induction_on with
    | C c => simp [θ]
    | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
    | mul_X p e hp =>
      rw [map_mul, map_mul, Polynomial.eval_mul, hp]
      simp [θ]
  let Fl := map θ (universalF ℂ)
  have hcomp : (Polynomial.evalRingHom (0 : ℂ)).comp θ = eval (fermatPoint ℂ) :=
    RingHom.ext hline0
  have hFl : map (Polynomial.evalRingHom (0 : ℂ)) Fl = fermatF ℂ := by
    dsimp only [Fl]
    rw [MvPolynomial.map_map, hcomp]
    exact map_universalF_fermat ℂ
  have hlin : LinearIndependent (Polynomial ℂ) (basisSymbol Fl) :=
    linearIndependent_of_line_specialization Fl (basisSymbol Fl)
      (independent_fermat_fiber _ Fl hFl)
  have h := congrArg (specialize θ (universalF ℂ)) hc
  simp only [map_sum, map_smulₛₗ, specialize_basisSymbol, map_zero] at h
  have hi : θ (c i) = 0 := Fintype.linearIndependent_iff.mp hlin (fun j ↦ θ (c j)) h i
  exact ht1 (by rw [← hline1, hi, Polynomial.eval_zero])

/-- The 168 orbit symbols are independent over the regular coefficient open. -/
theorem open_basisSymbol_linearIndependent :
    LinearIndependent OpenCoefficients (basisSymbol openF) := by
  have hi := linearIndependent_localization OpenCoefficients (Submonoid.powers denominator)
    (universalF ℂ) poly_basisSymbol_linearIndependent
  simpa only [specialize_basisSymbol] using hi

/-- The 168 orbit symbols are independent over the generic parameter field. -/
theorem generic_basisSymbol_linearIndependent :
    LinearIndependent GenericField (basisSymbol genericF) := by
  have hi := linearIndependent_localization GenericField (nonZeroDivisors ParamPoly)
    (universalF ℂ) poly_basisSymbol_linearIndependent
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hc' : ∑ j, c j • specialize (algebraMap ParamPoly GenericField) (universalF ℂ)
      (basisSymbol (universalF ℂ) j) = 0 := by
    unfold genericF at hc
    simpa only [specialize_basisSymbol] using hc
  exact Fintype.linearIndependent_iff.mp hi c hc' i

theorem open_vectorRealize_injective : Function.Injective (vectorRealize openF) := by
  classical
  intro v w h
  funext i
  apply sub_eq_zero.mp
  apply Fintype.linearIndependent_iff.mp open_basisSymbol_linearIndependent (v - w) _ i
  change vectorRealize openF (v - w) = 0
  rw [map_sub, h, sub_self]

theorem generic_vectorRealize_injective : Function.Injective (vectorRealize genericF) := by
  classical
  intro v w h
  funext i
  apply sub_eq_zero.mp
  apply Fintype.linearIndependent_iff.mp generic_basisSymbol_linearIndependent (v - w) _ i
  change vectorRealize genericF (v - w) = 0
  rw [map_sub, h, sub_self]

namespace Sector

abbrev Perm := Equiv.Perm (Fin 6)

def perm0 : Perm := Equiv.swap 0 3

def perm1 : Perm := Equiv.swap 1 4

def transform (σ : Perm) (t : Tuple) : Tuple := fun i ↦ t (σ.symm i)

theorem transform_injective (σ : Perm) : Function.Injective (transform σ) := by
  intro a b h
  funext i
  have hi := congrFun h (σ i)
  simpa only [transform, Equiv.symm_apply_apply] using hi

theorem toExp_transform (σ : Perm) (t : Tuple) :
    toExp (transform σ t) = (toExp t).mapDomain σ := by
  ext i
  rw [Finsupp.mapDomain_equiv_apply]
  rfl

theorem transform_perm0 (t : Tuple) : transform perm0 t = sw0 t := by
  funext i
  fin_cases i <;> rfl

theorem transform_perm1 (t : Tuple) : transform perm1 t = sw1 t := by
  funext i
  fin_cases i <;> rfl

theorem orbit_image_perm0 (t : Tuple) :
    (orbitFinset t).image (transform perm0) = orbitFinset t := by
  simp only [orbitFinset, Finset.image_insert, Finset.image_singleton, transform_perm0,
    sw0_sw0, sw0_sw1]
  ext a
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem orbit_image_perm1 (t : Tuple) :
    (orbitFinset t).image (transform perm1) = orbitFinset t := by
  simp only [orbitFinset, Finset.image_insert, Finset.image_singleton, transform_perm1,
    ← sw0_sw1, sw1_sw1]
  ext a
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem rename_orbitPoly {R : Type*} [CommRing R] (σ : Perm) (t : Tuple)
    (hσ : (orbitFinset t).image (transform σ) = orbitFinset t) :
    rename σ (orbitPoly R t) = orbitPoly R t := by
  classical
  simp only [orbitPoly, map_sum, rename_monomial, ← toExp_transform]
  have hs := Finset.sum_image (f := fun a : Tuple ↦ monomial (toExp a) (1 : R))
    (fun a (_ : a ∈ orbitFinset t) b _ h ↦ transform_injective σ h)
  rw [hσ] at hs
  exact hs.symm

theorem rename_universalF (R : Type*) [CommRing R] (σ : Perm)
    (hσ : ∀ t, (orbitFinset t).image (transform σ) = orbitFinset t) :
    rename σ (universalF R) = universalF R := by
  simp only [universalF, map_sum, map_mul, rename_C, rename_orbitPoly σ _ (hσ _)]

theorem rename_jacobianMultiplier (R : Type*) [CommRing R] {n : ℕ} (e : Index n)
    (σ : Perm) (hσ : (orbitFinset (tuple e)).image (transform σ) = orbitFinset (tuple e))
    (i : Fin 6) :
    rename σ (jacobianMultiplier R e i) = jacobianMultiplier R e (σ i) := by
  classical
  have ht (a : Tuple) :
      rename σ (if 5 ≤ a i then
        monomial (toExp a - Finsupp.single i 5) (1 : MvPolynomial (Fin 40) R) else 0) =
      if 5 ≤ transform σ a (σ i) then
        monomial (toExp (transform σ a) - Finsupp.single (σ i) 5) 1 else 0 := by
    simp only [transform, Equiv.symm_apply_apply]
    split_ifs with h
    · rw [rename_monomial, toExp_transform, Finsupp.mapDomain_tsub σ.injective,
        Finsupp.mapDomain_single]
    · exact map_zero _
  simp only [jacobianMultiplier, map_sum, ht]
  have hs := Finset.sum_image
    (f := fun a : Tuple ↦ if 5 ≤ a (σ i) then
      monomial (toExp a - Finsupp.single (σ i) 5)
        (1 : MvPolynomial (Fin 40) R) else 0)
    (fun a (_ : a ∈ orbitFinset (tuple e)) b _ h ↦ transform_injective σ h)
  rw [hσ] at hs
  exact hs.symm

abbrev Grading := ℤ × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2

def grade (n : ℤ) (χ : ZMod 2) : Grading := (n, χ, 0, 0, 0)

def weight : Fin 6 → Grading
  | 0 => (1, 0, 1, 0, 0)
  | 1 => (1, 0, 0, 1, 0)
  | 2 => (1, 0, 0, 0, 1)
  | 3 => (1, 1, 1, 0, 0)
  | 4 => (1, 1, 0, 1, 0)
  | 5 => (1, 1, 0, 0, 1)

abbrev HG {R : Type*} [CommRing R] (P : MvPolynomial (Fin 6) R)
    (g : Grading) : Prop := P.IsWeightedHomogeneous weight g

theorem weight_six (i : Fin 6) : 6 • weight i = grade 6 0 := by
  fin_cases i <;> decide

theorem weight_toExp (t : Tuple) :
    Finsupp.weight weight (toExp t) =
      ((totalDeg t : ℤ), ((t 3 + t 4 + t 5 : ℕ) : ZMod 2),
        ((t 0 + t 3 : ℕ) : ZMod 2), ((t 1 + t 4 : ℕ) : ZMod 2),
          ((t 2 + t 5 : ℕ) : ZMod 2)) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  simp only [toExp_apply, weight, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  ext <;> simp [totalDeg, nsmul_eq_mul, add_assoc]

theorem weight_iff (t : Tuple) (n : ℕ) :
    Finsupp.weight weight (toExp t) = grade n 1 ↔
      totalDeg t = n ∧ yParity t = 1 ∧ pairedEven t := by
  rw [weight_toExp]
  simp only [grade, Prod.mk.injEq, Nat.cast_inj]
  have hcast (m k : ℕ) : (m : ZMod 2) = (k : ZMod 2) ↔ m % 2 = k % 2 :=
    ZMod.natCast_eq_natCast_iff' m k 2
  simpa only [Nat.cast_zero, Nat.cast_one, Nat.zero_mod, Nat.one_mod,
    yParity, pairedEven, and_assoc] using
    and_congr Iff.rfl (and_congr (hcast (t 3 + t 4 + t 5) 1)
      (and_congr (hcast (t 0 + t 3) 0)
        (and_congr (hcast (t 1 + t 4) 0) (hcast (t 2 + t 5) 0))))

theorem orbit_degree {a t : Tuple} (h : a ∈ orbitFinset t) : totalDeg a = totalDeg t := by
  simp only [orbitFinset, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl
  · rfl
  · simp [totalDeg, sw0]; omega
  · simp [totalDeg, sw1]; omega
  · simp [totalDeg, sw0, sw1]; omega

theorem orbit_character {a t : Tuple} (h : a ∈ orbitFinset t) (ht : pairedEven t) :
    yParity a = yParity t ∧ pairedEven a := by
  simp only [orbitFinset, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨rfl, ht⟩
  · simp only [yParity, pairedEven, sw0] at *
    dsimp at *
    omega
  · simp only [yParity, pairedEven, sw1] at *
    dsimp at *
    omega
  · simp only [yParity, pairedEven, sw0, sw1] at *
    dsimp at *
    omega

theorem orbit_homogeneous (R : Type*) [CommRing R] (t : Tuple) (ht : pairedEven t) :
    HG (orbitPoly R t) (Finsupp.weight weight (toExp t)) := by
  classical
  apply (weightedHomogeneousSubmodule R weight _).sum_mem
  intro a ha
  apply isWeightedHomogeneous_monomial
  rw [weight_toExp, weight_toExp]
  have hc := orbit_character ha ht
  have hd := orbit_degree ha
  have hy : ((a 3 + a 4 + a 5 : ℕ) : ZMod 2) = (t 3 + t 4 + t 5 : ℕ) :=
    (ZMod.natCast_eq_natCast_iff' _ _ 2).mpr hc.1
  have hp (b : Tuple) (hb : pairedEven b) :
      ((b 0 + b 3 : ℕ) : ZMod 2) = 0 ∧
      ((b 1 + b 4 : ℕ) : ZMod 2) = 0 ∧ ((b 2 + b 5 : ℕ) : ZMod 2) = 0 := by
    rcases hb with ⟨h0, h1, h2⟩
    exact ⟨(ZMod.natCast_eq_zero_iff _ 2).mpr (Nat.dvd_of_mod_eq_zero h0),
      (ZMod.natCast_eq_zero_iff _ 2).mpr (Nat.dvd_of_mod_eq_zero h1),
      (ZMod.natCast_eq_zero_iff _ 2).mpr (Nat.dvd_of_mod_eq_zero h2)⟩
  rw [hd, hy, (hp a hc.2).1, (hp t ht).1, (hp a hc.2).2.1, (hp t ht).2.1,
    (hp a hc.2).2.2, (hp t ht).2.2]

theorem weight_character (t : Tuple) (χ : ℕ) (hy : yParity t = χ)
    (hp : pairedEven t) : Finsupp.weight weight (toExp t) = grade (totalDeg t) χ := by
  rw [weight_toExp]
  have hχ : ((t 3 + t 4 + t 5 : ℕ) : ZMod 2) = χ := by
    apply (ZMod.natCast_eq_natCast_iff' _ _ 2).mpr
    unfold yParity at hy
    have hχ := Nat.mod_lt (t 3 + t 4 + t 5) (by decide : 0 < 2)
    omega
  rcases hp with ⟨h0, h1, h2⟩
  have hc (m : ℕ) (h : m % 2 = 0) : (m : ZMod 2) = 0 :=
    (ZMod.natCast_eq_zero_iff _ 2).mpr (Nat.dvd_of_mod_eq_zero h)
  simp only [grade, hχ, hc _ h0, hc _ h1, hc _ h2]

theorem universal_hg (R : Type*) [CommRing R] : HG (universalF R) (grade 6 0) := by
  classical
  apply (weightedHomogeneousSubmodule _ weight _).sum_mem
  intro e _
  have ho := orbit_homogeneous (MvPolynomial (Fin 40) R) (E40 e) (E40_pairedEven e)
  rw [weight_character _ 0 (E40_even e) (E40_pairedEven e), E40_deg] at ho
  simpa using (isWeightedHomogeneous_C (w := weight) (X e : MvPolynomial (Fin 40) R)).mul ho

theorem pderiv_hg {R : Type*} [CommRing R] {P : MvPolynomial (Fin 6) R}
    {g : Grading} (hP : HG P g) (i : Fin 6) : HG (pderiv i P) (g - weight i) := by
  intro d hd
  rw [coeff_pderiv] at hd
  have h := hP (left_ne_zero_of_mul hd)
  rw [map_add, Finsupp.weight_single, one_smul] at h
  exact (eq_sub_iff_add_eq).mpr h

theorem monomial_div_hg (R : Type*) [CommRing R] (a : Tuple) (i : Fin 6)
    (hi : 5 ≤ a i) :
    HG (monomial (toExp a - Finsupp.single i 5) (1 : R))
      (Finsupp.weight weight (toExp a) - 5 • weight i) := by
  apply isWeightedHomogeneous_monomial
  apply (eq_sub_iff_add_eq).mpr
  rw [← Finsupp.weight_single, ← map_add,
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)]

theorem column_hg (R : Type*) [CommRing R] {n : ℕ} (e : Index n) :
    HG (column R e) (grade n 1) := by
  classical
  have hw : Finsupp.weight weight (exp e) = grade n 1 :=
    (weight_iff (tuple e) n).mpr ⟨e.property.1, e.property.2.1, e.property.2.2.1⟩
  unfold column
  split_ifs with h
  · have ho := orbit_homogeneous (MvPolynomial (Fin 40) R) (tuple e) e.property.2.2.1
    rw [show Finsupp.weight weight (toExp (tuple e)) = grade n 1 from hw] at ho
    have hh := (isWeightedHomogeneous_C weight (6 : MvPolynomial (Fin 40) R)).mul ho
    have hc : (C (6 : MvPolynomial (Fin 40) R) :
        MvPolynomial (Fin 6) (MvPolynomial (Fin 40) R)) = 6 := map_ofNat C 6
    simpa only [hc, zero_add] using hh
  · apply (weightedHomogeneousSubmodule _ weight _).sum_mem
    intro a ha
    apply (weightedHomogeneousSubmodule _ weight _).sum_mem
    intro i _
    split_ifs with hi
    · have haweight : Finsupp.weight weight (toExp a) = grade n 1 := by
        have hc := orbit_character ha e.property.2.2.1
        apply (weight_iff a n).mpr
        exact ⟨(orbit_degree ha).trans e.property.1,
          hc.1.trans e.property.2.1, hc.2⟩
      have hh := (monomial_div_hg (MvPolynomial (Fin 40) R) a i hi).mul
        (pderiv_hg (universal_hg R) i)
      rw [haweight] at hh
      have hgrade : (grade n 1 - 5 • weight i) + (grade 6 0 - weight i) =
          grade n 1 := by
        have hs := weight_six i
        rw [show (6 : ℕ) = 5 + 1 from rfl, add_nsmul, one_nsmul] at hs
        calc
          _ = grade n 1 + (grade 6 0 - (5 • weight i + weight i)) := by abel
          _ = _ := by rw [hs]; simp
      rw [hgrade] at hh
      exact hh
    · exact (weightedHomogeneousSubmodule _ weight _).zero_mem

theorem rename_column (R : Type*) [CommRing R] {n : ℕ} (e : Index n) (σ : Perm)
    (hσ : ∀ t, (orbitFinset t).image (transform σ) = orbitFinset t) :
    rename σ (column R e) = column R e := by
  classical
  by_cases h : Standard e
  · have he : column R e = 6 * orbitPoly (MvPolynomial (Fin 40) R) (tuple e) := by
      simp only [column, ite_eq_left h]
    rw [he, map_mul, map_ofNat,
      rename_orbitPoly (R := MvPolynomial (Fin 40) R) σ (tuple e) (hσ (tuple e))]
  · rw [column_jacobian R e h, map_sum]
    have ht (i : Fin 6) : rename σ
        (jacobianMultiplier R e i * pderiv i (universalF R)) =
        jacobianMultiplier R e (σ i) * pderiv (σ i) (universalF R) := by
      rw [map_mul, rename_jacobianMultiplier R e σ (hσ _) i,
        ← pderiv_rename σ.injective, rename_universalF R σ hσ]
    simp only [ht]
    exact Equiv.sum_comp σ (fun i : Fin 6 ↦
      jacobianMultiplier R e i * pderiv i (universalF R))

theorem rename_lower (R : Type*) [CommRing R] {n : ℕ} (e : Index n) (σ : Perm)
    (hσ : (orbitFinset (tuple e)).image (transform σ) = orbitFinset (tuple e)) :
    rename σ (∑ i : Fin 6, pderiv i (jacobianMultiplier R e i)) =
      ∑ i : Fin 6, pderiv i (jacobianMultiplier R e i) := by
  rw [map_sum]
  simp only [← pderiv_rename σ.injective, rename_jacobianMultiplier R e σ hσ]
  exact Equiv.sum_comp σ (fun i : Fin 6 ↦ pderiv i (jacobianMultiplier R e i))

theorem map_hg {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {P : MvPolynomial (Fin 6) R} {g : Grading} (hP : HG P g) : HG (map φ P) g := by
  intro d hd
  rw [coeff_map] at hd
  exact hP (fun h ↦ hd (by rw [h, map_zero]))

theorem lower_hg (R : Type*) [CommRing R] {n : ℕ} (e : Index (n + 6)) :
    HG (∑ i : Fin 6, pderiv i (jacobianMultiplier R e i)) (grade n 1) := by
  classical
  apply (weightedHomogeneousSubmodule _ weight _).sum_mem
  intro i _
  rw [jacobianMultiplier, map_sum]
  apply (weightedHomogeneousSubmodule _ weight _).sum_mem
  intro a ha
  split_ifs with hi
  · have hca := orbit_character ha e.property.2.2.1
    have hwa : Finsupp.weight weight (toExp a) = grade (n + 6) 1 :=
      (weight_iff a (n + 6)).mpr ⟨(orbit_degree ha).trans e.property.1,
        hca.1.trans e.property.2.1, hca.2⟩
    have hh := pderiv_hg (monomial_div_hg (MvPolynomial (Fin 40) R) a i hi) i
    rw [hwa] at hh
    have he : grade (n + 6) 1 - 5 • weight i - weight i = grade n 1 := by
      have hs := weight_six i
      rw [show (6 : ℕ) = 5 + 1 from rfl, add_nsmul, one_nsmul] at hs
      calc
        _ = grade (n + 6) 1 - (5 • weight i + weight i) := by abel
        _ = _ := by rw [hs]; ext <;> simp [grade]
    rw [he] at hh
    exact hh
  · simpa only [map_zero] using (weightedHomogeneousSubmodule _ weight (grade n 1)).zero_mem

theorem canonical_cases (t : Tuple) : canonical t = t ∨ canonical t = sw0 t ∨
    canonical t = sw1 t ∨ canonical t = sw0 (sw1 t) := by
  by_cases h0 : t 3 ≤ t 0 <;> by_cases h1 : t 4 ≤ t 1
  · left
    funext i
    fin_cases i <;> simp [canonical] <;> omega
  · right; right; left
    funext i
    fin_cases i <;> simp [canonical, sw1] <;> omega
  · right; left
    funext i
    fin_cases i <;> simp [canonical, sw0] <;> omega
  · right; right; right
    funext i
    fin_cases i <;> simp [canonical, sw0, sw1] <;> omega

theorem canonical_mem (t : Tuple) : canonical t ∈ orbitFinset t := by
  simpa only [orbitFinset, Finset.mem_insert, Finset.mem_singleton] using canonical_cases t

theorem index_canonical (t : Tuple) (n : ℕ) (hw : Finsupp.weight weight (toExp t) = grade n 1) :
    ∃ e : Index n, tuple e = canonical t := by
  have ht := (weight_iff t n).mp hw
  have hd : totalDeg (canonical t) = n := (orbit_degree (canonical_mem t)).trans ht.1
  have hc := orbit_character (canonical_mem t) ht.2.2
  have hbound (i : Fin 6) : canonical t i < n + 1 := by
    have hsum : (∑ j : Fin 6, canonical t j) = n := by
      simpa [Fin.sum_univ_succ, totalDeg, add_assoc] using hd
    have hi : canonical t i ≤ ∑ j : Fin 6, canonical t j :=
      Finset.single_le_sum (fun j _ ↦ Nat.zero_le (canonical t j)) (Finset.mem_univ i)
    exact Nat.lt_succ_of_le (hi.trans_eq hsum)
  let u : Fin 6 → Fin (n + 1) := fun i ↦ ⟨canonical t i, hbound i⟩
  refine ⟨⟨u, hd, hc.1.trans ht.2.1, hc.2, canonical_of_mem (canonical_mem t)⟩, rfl⟩

theorem coeff_transform {R : Type*} [CommRing R] (P : MvPolynomial (Fin 6) R)
    (σ : Perm) (hP : rename σ P = P) (t : Tuple) :
    P.coeff (toExp (transform σ t)) = P.coeff (toExp t) := by
  rw [toExp_transform]
  calc
    _ = (rename σ P).coeff ((toExp t).mapDomain σ) := congrArg (fun Q : MvPolynomial (Fin 6) R ↦
      Q.coeff ((toExp t).mapDomain σ)) hP.symm
    _ = _ := coeff_rename_mapDomain σ σ.injective P _

theorem coeff_canonical {R : Type*} [CommRing R] (P : MvPolynomial (Fin 6) R)
    (h0 : rename perm0 P = P) (h1 : rename perm1 P = P) (t : Tuple) :
    P.coeff (toExp (canonical t)) = P.coeff (toExp t) := by
  have hs0 (a : Tuple) : P.coeff (toExp (sw0 a)) = P.coeff (toExp a) := by
    rw [← transform_perm0]
    exact coeff_transform P perm0 h0 a
  have hs1 (a : Tuple) : P.coeff (toExp (sw1 a)) = P.coeff (toExp a) := by
    rw [← transform_perm1]
    exact coeff_transform P perm1 h1 a
  rcases canonical_cases t with h | h | h | h
  · rw [h]
  · rw [h, hs0]
  · rw [h, hs1]
  · rw [h, hs0, hs1]

theorem sector_ext {R : Type*} [CommRing R] (n : ℕ) (P Q : MvPolynomial (Fin 6) R)
    (hP : HG P (grade n 1)) (hQ : HG Q (grade n 1))
    (hP0 : rename perm0 P = P) (hP1 : rename perm1 P = P)
    (hQ0 : rename perm0 Q = Q) (hQ1 : rename perm1 Q = Q)
    (hcoeff : ∀ e : Index n, P.coeff (exp e) = Q.coeff (exp e)) : P = Q := by
  apply MvPolynomial.ext
  intro d
  let t : Tuple := fun i ↦ d i
  have htd : toExp t = d := by ext i; rfl
  by_cases hw : Finsupp.weight weight (toExp t) = grade n 1
  · obtain ⟨e, he⟩ := index_canonical t n hw
    rw [← htd, ← coeff_canonical P hP0 hP1, ← coeff_canonical Q hQ0 hQ1]
    simpa only [exp, he] using hcoeff e
  · have hz {S : MvPolynomial (Fin 6) R} (hS : HG S (grade n 1)) : S.coeff d = 0 := by
      by_contra h
      exact hw (htd.symm ▸ hS h)
    rw [hz hP, hz hQ]

private theorem rename_smul {R : Type*} [CommRing R] (σ : Perm)
    (a : R) (P : MvPolynomial (Fin 6) R) : rename σ (a • P) = a • rename σ P := by
  simp only [← C_mul', map_mul, rename_C]

/-- The integral Jacobian matrix spans the entire character sector whenever its determinant
is invertible. Canonical coefficient matching is upgraded to an equality of polynomials. -/
theorem exists_integral_column_expansion {R : Type*} [CommRing R]
    (φ : MvPolynomial (Fin 40) ℤ →+* R) (n : ℕ)
    (hd : IsUnit (φ (frameDet ℤ n))) (P : MvPolynomial (Fin 6) R)
    (hP : HG P (grade n 1)) (hP0 : rename perm0 P = P) (hP1 : rename perm1 P = P) :
    ∃ c : Index n → R, ∑ j, c j • map φ (column ℤ j) = P := by
  classical
  let A := (frameMatrix ℤ n).map φ
  have hA : IsUnit A.det := by
    rw [frameDet, RingHom.map_det] at hd
    exact hd
  obtain ⟨c, hc⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr
    (A.isUnit_iff_isUnit_det.mpr hA)) (fun i ↦ P.coeff (exp i))
  refine ⟨c, ?_⟩
  refine sector_ext n _ P ?_ hP ?_ ?_ hP0 hP1 ?_
  · exact (weightedHomogeneousSubmodule R weight _).sum_mem fun j _ ↦
      (weightedHomogeneousSubmodule R weight _).smul_mem _ (map_hg φ (column_hg ℤ j))
  · simp only [map_sum, rename_smul, ← map_rename,
      rename_column ℤ _ perm0 orbit_image_perm0]
  · simp only [map_sum, rename_smul, ← map_rename,
      rename_column ℤ _ perm1 orbit_image_perm1]
  · intro i
    simpa only [A, Matrix.mulVec, dotProduct, frameMatrix, Matrix.map_apply, coeff_sum,
      coeff_smul, smul_eq_mul, coeff_map, mul_comm] using congrFun hc i

private def pairTable : Fin 9 → ℕ × ℕ :=
  ![(0, 0), (1, 1), (2, 0), (2, 2), (3, 1), (3, 3), (4, 0), (4, 2), (4, 4)]

private def lastPairTable : Fin 13 → ℕ × ℕ :=
  ![(0, 0), (0, 2), (0, 4), (1, 1), (1, 3), (2, 0), (2, 2), (2, 4),
    (3, 1), (3, 3), (4, 0), (4, 2), (4, 4)]

private def gridTuple (i j : Fin 9) (k : Fin 13) : Tuple :=
  ![(pairTable i).1, (pairTable j).1, (lastPairTable k).1,
    (pairTable i).2, (pairTable j).2, (lastPairTable k).2]

private theorem pairTable_complete : ∀ a b : Fin 5,
    b.val ≤ a.val → (a.val + b.val) % 2 = 0 →
      ∃ i : Fin 9, pairTable i = (a.val, b.val) := by decide +kernel

private theorem lastPairTable_complete : ∀ a b : Fin 5,
    (a.val + b.val) % 2 = 0 →
      ∃ i : Fin 13, lastPairTable i = (a.val, b.val) := by decide +kernel

private theorem grid6_complete : ∀ (i j : Fin 9) (k : Fin 13),
    totalDeg (gridTuple i j k) = 6 → yParity (gridTuple i j k) = 1 →
      ∃ a : Fin 33, B6 a = gridTuple i j k := by decide +kernel

private theorem grid12_complete : ∀ (i j : Fin 9) (k : Fin 13),
    totalDeg (gridTuple i j k) = 12 → yParity (gridTuple i j k) = 1 →
      ∃ a : Fin 102, B12 a = gridTuple i j k := by decide +kernel

private theorem grid18_complete : ∀ (i j : Fin 9) (k : Fin 13),
    totalDeg (gridTuple i j k) = 18 → yParity (gridTuple i j k) = 1 →
      ∃ a : Fin 33, B18 a = gridTuple i j k := by decide +kernel

private theorem bounded_grid {n : ℕ} (e : Index n) (h : Standard e) :
    ∃ (i j : Fin 9) (k : Fin 13), tuple e = gridTuple i j k := by
  let u : Fin 6 → Fin 5 := fun i ↦ ⟨tuple e i, h i⟩
  have h0 : (u 3).val ≤ (u 0).val := by
    have hc := congrFun e.property.2.2.2 0
    change max (tuple e 0) (tuple e 3) = tuple e 0 at hc
    dsimp only [u]
    omega
  have h1 : (u 4).val ≤ (u 1).val := by
    have hc := congrFun e.property.2.2.2 1
    change max (tuple e 1) (tuple e 4) = tuple e 1 at hc
    dsimp only [u]
    omega
  obtain ⟨i, hi⟩ := pairTable_complete (u 0) (u 3) h0 e.property.2.2.1.1
  obtain ⟨j, hj⟩ := pairTable_complete (u 1) (u 4) h1 e.property.2.2.1.2.1
  obtain ⟨k, hk⟩ := lastPairTable_complete (u 2) (u 5) e.property.2.2.1.2.2
  refine ⟨i, j, k, ?_⟩
  rw [gridTuple, hi, hj, hk]
  funext l
  fin_cases l <;> rfl

theorem bounded6_complete (e : Index 6) (h : Standard e) : ∃ i : Fin 33, B6 i = tuple e := by
  obtain ⟨i, j, k, he⟩ := bounded_grid e h
  obtain ⟨a, ha⟩ := grid6_complete i j k (by rw [← he]; exact e.property.1)
    (by rw [← he]; exact e.property.2.1)
  exact ⟨a, ha.trans he.symm⟩

theorem bounded12_complete (e : Index 12) (h : Standard e) : ∃ i : Fin 102, B12 i = tuple e := by
  obtain ⟨i, j, k, he⟩ := bounded_grid e h
  obtain ⟨a, ha⟩ := grid12_complete i j k (by rw [← he]; exact e.property.1)
    (by rw [← he]; exact e.property.2.1)
  exact ⟨a, ha.trans he.symm⟩

theorem bounded18_complete (e : Index 18) (h : Standard e) : ∃ i : Fin 33, B18 i = tuple e := by
  obtain ⟨i, j, k, he⟩ := bounded_grid e h
  obtain ⟨a, ha⟩ := grid18_complete i j k (by rw [← he]; exact e.property.1)
    (by rw [← he]; exact e.property.2.1)
  exact ⟨a, ha.trans he.symm⟩

abbrev equation {R : Type*} [CommRing R] (φ : MvPolynomial (Fin 40) ℤ →+* R) :=
  map φ (universalF ℤ)

def Reduces {R : Type*} [CommRing R] (φ : MvPolynomial (Fin 40) ℤ →+* R)
    (k n : ℕ) : Prop := ∀ P : MvPolynomial (Fin 6) R,
  HG P (grade n 1) → rename perm0 P = P → rename perm1 P = P →
    symbol R (equation φ) k P ∈ LinearMap.range (vectorRealize (equation φ))

theorem basis_mem_range {R : Type*} [CommRing R] (F : MvPolynomial (Fin 6) R) (s : Label) :
    basisSymbol F s ∈ LinearMap.range (vectorRealize F) := by
  classical
  refine ⟨Pi.single s (1 : R), ?_⟩
  change (∑ j : Label, (Pi.single (M := fun _ : Label ↦ R) s (1 : R)) j •
    basisSymbol F j) = basisSymbol F s
  rw [Finset.sum_eq_single s]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem standard_column {R : Type*} [CommRing R] (φ : MvPolynomial (Fin 40) ℤ →+* R)
    {n : ℕ} (e : Index n) (hs : Standard e) :
    map φ (column ℤ e) = (6 : R) • orbitPoly R (tuple e) := by
  classical
  simp only [column, ite_eq_left hs, map_mul, map_ofNat, orbitPoly_map]
  rw [← C_mul', map_ofNat]

theorem standard_column_mem {R : Type*} [CommRing R]
    (φ : MvPolynomial (Fin 40) ℤ →+* R) {n k : ℕ} (e : Index n) (hs : Standard e)
    (s : Label) (ht : labelTuple s = tuple e) (hk : labelPole s - 1 = k) :
    symbol R (equation φ) k (map φ (column ℤ e)) ∈
      LinearMap.range (vectorRealize (equation φ)) := by
  rw [standard_column φ e hs, symbol_smul, ← ht, ← hk]
  exact (LinearMap.range (vectorRealize (equation φ))).smul_mem 6
    (basis_mem_range (equation φ) s)

theorem integral_column_lower {R : Type*} [CommRing R]
    (φ : MvPolynomial (Fin 40) ℤ →+* R) {n : ℕ} (e : Index n)
    (hs : ¬ Standard e) (k : ℕ) :
    symbol R (equation φ) (k + 1) (map φ (column ℤ e)) =
      symbol R (equation φ) k
        (map φ (∑ i : Fin 6, pderiv i (jacobianMultiplier ℤ e i))) := by
  rw [column_jacobian ℤ e hs]
  simp only [map_sum, map_mul, ← pderiv_map]
  rw [symbol_sum, symbol_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact divergence R (equation φ) k i _

theorem degree_zero_vanish {R : Type*} [CommRing R] (P : MvPolynomial (Fin 6) R)
    (hP : HG P (grade 0 1)) : P = 0 := by
  ext d
  by_contra hd
  have he : toExp (fun i ↦ d i) = d := by ext i; rfl
  have hc := (weight_iff (fun i ↦ d i) 0).mp (he.symm ▸ hP hd)
  have hd0 := hc.1
  have hy := hc.2.1
  unfold totalDeg at hd0
  unfold yParity at hy
  omega

theorem reduce_step {R : Type*} [CommRing R] (φ : MvPolynomial (Fin 40) ℤ →+* R)
    (k n : ℕ) (hd : IsUnit (φ (frameDet ℤ (n + 6))))
    (hstandard : ∀ e : Index (n + 6), Standard e →
      symbol R (equation φ) (k + 1) (map φ (column ℤ e)) ∈
        LinearMap.range (vectorRealize (equation φ)))
    (hlower : Reduces φ k n) : Reduces φ (k + 1) (n + 6) := by
  classical
  intro P hP hP0 hP1
  obtain ⟨c, hc⟩ := exists_integral_column_expansion φ (n + 6) hd P hP hP0 hP1
  rw [← hc, symbol_sum]
  apply (LinearMap.range (vectorRealize (equation φ))).sum_mem
  intro e _
  rw [symbol_smul]
  apply (LinearMap.range (vectorRealize (equation φ))).smul_mem
  by_cases hs : Standard e
  · exact hstandard e hs
  · rw [integral_column_lower φ e hs k]
    apply hlower
    · exact map_hg φ (lower_hg ℤ e)
    · rw [← map_rename, rename_lower ℤ e perm0 (orbit_image_perm0 _)]
    · rw [← map_rename, rename_lower ℤ e perm1 (orbit_image_perm1 _)]

theorem reductions {R : Type*} [CommRing R] (φ : MvPolynomial (Fin 40) ℤ →+* R)
    (h6 : IsUnit (φ (frameDet ℤ 6))) (h12 : IsUnit (φ (frameDet ℤ 12)))
    (h18 : IsUnit (φ (frameDet ℤ 18))) (h24 : IsUnit (φ (frameDet ℤ 24))) :
    Reduces φ 1 6 ∧ Reduces φ 2 12 ∧ Reduces φ 3 18 ∧ Reduces φ 4 24 := by
  have h0 : Reduces φ 0 0 := by
    intro P hP _ _
    rw [degree_zero_vanish P hP, symbol_zero]
    exact (LinearMap.range (vectorRealize (equation φ))).zero_mem
  have hr6 : Reduces φ 1 6 := reduce_step φ 0 0 h6 (fun e hs ↦ by
    obtain ⟨a, ha⟩ := bounded6_complete e hs
    exact standard_column_mem φ e hs (.inl a) ha rfl) h0
  have hr12 : Reduces φ 2 12 := reduce_step φ 1 6 h12 (fun e hs ↦ by
    obtain ⟨a, ha⟩ := bounded12_complete e hs
    exact standard_column_mem φ e hs (.inr (.inl a)) ha rfl) hr6
  have hr18 : Reduces φ 3 18 := reduce_step φ 2 12 h18 (fun e hs ↦ by
    obtain ⟨a, ha⟩ := bounded18_complete e hs
    exact standard_column_mem φ e hs (.inr (.inr a)) ha rfl) hr12
  exact ⟨hr6, hr12, hr18, reduce_step φ 3 18 h24
    (fun e hs ↦ (no_standard_top e hs).elim) hr18⟩

theorem deriv_orbit_zero {R : Type*} [CommRing R] [Algebra ℤ R]
    (D : Derivation ℤ R R) (t : Tuple) : coefficientDerivation D (orbitPoly R t) = 0 := by
  simp only [orbitPoly, map_sum, coefficientDerivation_monomial,
    Derivation.map_one_eq_zero, map_zero, Finset.sum_const_zero]

theorem velocity_eq {R : Type*} [CommRing R] [Algebra ℤ R]
    (φ : MvPolynomial (Fin 40) ℤ →+* R) (D : Derivation ℤ R R) :
    coefficientDerivation D (equation φ) =
      ∑ e : Fin 40, C (D (φ (X e))) * orbitPoly R (E40 e) := by
  simp only [equation, universalF, map_sum, map_mul, map_C, orbitPoly_map]
  apply Finset.sum_congr rfl
  intro e _
  rw [Derivation.leibniz, coefficientDerivation_C, deriv_orbit_zero]
  simp only [smul_eq_mul, zero_mul, zero_add, mul_comm]

theorem velocity_hg {R : Type*} [CommRing R] [Algebra ℤ R]
    (φ : MvPolynomial (Fin 40) ℤ →+* R) (D : Derivation ℤ R R) :
    HG (coefficientDerivation D (equation φ)) (grade 6 0) := by
  classical
  rw [velocity_eq]
  apply (weightedHomogeneousSubmodule R weight _).sum_mem
  intro e _
  have ho := orbit_homogeneous R (E40 e) (E40_pairedEven e)
  rw [weight_character _ 0 (E40_even e) (E40_pairedEven e), E40_deg] at ho
  simpa using (isWeightedHomogeneous_C weight (D (φ (X e)))).mul ho

theorem velocity_fixed {R : Type*} [CommRing R] [Algebra ℤ R]
    (φ : MvPolynomial (Fin 40) ℤ →+* R) (D : Derivation ℤ R R) (σ : Perm)
    (hσ : ∀ t, (orbitFinset t).image (transform σ) = orbitFinset t) :
    rename σ (coefficientDerivation D (equation φ)) = coefficientDerivation D (equation φ) := by
  rw [velocity_eq]
  have ho (e : Fin 40) := rename_orbitPoly (R := R) σ (E40 e) (hσ (E40 e))
  simp only [map_sum, map_mul, rename_C, ho]

theorem vectorRealize_apply {R : Type*} [CommRing R] (F : MvPolynomial (Fin 6) R)
    (v : Label → R) : vectorRealize F v = ∑ s : Label, v s • basisSymbol F s := rfl

theorem connection_basis_mem_range {R : Type*} [CommRing R] [Algebra ℤ R]
    (φ : MvPolynomial (Fin 40) ℤ →+* R)
    (h6 : IsUnit (φ (frameDet ℤ 6))) (h12 : IsUnit (φ (frameDet ℤ 12)))
    (h18 : IsUnit (φ (frameDet ℤ 18))) (h24 : IsUnit (φ (frameDet ℤ 24)))
    (D : Derivation ℤ R R) (s : Label) :
    connection D (equation φ) (basisSymbol (equation φ) s) ∈
      LinearMap.range (vectorRealize (equation φ)) := by
  classical
  have hred := reductions φ h6 h12 h18 h24
  have hprod (s : Label) :
      HG (orbitPoly R (labelTuple s) * coefficientDerivation D (equation φ))
        (grade (totalDeg (labelTuple s) + 6) 1) := by
    have ho := orbit_homogeneous R (labelTuple s) (labelTuple_pairedEven s)
    rw [weight_character _ 1 (labelTuple_odd s) (labelTuple_pairedEven s)] at ho
    simp only [Nat.cast_one] at ho
    have hh := ho.mul (velocity_hg φ D)
    have he : grade (totalDeg (labelTuple s)) 1 + grade 6 0 =
        grade (totalDeg (labelTuple s) + 6) 1 := by ext <;> simp [grade]
    rw [he] at hh
    exact hh
  have hfixed (s : Label) (σ : Perm)
      (hσ : ∀ t, (orbitFinset t).image (transform σ) = orbitFinset t) :
      rename σ (orbitPoly R (labelTuple s) * coefficientDerivation D (equation φ)) =
        orbitPoly R (labelTuple s) * coefficientDerivation D (equation φ) := by
    rw [map_mul, rename_orbitPoly σ (labelTuple s) (hσ _), velocity_fixed φ D σ hσ]
  have hcol (s : Label) : connection D (equation φ) (basisSymbol (equation φ) s) ∈
      LinearMap.range (vectorRealize (equation φ)) := by
    simp only [basisSymbol, connection_symbol, deriv_orbit_zero, symbol_zero, zero_sub]
    apply (LinearMap.range (vectorRealize (equation φ))).neg_mem
    rcases s with a | (a | a)
    · apply hred.2.1 _ _ (hfixed (.inl a) perm0 orbit_image_perm0)
        (hfixed (.inl a) perm1 orbit_image_perm1)
      simpa [labelTuple, B6_deg] using hprod (.inl a)
    · apply hred.2.2.1 _ _ (hfixed (.inr (.inl a)) perm0 orbit_image_perm0)
        (hfixed (.inr (.inl a)) perm1 orbit_image_perm1)
      simpa [labelTuple, B12_deg] using hprod (.inr (.inl a))
    · apply hred.2.2.2 _ _ (hfixed (.inr (.inr a)) perm0 orbit_image_perm0)
        (hfixed (.inr (.inr a)) perm1 orbit_image_perm1)
      simpa [labelTuple, B18_deg] using hprod (.inr (.inr a))
  exact hcol s

/-- Integral Griffiths reduction produces connection matrices over every coefficient ring
where the four integral frame determinants are units. -/
theorem exists_vector_connection {R : Type*} [CommRing R] [Algebra ℤ R]
    (φ : MvPolynomial (Fin 40) ℤ →+* R)
    (h6 : IsUnit (φ (frameDet ℤ 6))) (h12 : IsUnit (φ (frameDet ℤ 12)))
    (h18 : IsUnit (φ (frameDet ℤ 18))) (h24 : IsUnit (φ (frameDet ℤ 24)))
    (D : Derivation ℤ R R) :
    ∃ B : Matrix Label Label R, ∀ v : Label → R,
      vectorRealize (equation φ) (fun i ↦ D (v i) + B.mulVec v i) =
        connection D (equation φ) (vectorRealize (equation φ) v) := by
  classical
  have hcol (s : Label) : connection D (equation φ) (basisSymbol (equation φ) s) ∈
      LinearMap.range (vectorRealize (equation φ)) :=
    connection_basis_mem_range φ h6 h12 h18 h24 D s
  choose A hA using hcol
  let B : Matrix Label Label R := fun i j ↦ A j i
  have hB (v : Label → R) : vectorRealize (equation φ) (B.mulVec v) =
      ∑ j, v j • connection D (equation φ) (basisSymbol (equation φ) j) := by
    rw [vectorRealize_apply]
    change (∑ i, (∑ j, B i j * v j) • basisSymbol (equation φ) i) = _
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← hA j, vectorRealize_apply]
    simp only [B, Finset.smul_sum, smul_smul, mul_comm]
  refine ⟨B, fun v ↦ ?_⟩
  change vectorRealize (equation φ) ((fun i ↦ D (v i)) + B.mulVec v) = _
  rw [map_add, hB, vectorRealize_apply, vectorRealize_apply]
  simp only [map_sum, connection_smul, Finset.sum_add_distrib, add_comm]

theorem universal_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map (map φ) (universalF R) = universalF S := by
  simp only [universalF, map_sum, map_mul, map_C, map_X, orbitPoly_map]

theorem connection_spec_of_columns {R : Type*} [CommRing R] [Algebra ℤ R]
    (F : MvPolynomial (Fin 6) R) (D : Derivation ℤ R R) (B : Matrix Label Label R)
    (hB : ∀ s : Label, vectorRealize F (fun i ↦ B i s) = connection D F (basisSymbol F s))
    (v : Label → R) : vectorRealize F (fun i ↦ D (v i) + B.mulVec v i) =
      connection D F (vectorRealize F v) := by
  classical
  have hm : vectorRealize F (B.mulVec v) =
      ∑ j, v j • connection D F (basisSymbol F j) := by
    rw [vectorRealize_apply]
    change (∑ i, (∑ j, B i j * v j) • basisSymbol F i) = _
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← hB j, vectorRealize_apply]
    simp only [Finset.smul_sum, smul_smul, mul_comm]
  change vectorRealize F ((fun i ↦ D (v i)) + B.mulVec v) = _
  rw [map_add, hm, vectorRealize_apply, vectorRealize_apply]
  simp only [map_sum, connection_smul, Finset.sum_add_distrib, add_comm]

theorem connection_columns_baseChange {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℤ R] [Algebra ℤ S] (ρ : R →+* S)
    (F : MvPolynomial (Fin 6) R) (G : MvPolynomial (Fin 6) S) (hF : map ρ F = G)
    (D : Derivation ℤ R R) (E : Derivation ℤ S S) (hD : ∀ a, E (ρ a) = ρ (D a))
    (B : Matrix Label Label R)
    (hB : ∀ s : Label, vectorRealize F (fun i ↦ B i s) = connection D F (basisSymbol F s))
    (s : Label) : vectorRealize G (fun i ↦ (B.map ρ) i s) =
      connection E G (basisSymbol G s) := by
  subst G
  exact (specialize_vectorRealize ρ F (fun i ↦ B i s)).symm.trans
    ((congrArg (specialize ρ F) (hB s)).trans
      ((specialize_connection ρ D E hD F (basisSymbol F s)).trans
        (congrArg (connection E (map ρ F)) (specialize_basisSymbol ρ F s))))

end Sector

abbrev ParamPolyZ := MvPolynomial (Fin 40) ℤ

/-- Integral coefficient ring for reduction at every prime greater than six. -/
abbrev OpenCoefficientsZ := Localization.Away denominatorZ

abbrev toOpenZ : ParamPolyZ →+* OpenCoefficientsZ := algebraMap ParamPolyZ OpenCoefficientsZ

abbrev openFZ : MvPolynomial (Fin 6) OpenCoefficientsZ := Sector.equation toOpenZ

theorem open_frame_unitsZ :
    IsUnit (toOpenZ (frameDet ℤ 6)) ∧ IsUnit (toOpenZ (frameDet ℤ 12)) ∧
      IsUnit (toOpenZ (frameDet ℤ 18)) ∧ IsUnit (toOpenZ (frameDet ℤ 24)) := by
  have h : IsUnit (toOpenZ denominatorZ) := IsLocalization.Away.algebraMap_isUnit denominatorZ
  simpa only [denominatorZ, map_mul, IsUnit.mul_iff, and_assoc] using h

def openPartialZ (e : Fin 40) : Derivation ℤ OpenCoefficientsZ OpenCoefficientsZ :=
  localizedDerivation (Submonoid.powers denominatorZ) (pderivInt e)

@[simp] theorem openPartialZ_toOpenZ (e : Fin 40) (p : ParamPolyZ) :
    openPartialZ e (toOpenZ p) = toOpenZ (pderiv e p) := by
  rw [openPartialZ, localizedDerivation_algebraMap, pderivInt_apply]

/-- Scalar extension of the integral coefficient open to the complex coefficient open. -/
def integralToOpen : OpenCoefficientsZ →+* OpenCoefficients :=
  IsLocalization.Away.lift denominatorZ
    (g := toOpen.comp (map (Int.castRingHom ℂ)))
    (show IsUnit (toOpen denominator) from IsLocalization.Away.algebraMap_isUnit denominator)

@[simp] theorem integralToOpen_toOpenZ (p : ParamPolyZ) :
    integralToOpen (toOpenZ p) = toOpen (map (Int.castRingHom ℂ) p) :=
  IsLocalization.Away.lift_eq denominatorZ _ p

theorem openFZ_toOpen : map integralToOpen openFZ = openF := by
  rw [openFZ, Sector.equation, MvPolynomial.map_map]
  have hc : integralToOpen.comp toOpenZ = toOpen.comp (map (Int.castRingHom ℂ)) :=
    RingHom.ext integralToOpen_toOpenZ
  rw [hc, ← MvPolynomial.map_map, Sector.universal_map]

theorem partial_integralToOpen (e : Fin 40) (a : OpenCoefficientsZ) :
    openPartial e (integralToOpen a) = integralToOpen (openPartialZ e a) := by
  apply derivation_commutes_of_algebraMap (Submonoid.powers denominatorZ)
    (openPartialZ e) (openPartial e) integralToOpen
  intro p
  rw [integralToOpen_toOpenZ, openPartial_toOpen, openPartialZ_toOpenZ,
    integralToOpen_toOpenZ, pderiv_map]

private theorem regularConnectionZ_exists (e : Fin 40) :
    ∃ B : Matrix Label Label OpenCoefficientsZ, ∀ s : Label,
      vectorRealize openFZ (fun i ↦ B i s) =
        connection (openPartialZ e) openFZ (basisSymbol openFZ s) := by
  classical
  have h (s : Label) := Sector.connection_basis_mem_range toOpenZ
    open_frame_unitsZ.1 open_frame_unitsZ.2.1 open_frame_unitsZ.2.2.1
      open_frame_unitsZ.2.2.2 (openPartialZ e) s
  choose A hA using h
  exact ⟨fun i j ↦ A j i, hA⟩

/-- The integral Gauss–Manin connection in the 168 orbit symbols. -/
def regularConnectionZ (e : Fin 40) : Matrix Label Label OpenCoefficientsZ :=
  (regularConnectionZ_exists e).choose

theorem regularConnectionZ_column (e : Fin 40) (s : Label) :
    vectorRealize openFZ (fun i ↦ regularConnectionZ e i s) =
      connection (openPartialZ e) openFZ (basisSymbol openFZ s) :=
  (regularConnectionZ_exists e).choose_spec s

theorem regularConnectionZ_spec (e : Fin 40) (v : Label → OpenCoefficientsZ) :
    vectorRealize openFZ (fun i ↦ openPartialZ e (v i) + (regularConnectionZ e).mulVec v i) =
      connection (openPartialZ e) openFZ (vectorRealize openFZ v) :=
  Sector.connection_spec_of_columns openFZ (openPartialZ e) (regularConnectionZ e)
    (regularConnectionZ_column e) v

/-- The regular complex connection is obtained from the integral model by scalar extension. -/
def regularConnection (e : Fin 40) : Matrix Label Label OpenCoefficients :=
  (regularConnectionZ e).map integralToOpen

theorem regularConnection_integral (e : Fin 40) :
    (regularConnectionZ e).map integralToOpen = regularConnection e := rfl

theorem regularConnection_column (e : Fin 40) (s : Label) :
    vectorRealize openF (fun i ↦ regularConnection e i s) =
      connection (openPartial e) openF (basisSymbol openF s) :=
  Sector.connection_columns_baseChange integralToOpen openFZ openF openFZ_toOpen
    (openPartialZ e) (openPartial e) (partial_integralToOpen e) (regularConnectionZ e)
    (regularConnectionZ_column e) s

theorem regularConnection_spec (e : Fin 40) (v : Label → OpenCoefficients) :
    vectorRealize openF (fun i ↦ openPartial e (v i) + (regularConnection e).mulVec v i) =
      connection (openPartial e) openF (vectorRealize openF v) :=
  Sector.connection_spec_of_columns openF (openPartial e) (regularConnection e)
    (regularConnection_column e) v

theorem mapped_regularConnection_spec (e : Fin 40) (v : Label → GenericField) :
    vectorRealize genericF
      (fun i ↦ genericPartial e (v i) + ((regularConnection e).map toGeneric).mulVec v i) =
      connection (genericPartial e) genericF (vectorRealize genericF v) :=
  Sector.connection_spec_of_columns genericF (genericPartial e)
    ((regularConnection e).map toGeneric)
    (Sector.connection_columns_baseChange toGeneric.toRingHom openF genericF openF_toGeneric
      (openPartial e) (genericPartial e) (partial_toGeneric e) (regularConnection e)
        (regularConnection_column e)) v

theorem regularFrameKernel_stable (e : Fin 40) (v : Label → OpenCoefficients)
    (hv : v ∈ regularFrameKernel) :
    (fun i ↦ openPartial e (v i) + (regularConnection e).mulVec v i) ∈ regularFrameKernel :=
  regularFrameKernel_stable_of_connection e (regularConnection e)
    (mapped_regularConnection_spec e) v hv

/-- Every differentiated basis symbol has a unique regular vector of orbit coordinates. -/
theorem regularConnection_unique (e : Fin 40) (s : Label) :
    ∃! v : Label → OpenCoefficients, vectorRealize openF v =
      connection (openPartial e) openF (basisSymbol openF s) := by
  refine ⟨fun i ↦ regularConnection e i s, regularConnection_column e s, ?_⟩
  intro v hv
  exact open_vectorRealize_injective (hv.trans (regularConnection_column e s).symm)

theorem open_velocity (e : Fin 40) :
    coefficientDerivation (openPartial e) openF = orbitPoly OpenCoefficients (E40 e) := by
  rw [openF, coefficientDerivation_map toOpen (pderivInt e) (openPartial e)
    (fun p ↦ by rw [openPartial_toOpen, pderivInt_apply])]
  rw [universalF_velocity ℂ e, orbitPoly_map]

/-- Full sector reduction of every parameter monomial times an orbit basis numerator. -/
theorem orbitProduct_reduction (e : Fin 40) (s : Label) :
    ∃! v : Label → OpenCoefficients, vectorRealize openF v =
      symbol OpenCoefficients openF (labelPole s)
        (orbitPoly OpenCoefficients (E40 e) * orbitPoly OpenCoefficients (labelTuple s)) := by
  have hs : labelPole s - 1 + 1 = labelPole s := by
    rcases s with a | (a | a) <;> rfl
  have he : vectorRealize openF (fun i ↦ -regularConnection e i s) =
      symbol OpenCoefficients openF (labelPole s)
        (orbitPoly OpenCoefficients (E40 e) * orbitPoly OpenCoefficients (labelTuple s)) := by
    change vectorRealize openF (-(fun i ↦ regularConnection e i s)) = _
    rw [map_neg, regularConnection_column]
    simp only [basisSymbol, connection_symbol, Sector.deriv_orbit_zero, symbol_zero,
      zero_sub, neg_neg, open_velocity, hs, mul_comm]
  exact ⟨fun i ↦ -regularConnection e i s, he, fun v hv ↦
    open_vectorRealize_injective (hv.trans he.symm)⟩

end QcrJacobianFrame

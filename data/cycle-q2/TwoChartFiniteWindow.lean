import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.Tactic

/-!
# Finite generation of a two-chart coherent cokernel

Development-compiled and independently kernel-replayed with Lean 4.36.0
against the pinned proposal environment. This module alone does not
establish the geometric bindings or protected proposal acceptance.

For a finite morphism to a relative projective line, let M be the module
on its Laurent overlap and let U,V be the images of the two chart modules.
Multiplication by t preserves U; multiplication by t⁻¹ preserves V.
Generators of the first chart generate M over the Laurent ring, and each
has a sufficiently negative shift in V by localization on the second chart.

The proof below exhibits the finite range of powers which spans M/(U+V).
It does not assume finite generation of that quotient or a cohomology
base-change theorem.
-/

noncomputable section

namespace CycleQ2TwoChartFiniteWindow

open LaurentPolynomial

variable {B M : Type*} [CommRing B] [AddCommGroup M]
  [Module B M] [Module (LaurentPolynomial B) M]
  [IsScalarTower B (LaurentPolynomial B) M]

def shift (n : ℤ) (x : M) : M := (T n : LaurentPolynomial B) • x

local notation "shiftB" => shift (B := B)

omit [Module B M] [IsScalarTower B (LaurentPolynomial B) M] in
@[simp] theorem shift_zero (x : M) : shiftB 0 x = x := by
  simp [shift]

omit [Module B M] [IsScalarTower B (LaurentPolynomial B) M] in
theorem shift_shift (n m : ℤ) (x : M) :
    shiftB n (shiftB m x) = shiftB (n + m) x := by
  simp only [shift, ← mul_smul, ← T_add]

variable (U V : Submodule B M)

omit [IsScalarTower B (LaurentPolynomial B) M] in
theorem positive_shift_mem
    (hU : ∀ x ∈ U, shiftB 1 x ∈ U) (x : M) (hx : x ∈ U) (n : ℕ) :
    shiftB (n : ℤ) x ∈ U := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
      have h := hU _ ih
      rw [shift_shift] at h
      convert h using 1; congr 1; omega

omit [IsScalarTower B (LaurentPolynomial B) M] in
theorem negative_shift_mem
    (hV : ∀ x ∈ V, shiftB (-1) x ∈ V) (x : M) (hx : x ∈ V) (n : ℕ) :
    shiftB (-(n : ℤ)) x ∈ V := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
      have h := hV _ ih
      rw [shift_shift] at h
      convert h using 1; congr 1; omega

section Window

variable {ι : Type*} [Fintype ι] (e : ι → M) (N : ℕ)

/-- A finite, explicit spanning family; the redundant exponent zero
is included to avoid a separate empty-interval convention. -/
def window : ι × Fin N → M ⧸ (U ⊔ V) :=
  fun a => (U ⊔ V).mkQ (shiftB (-(a.2.val : ℤ)) (e a.1))

omit [Fintype ι] in
/-- Only finitely many negative Laurent powers survive the two chart images. -/
theorem window_spans
    (hU : ∀ x ∈ U, shiftB 1 x ∈ U)
    (hV : ∀ x ∈ V, shiftB (-1) x ∈ V)
    (he : ∀ i, e i ∈ U)
    (hN : ∀ i, shiftB (-(N : ℤ)) (e i) ∈ V)
    (hspan : Submodule.span (LaurentPolynomial B) (Set.range e) = ⊤) :
    Submodule.span B (Set.range (window U V e N)) = ⊤ := by
  classical
  let S := Submodule.span B (Set.range (window U V e N))
  have power_mem (i : ι) (n : ℤ) :
      (U ⊔ V).mkQ (shiftB n (e i)) ∈ S := by
    by_cases hn : 0 ≤ n
    · have hu : shiftB n (e i) ∈ U := by
        simpa only [Int.toNat_of_nonneg hn] using
          positive_shift_mem U hU (e i) (he i) n.toNat
      have hz : (U ⊔ V).mkQ (shiftB n (e i)) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_left hu)
      rw [hz]
      exact S.zero_mem
    · by_cases hlow : n ≤ -(N : ℤ)
      · let a : ℕ := (-(N : ℤ) - n).toNat
        have ha : (a : ℤ) = -(N : ℤ) - n :=
          Int.toNat_of_nonneg (by omega)
        have hv : shiftB n (e i) ∈ V := by
          have h := negative_shift_mem V hV _ (hN i) a
          rw [shift_shift] at h
          have hexp : -(a : ℤ) + -(N : ℤ) = n := by omega
          rwa [hexp] at h
        have hz : (U ⊔ V).mkQ (shiftB n (e i)) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_right hv)
        rw [hz]
        exact S.zero_mem
      · let j : Fin N := ⟨(-n).toNat, by omega⟩
        have hj : -(j.val : ℤ) = n := by
          dsimp [j]
          rw [Int.toNat_of_nonneg (by omega)]
          omega
        have h : window U V e N (i,j) ∈ S := Submodule.subset_span
          (Set.mem_range_self (f := window U V e N) (i,j))
        change (U ⊔ V).mkQ (shiftB (-(j.val : ℤ)) (e i)) ∈ S at h
        rwa [hj] at h
  have coefficient_mem (a : LaurentPolynomial B) (i : ι) :
      (U ⊔ V).mkQ (a • e i) ∈ S := by
    induction a using LaurentPolynomial.induction_on' with
    | add a b ha hb =>
        rw [add_smul, map_add]
        exact S.add_mem ha hb
    | C_mul_T n b =>
        have heq : (C b * T n : LaurentPolynomial B) • e i =
            b • shiftB n (e i) := by
          rw [mul_smul]
          exact IsScalarTower.algebraMap_smul (LaurentPolynomial B) b (shiftB n (e i))
        rw [heq, map_smul]
        exact S.smul_mem b (power_mem i n)
  have all_mem (x : M) : (U ⊔ V).mkQ x ∈ S := by
    have hx : x ∈ Submodule.span (LaurentPolynomial B) (Set.range e) := by
      rw [hspan]
      trivial
    rw [← Finsupp.range_linearCombination] at hx
    obtain ⟨a, rfl⟩ := hx
    change (U ⊔ V).mkQ (∑ i ∈ a.support, a i • e i) ∈ S
    rw [map_sum]
    exact S.sum_mem (fun i _ => coefficient_mem (a i) i)
  apply top_unique
  intro x _
  obtain ⟨x, rfl⟩ := (U ⊔ V).mkQ_surjective x
  exact all_mem x

/-- A finite Laurent generation set plus the two actual chart conditions
implies finiteness over the coefficient ring. -/
theorem quotient_finite
    (hU : ∀ x ∈ U, shiftB 1 x ∈ U)
    (hV : ∀ x ∈ V, shiftB (-1) x ∈ V)
    (he : ∀ i, e i ∈ U)
    (hN : ∀ i, shiftB (-(N : ℤ)) (e i) ∈ V)
    (hspan : Submodule.span (LaurentPolynomial B) (Set.range e) = ⊤) :
    Module.Finite B (M ⧸ (U ⊔ V)) := by
  apply Module.Finite.of_fg_top
  rw [← window_spans U V e N hU hV he hN hspan]
  exact Submodule.fg_span (Set.finite_range (window U V e N))

end Window

omit [IsScalarTower B (LaurentPolynomial B) M] in
/-- Clearing finitely many local denominators gives the common exponent
used by the explicit finite window. -/
theorem common_negative_shift
    {ι : Type*} [Fintype ι] (e : ι → M)
    (hV : ∀ x ∈ V, shiftB (-1) x ∈ V)
    (clear : ∀ i, ∃ n : ℕ, shiftB (-(n : ℤ)) (e i) ∈ V) :
    ∃ N : ℕ, ∀ i, shiftB (-(N : ℤ)) (e i) ∈ V := by
  classical
  choose n hn using clear
  let N := Finset.univ.sup n
  refine ⟨N, fun i => ?_⟩
  have hle : n i ≤ N := Finset.le_sup (Finset.mem_univ i)
  have h := negative_shift_mem V hV _ (hn i) (N - n i)
  rw [shift_shift] at h
  have hexp : -((N - n i : ℕ) : ℤ) + -(n i : ℤ) = -(N : ℤ) := by omega
  rwa [hexp] at h

/-- Form convenient for a finite coherent module on a relative projective line.
The clearing hypothesis is the denominator property on the infinity chart. -/
theorem quotient_finite_of_localization
    {ι : Type*} [Fintype ι] (e : ι → M)
    (hU : ∀ x ∈ U, shiftB 1 x ∈ U)
    (hV : ∀ x ∈ V, shiftB (-1) x ∈ V)
    (he : ∀ i, e i ∈ U)
    (clear : ∀ i, ∃ n : ℕ, shiftB (-(n : ℤ)) (e i) ∈ V)
    (hspan : Submodule.span (LaurentPolynomial B) (Set.range e) = ⊤) :
    Module.Finite B (M ⧸ (U ⊔ V)) := by
  obtain ⟨N,hN⟩ := common_negative_shift V e hV clear
  exact quotient_finite U V e N hU hV he hN hspan

end CycleQ2TwoChartFiniteWindow

#print axioms CycleQ2TwoChartFiniteWindow.quotient_finite_of_localization

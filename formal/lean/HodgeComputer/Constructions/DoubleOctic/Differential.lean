import HodgeComputer.Constructions.DoubleOctic.Directions
import HodgeComputer.Constructions.ResidueCalculus.FiniteDifferentials
import HodgeComputer.Constructions.ResidueCalculus.PolynomialCalculus
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# Independent coordinates by differentiation

Over the rationals it suffices to realize independent first derivatives
of the proposed coordinates. Every relation would then have all its
partial derivatives as relations. Induction on total degree rules this
out. The required derivations on rational function fields are obtained
by the quotient rule.
Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Differential

open MvPolynomial ResidueCalculus
noncomputable section

variable {ι L : Type*} [Field L] [CharZero L]

theorem rat_zero (d : Derivation ℤ L L) (r : ℚ) :
    d (algebraMap ℚ L r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_rat_smul, Derivation.map_one_eq_zero, smul_zero]

theorem drop {k : Type*} [Field k] {p : MvPolynomial ι k} {n : ℕ} (h : p.totalDegree ≤ n+1) (i : ι) :
    (pderiv i p).totalDegree ≤ n := by
  apply Finset.sup_le
  intro a ha
  have hn := mem_support_iff.mp ha
  rw [coeff_pderiv] at hn
  have hle := (le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hn))).trans h
  change Finsupp.degree (a + Finsupp.single i 1) ≤ _ at hle
  rw [map_add, Finsupp.degree_single] at hle
  exact Nat.le_of_succ_le_succ hle

theorem constant {k : Type*} [Field k] [CharZero k] (p : MvPolynomial ι k) (h : ∀ i, pderiv i p = 0) :
    p = C (p.coeff 0) := by
  classical
  ext a
  by_cases ha : a = 0
  · simp [ha]
  have hi : ∃ i, 1 ≤ a i := by
    by_contra! h
    exact ha (Finsupp.ext fun i => Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (h i)))
  obtain ⟨i, hi⟩ := hi
  have hm := coeff_pderiv (i := i) p (a - Finsupp.single i 1)
  rw [h, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)] at hm
  change (0 : k) = _ at hm
  have hn : p.coeff a = 0 := (mul_eq_zero.mp hm.symm).resolve_right (by
    rw [← Nat.cast_add_one]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  simp [hn, coeff_C, Ne.symm ha]

section Finite
variable [Fintype ι]

theorem chain [DecidableEq ι] (x : ι → L) (d : Derivation ℤ L L) (p : MvPolynomial ι ℚ) :
    d (aeval x p) = ∑ i, aeval x (pderiv i p) * d (x i) := by
  simp only [aeval_eq_eval₂Hom]
  exact derivation_eval₂_chain d _ _ (rat_zero d) p

theorem independent (x : ι → L)
    (h : ∀ v : ι → L, ∃ d : Derivation ℤ L L, ∀ i, d (x i) = v i) :
    AlgebraicIndependent ℚ x := by
  classical
  rw [algebraicIndependent_iff]
  intro p hp
  suffices hc : ∀ n (q : MvPolynomial ι ℚ), q.totalDegree ≤ n → aeval x q = 0 → q = 0 from
    hc _ _ le_rfl hp
  intro n
  induction n with
  | zero =>
    intro q hq he
    have hc := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hq)
    rw [hc, aeval_C] at he
    rw [hc, (algebraMap ℚ L).injective (he.trans (map_zero _).symm), map_zero]
  | succ n ih =>
    intro q hq he
    have hz (i : ι) : pderiv i q = 0 := by
      obtain ⟨d, hd⟩ := h (Pi.single i 1)
      apply ih _ (drop hq i)
      have he' := chain x d q
      rw [he, map_zero] at he'
      simpa [hd, Pi.single_apply] using he'.symm
    have hc := constant q hz
    rw [hc, aeval_C] at he
    rw [hc, (algebraMap ℚ L).injective (he.trans (map_zero _).symm), map_zero]

end Finite

variable (F : Type*) [Field F] [CharZero F] [Algebra (MvPolynomial ι ℚ) F]
  [IsFractionRing (MvPolynomial ι ℚ) F]

def variableAt (i : ι) : F := algebraMap (MvPolynomial ι ℚ) F (X i)

variable {F}
def along (v : ι → F) : Derivation ℤ F F :=
  FieldValuedFraction.extend ((mkDerivation ℚ v).restrictScalars ℤ)

@[simp] theorem along_X (v : ι → F) (i : ι) :
    along v (variableAt F i) = v i := by
  exact (FieldValuedFraction.extend_map (P := MvPolynomial ι ℚ) (F := F)
    ((mkDerivation ℚ v).restrictScalars ℤ) (X i)).trans (mkDerivation_X ℚ v i)

theorem free [Fintype ι] : AlgebraicIndependent ℚ (variableAt (ι := ι) F) :=
  independent _ fun v => ⟨along v, along_X v⟩

end
end DoubleOctic.Differential

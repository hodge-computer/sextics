import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# The original full invariant polynomial and weighted grading

Exact generic declarations extracted from pinned aa6b96f sources.
Original public names and mathematical definitions are retained.
Extraction provenance is recorded in continuation-evidence/foundations.
Prepared with OpenAI ChatGPT assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidenceNormalForm

open MvPolynomial
variable {R : Type*} [CommRing R]

abbrev FullExponent := Fin 5 →₀ ℕ
def fullDegree (e : Fin 5 → ℕ) : ℕ := e 0 + e 1 + e 2 + e 3 + 2 * e 4
def fullCharacter (e : Fin 5 → ℕ) : ℕ := (2 * e 0 + 2 * e 1 + e 2) % 3

/-- All invariant monomials of the stated weighted degree; no search-selected
subset of the coefficients is used. -/
abbrev FullInvariantIndex (d : ℕ) :=
  {e : Fin 5 → Fin (d + 1) //
    fullDegree (fun i ↦ (e i).val) = d ∧ fullCharacter (fun i ↦ (e i).val) = 0}
def fullExponentOf {d : ℕ} (e : Fin 5 → Fin (d + 1)) : FullExponent :=
  ∑ i, Finsupp.single i (e i).val

@[simp] lemma fullExponentOf_apply {d : ℕ} (e : Fin 5 → Fin (d + 1)) (i : Fin 5) :
    fullExponentOf e i = (e i).val := by
  classical
  simp [fullExponentOf, Finsupp.single_apply]
def fullGrading : Fin 5 → ℕ × ZMod 3 :=
  ![(1, 2), (1, 2), (1, 1), (1, 0), (2, 0)]

theorem fullGrading_weight (e : FullExponent) :
    Finsupp.weight fullGrading e =
      (fullDegree e, ((2 * e 0 + 2 * e 1 + e 2 : ℕ) : ZMod 3)) := by
  rw [Finsupp.weight_eq_sum]
  apply Prod.ext <;>
    simp [fullGrading, fullDegree, Fin.sum_univ_succ, nsmul_eq_mul] <;> ring

theorem fullGrading_eq_iff (e : FullExponent) (d : ℕ) :
    Finsupp.weight fullGrading e = (d, 0) ↔ fullDegree e = d ∧ fullCharacter e = 0 := by
  rw [fullGrading_weight, Prod.mk.injEq]
  simp only [fullCharacter, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

def fullIndexOf {d : ℕ} (e : FullExponent)
    (he : Finsupp.weight fullGrading e = (d, 0)) : FullInvariantIndex d := by
  have hh := (fullGrading_eq_iff e d).mp he
  have hb : ∀ i, e i < d + 1 := by
    intro i
    have hd := hh.1
    simp only [fullDegree] at hd
    fin_cases i
    · change e 0 < d + 1
      omega
    · change e 1 < d + 1
      omega
    · change e 2 < d + 1
      omega
    · change e 3 < d + 1
      omega
    · change e 4 < d + 1
      omega
  exact ⟨fun i ↦ ⟨e i, hb i⟩, hh⟩

@[simp] lemma fullIndexOf_apply {d : ℕ} (e : FullExponent)
    (he : Finsupp.weight fullGrading e = (d, 0)) (i : Fin 5) :
    ((fullIndexOf e he).val i).val = e i := rfl

@[simp] lemma fullIndexOf_exponent {d : ℕ} (e : FullExponent)
    (he : Finsupp.weight fullGrading e = (d, 0)) :
    fullExponentOf (fullIndexOf e he).val = e := by
  ext i
  simp

theorem fullGrading_of_invariant {d : ℕ} (e : FullInvariantIndex d) :
    Finsupp.weight fullGrading (fullExponentOf e.val) = (d, 0) := by
  rw [fullGrading_weight]
  apply Prod.ext
  · simpa only [fullDegree, fullExponentOf_apply] using e.property.1
  · have hc := congrArg (fun n : ℕ ↦ (n : ZMod 3)) e.property.2
    simpa [fullCharacter] using hc
def fullInvariantPolynomial (d : ℕ) (c : FullInvariantIndex d → R) :
    MvPolynomial (Fin 5) R :=
  ∑ e, monomial (fullExponentOf e.val) (c e)

lemma fullExponentOf_injective {d : ℕ} :
    Function.Injective (fullExponentOf (d := d)) := by
  intro e f h
  funext i
  apply Fin.ext
  simpa only [fullExponentOf_apply] using congrArg (fun s : FullExponent ↦ s i) h

theorem fullInvariantPolynomial_coeff (d : ℕ) (c : FullInvariantIndex d → R)
    (e : FullInvariantIndex d) :
    (fullInvariantPolynomial d c).coeff (fullExponentOf e.val) = c e := by
  classical
  have heq (f : FullInvariantIndex d) :
      fullExponentOf f.val = fullExponentOf e.val ↔ f = e := by
    constructor
    · intro h
      exact Subtype.ext (fullExponentOf_injective h)
    · rintro rfl
      rfl
  simp [fullInvariantPolynomial, coeff_sum, coeff_monomial, heq]

/-- Every homogeneous invariant polynomial is exactly a member of the full
coefficient family, with its own monomial coefficients. -/
theorem fullInvariantPolynomial_of_homogeneous {d : ℕ} {p : MvPolynomial (Fin 5) R}
    (hp : p.IsWeightedHomogeneous fullGrading (d, 0)) :
    fullInvariantPolynomial d (fun e ↦ p.coeff (fullExponentOf e.val)) = p := by
  classical
  ext s
  by_cases hs : ∃ e : FullInvariantIndex d, fullExponentOf e.val = s
  · obtain ⟨e, rfl⟩ := hs
    exact fullInvariantPolynomial_coeff d _ e
  · have hp0 : p.coeff s = 0 := by
      by_contra hp0
      exact hs ⟨fullIndexOf s (hp hp0), fullIndexOf_exponent s (hp hp0)⟩
    rw [hp0]
    simp only [fullInvariantPolynomial, coeff_sum, coeff_monomial]
    apply Finset.sum_eq_zero
    intro e _
    have he : fullExponentOf e.val ≠ s := fun he ↦ hs ⟨e, he⟩
    simp [he]

theorem fullInvariantPolynomial_homogeneous (d : ℕ) (c : FullInvariantIndex d → R) :
    (fullInvariantPolynomial d c).IsWeightedHomogeneous fullGrading (d, 0) := by
  apply (weightedHomogeneousSubmodule R fullGrading (d, 0)).sum_mem
  intro e _
  exact isWeightedHomogeneous_monomial fullGrading _ _ (fullGrading_of_invariant e)

@[simp] theorem map_fullInvariantPolynomial {S : Type*} [CommRing S]
    (φ : R →+* S) (d : ℕ) (c : FullInvariantIndex d → R) :
    MvPolynomial.map φ (fullInvariantPolynomial d c) =
      fullInvariantPolynomial d (φ ∘ c) := by
  simp [fullInvariantPolynomial]

end CycleQ2IncidenceNormalForm

namespace CycleQ2GeometricIncidenceProj
open MvPolynomial CycleQ2IncidenceNormalForm
def geometricWeight : Fin 5 → ℕ := ![1, 1, 1, 1, 2]

theorem geometricWeight_weight (e : FullExponent) :
    Finsupp.weight geometricWeight e = fullDegree e := by
  rw [Finsupp.weight_eq_sum]
  simp [geometricWeight, fullDegree, Fin.sum_univ_succ, nsmul_eq_mul] <;> ring

theorem homogeneous_of_character {S : Type*} [CommRing S]
    {p : MvPolynomial (Fin 5) S} {d : ℕ} {χ : ZMod 3}
    (hp : p.IsWeightedHomogeneous fullGrading (d, χ)) :
    p.IsWeightedHomogeneous geometricWeight d := by
  intro e he
  rw [geometricWeight_weight]
  have hd := congrArg Prod.fst (hp he)
  simpa only [fullGrading_weight] using hd

abbrev PolynomialGrade (S : Type) [CommRing S] (d : ℕ) :
    Submodule S (MvPolynomial (Fin 5) S) :=
  weightedHomogeneousSubmodule S geometricWeight d


end CycleQ2GeometricIncidenceProj
end
#print axioms CycleQ2IncidenceNormalForm.fullInvariantPolynomial_of_homogeneous
#print axioms CycleQ2GeometricIncidenceProj.homogeneous_of_character

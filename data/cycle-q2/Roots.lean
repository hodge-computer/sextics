import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.Tactic.Ring

/-! A finite scalar extension for the cubic root and the discriminant of the pencil. -/
noncomputable section
namespace CycleJet

open Polynomial

private theorem root_in_splitting_field {K : Type} [Field K] (p : K[X])
    (hp : p.natDegree ≠ 0) : ∃ r : p.SplittingField, aeval r p = 0 := by
  have hdeg : (p.map (algebraMap K p.SplittingField)).natDegree ≠ 0 := by
    rw [natDegree_map_eq_of_injective (algebraMap K p.SplittingField).injective]
    exact hp
  obtain ⟨r, hr⟩ := (SplittingField.splits p).exists_eval_eq_zero
    (degree_ne_of_natDegree_ne hdeg)
  exact ⟨r, (eval_map_algebraMap p r).symm.trans hr⟩

/-- Adjoin the selected cubic root and then a square root of the discriminant. -/
theorem with_roots {K : Type} [Field K] [CharZero K] (a c f : K) (ha : a ≠ 0)
    {P : Prop}
    (use : ∀ (L : Type) [Field L] [CharZero L] [Algebra K L] [FiniteDimensional K L] (r b : L),
      algebraMap K L c = -algebraMap K L a*r^3-algebraMap K L f*r →
      (3*algebraMap K L a*r)^2-4*algebraMap K L a*(3*algebraMap K L a*r^2+
        algebraMap K L f) = b^2 → P) : P := by
  let p : K[X] := C a * X^3 + (C f * X + C c)
  have hp : p.natDegree = 3 := by
    have hlin : (C f * X + C c).natDegree ≤ 1 := by
      apply (natDegree_add_le _ _).trans
      exact max_le (by simpa using natDegree_C_mul_X_pow_le f 1) (by simp)
    exact (natDegree_add_eq_left_of_natDegree_lt
      (hlin.trans_lt (by rw [natDegree_C_mul_X_pow 3 a ha]; decide))).trans
        (natDegree_C_mul_X_pow 3 a ha)
  obtain ⟨r, hr⟩ := root_in_splitting_field p (by rw [hp]; decide)
  let E := p.SplittingField
  let i := algebraMap K E
  have hr' : i c = -i a*r^3-i f*r := by
    simp only [p, map_add, map_mul, map_pow, aeval_C, aeval_X] at hr
    change i a * r^3 + (i f*r + i c) = 0 at hr
    calc
      i c = (i a * r^3 + (i f*r + i c)) - i a*r^3 - i f*r := by ring
      _ = _ := by rw [hr]; ring
  let d : E := (3*i a*r)^2-4*i a*(3*i a*r^2+i f)
  let q : E[X] := X^2 - C d
  obtain ⟨b, hb⟩ := root_in_splitting_field q (by
    rw [show q.natDegree = 2 from natDegree_X_pow_sub_C d]; decide)
  let L := q.SplittingField
  let j := algebraMap E L
  let : FiniteDimensional K L := FiniteDimensional.trans K E L
  refine use L (j r) b ?_ ?_
  · rw [IsScalarTower.algebraMap_eq K E L]
    simpa only [i, j, RingHom.comp_apply, map_sub, map_mul, map_pow, map_neg] using
      congrArg j hr'
  · simp only [q, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at hb
    rw [IsScalarTower.algebraMap_eq K E L]
    simpa only [d, i, j, RingHom.comp_apply, map_sub, map_mul, map_pow, map_add,
      map_ofNat] using hb.symm

end CycleJet

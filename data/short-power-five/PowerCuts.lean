import Proposal.PowerEight
import HodgeComputer.Constructions.DoubleOctic.Dimension

/-!
# Three independent equations over the coefficient surface

After imposing the two linear equations in the third and sixth variables,
the second pair still cuts a nonzero equation in the remaining four variables.
The resulting prime chain gives a common denominator over the base field.
-/

set_option autoImplicit false

namespace Power.Eight

open MvPolynomial
noncomputable section

universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]

local notation "P" => MvPolynomial (Fin 6) L

/-- The two graph equations and the quadratic equation of the split construction. -/
def Cuts (Y : Fin 8 → P) : Prop :=
  ∃ (r l : Fin 2 → L) (q : Fin 3 → L),
    Y 0 = X 2 - (X 0 * C (r 0) + X 1 * C (r 1)) ∧
    Y 6 = X 5 - (X 0 * C (l 0) + X 1 * C (l 1)) ∧
    Y 2 = (X 2 + X 5 - (X 0 * C (l 0) + X 1 * C (l 1))) ^ 2 -
      (C (q 0) * X 3 ^ 2 + C (q 1) * X 3 * X 4 + C (q 2) * X 4 ^ 2) ∧ q 0 ≠ 0

private def first (r : Fin 2 → L) : P →+* P :=
  eval₂Hom C ![X 0, X 1, X 0 * C (r 0) + X 1 * C (r 1), X 3, X 4, X 5]

private def both (r l : Fin 2 → L) : P →+* P :=
  eval₂Hom C ![X 0, X 1, X 0 * C (r 0) + X 1 * C (r 1), X 3, X 4,
    X 0 * C (l 0) + X 1 * C (l 1)]

private theorem first_lt (r l : Fin 2 → L) :
    RingHom.ker (first r) < RingHom.ker (both r l) := by
  have hc : (both r l).comp (first r) = both r l := by
    apply ringHom_ext
    · simp [first, both]
    intro i
    fin_cases i <;> simp [first, both]
  refine lt_of_le_not_ge ?_ ?_
  · intro p hp
    change first r p = 0 at hp
    exact (DFunLike.congr_fun hc p).symm.trans ((congrArg (both r l) hp).trans (map_zero _))
  intro h
  have hp := h (show X 5 - (X 0 * C (l 0) + X 1 * C (l 1)) ∈ RingHom.ker (both r l) from
    by simp [RingHom.mem_ker, both])
  rw [RingHom.mem_ker] at hp
  have e := congrArg (eval ![0, 0, 0, 0, 0, (1 : L)]) hp
  simp [first] at e

private theorem first_ne (r : Fin 2 → L) : RingHom.ker (first r) ≠ ⊥ := by
  intro h
  have hp : X 2 - (X 0 * C (r 0) + X 1 * C (r 1)) ∈ RingHom.ker (first r) := by
    simp [RingHom.mem_ker, first]
  rw [h, Ideal.mem_bot] at hp
  have e := congrArg (eval ![0, 0, (1 : L), 0, 0, 0]) hp
  simp at e

private theorem both_lt {Y : Fin 8 → P} (hY : Cuts Y) (J : Ideal P)
    (h0 : Y 0 ∈ J) (h6 : Y 6 ∈ J) (h2 : Y 2 ∈ J) :
    ∃ r l : Fin 2 → L, RingHom.ker (both r l) < J := by
  obtain ⟨r, l, q, hR, hℓ, hQ, hq⟩ := hY
  rw [hR, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero] at h0
  rw [hℓ, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero] at h6
  have hc : (Ideal.Quotient.mk J).comp (both r l) = Ideal.Quotient.mk J := by
    apply ringHom_ext
    · simp [both]
    intro i
    fin_cases i <;> simp [both, h0, h6]
  refine ⟨r, l, lt_of_le_not_ge ?_ ?_⟩
  · intro p hp
    change both r l p = 0 at hp
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((DFunLike.congr_fun hc p).symm.trans
      ((congrArg (Ideal.Quotient.mk J) hp).trans (map_zero _)))
  intro h
  have he : both r l (Y 2) = 0 := h h2
  have e := congrArg (eval ![0, 0, 0, (1 : L), 0, 0]) he
  simp [hQ, both, hq] at e

private theorem drop_three {Y : Fin 8 → P} (hY : Cuts Y) (J : Ideal P)
    [J.IsPrime] (h0 : Y 0 ∈ J) (h6 : Y 6 ∈ J) (h2 : Y 2 ∈ J) :
    Algebra.trdeg L (P ⧸ J) + 1 + 1 + 1 ≤ Algebra.trdeg L P := by
  obtain ⟨r, l, hlt⟩ := both_lt hY J h0 h6 h2
  have h₁ := RingHom.ker_isPrime (first r)
  have h₂ := RingHom.ker_isPrime (both r l)
  have h12 := DoubleOctic.Dimension.drop_two L _ _ (first_ne r) (first_lt r l)
  let I := RingHom.ker (both r l)
  obtain ⟨a, ha, ha'⟩ := IsConcreteLE.exists_of_lt hlt
  have hs : Function.Surjective (Ideal.Quotient.factorₐ L hlt.le) := by
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective L J x
    exact ⟨Ideal.Quotient.mk I p, rfl⟩
  have h3 := DoubleOctic.Dimension.drop_one _ hs (Ideal.Quotient.mk I a)
    (mt Ideal.Quotient.eq_zero_iff_mem.mp ha') (Ideal.Quotient.eq_zero_iff_mem.mpr ha)
  exact (add_le_add_left (add_le_add_left h3 1) 1).trans h12

/-- A nonzero base-field polynomial in the ideal of the three equations. -/
theorem Cuts.bezout {Y : Fin 8 → P} (hY : Cuts Y) (hL : Algebra.trdeg K L ≤ 2) :
    ∃ (p : MvPolynomial (Fin 6) K) (_ : p ≠ 0) (a b c : P),
      a * Y 0 + (b * Y 2 + c * Y 6) = MvPolynomial.map (algebraMap K L) p := by
  let M := (nonZeroDivisors (MvPolynomial (Fin 6) K)).map (MvPolynomial.map (algebraMap K L))
  let I := Ideal.span ({Y 0, Y 2, Y 6} : Set P)
  by_contra hn
  have hd : Disjoint (I : Set P) (M : Set P) := by
    refine Set.disjoint_left.mpr ?_
    rintro x hx ⟨p, hp, rfl⟩
    obtain ⟨a, r, hr, he⟩ := Ideal.mem_span_insert.mp hx
    obtain ⟨b, c, hbc⟩ := Ideal.mem_span_pair.mp hr
    exact hn ⟨p, mem_nonZeroDivisors_iff_ne_zero.mp hp, a, b, c,
      (congrArg (a * Y 0 + ·) hbc).trans he.symm⟩
  obtain ⟨J, hJ, hij, hdis⟩ := Ideal.exists_le_prime_disjoint I M hd
  have hdrop := drop_three hY J (hij (Ideal.subset_span (by simp)))
    (hij (Ideal.subset_span (by simp))) (hij (Ideal.subset_span (by simp)))
  let i : MvPolynomial (Fin 6) K →ₐ[K] (P ⧸ J) := (Ideal.Quotient.mkₐ K J).comp
    (MvPolynomial.mapAlgHom (Algebra.ofId K L))
  have hi : Function.Injective i := by
    apply (injective_iff_map_eq_zero i).mpr
    intro p hp
    by_contra hn'
    exact Set.disjoint_left.mp hdis (Ideal.Quotient.eq_zero_iff_mem.mp hp)
      ⟨p, mem_nonZeroDivisors_iff_ne_zero.mpr hn', rfl⟩
  have hbase := trdeg_le_of_injective i hi
  rw [← trdeg_add_eq (A := P ⧸ J) K L, add_comm] at hbase
  have hs := add_le_add_left (hbase.trans (add_le_add le_rfl hL)) 1
  rw [show (2 : Cardinal.{u}) = 1 + 1 by norm_num, ← add_assoc] at hs
  have hf := hs.trans hdrop
  norm_num [MvPolynomial.trdeg_of_isDomain] at hf

end
end Power.Eight

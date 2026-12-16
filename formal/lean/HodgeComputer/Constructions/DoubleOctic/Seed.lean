import HodgeComputer.Constructions.DoubleOctic.Family

/-!
# The first rational relation for the universal octic

The 104 independent coordinates on the presentation space induce an
embedding of the 103-parameter field. The remaining derivation kills
this field and the relative transcendence degree is one. This supplies
the full input to the trace and homotopy argument.
Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Seed

open MvPolynomial DoubleOctic.Slice DoubleOctic.Rank DoubleOctic.Grading DoubleOctic.Presentation
  DoubleOctic.Euler DoubleOctic.Directions DoubleOctic.Separation DoubleOctic.Projection DoubleOctic.Homotopy DoubleOctic.Normal
  DoubleOctic.CliffordMatrix DoubleOctic.Labels DoubleOctic.Differential DoubleOctic.Specializes DoubleOctic.Generic DoubleOctic.Family
  DoubleOctic.SeedRelation DoubleOctic.LocalCalculus
noncomputable section

variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]

section FunctionField

theorem dimension (ι : Type) [Fintype ι] [Algebra (MvPolynomial ι ℚ) K]
    [IsFractionRing (MvPolynomial ι ℚ) K] : Algebra.trdeg ℚ K = Fintype.card ι := by
  have h := trdeg_add_eq ℚ (MvPolynomial ι ℚ) (A := K)
  have h0 := trdeg_eq_zero_iff.mpr (IsLocalization.isAlgebraic K
    (nonZeroDivisors (MvPolynomial ι ℚ)))
  rw [h0, add_zero, MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_fintype] at h
  exact h.symm

theorem finite_type (ι : Type) [Fintype ι] [Algebra (MvPolynomial ι ℚ) K]
    [IsFractionRing (MvPolynomial ι ℚ) K] : Algebra.EssFiniteType ℚ K := by
  have := Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors (MvPolynomial ι ℚ))
  exact Algebra.EssFiniteType.comp ℚ (MvPolynomial ι ℚ) K

theorem over_base [Algebra K L] (hk : Algebra.trdeg ℚ K = 103)
    (hl : Algebra.trdeg ℚ L = 104) : Algebra.trdeg K L ≤ 1 := by
  have h := trdeg_add_eq ℚ K (A := L)
  rw [hk, hl] at h
  by_contra! hn
  have he : (103 : Cardinal) + 2 ≤ 104 :=
    (add_le_add le_rfl (Cardinal.two_le_iff_one_lt.mpr hn)).trans_eq h
  have hn' : ¬ (103 : Cardinal) + 2 ≤ 104 := by
    exact_mod_cast (by decide : ¬ (103 : ℕ) + 2 ≤ 104)
  exact hn' he

variable [Algebra K L]

/-- A field derivation vanishing on the base generators is base-linear. -/
def relative (d : Derivation ℤ L L) (h : ∀ x, d (algebraMap K L x) = 0) :
    Derivation K L L where
  toFun := d
  map_add' := map_add d
  map_smul' := by
    intro k x
    rw [RingHom.id_apply, Algebra.smul_def, Derivation.leibniz, h, smul_zero, add_zero,
      smul_eq_mul, Algebra.smul_def]
  map_one_eq_zero' := d.map_one_eq_zero
  leibniz' := d.leibniz

omit [CharZero K] in
theorem fixed {ι : Type} [Fintype ι] [Algebra (MvPolynomial ι ℚ) K]
    [IsFractionRing (MvPolynomial ι ℚ) K] {x : ι → L} (d : Derivation ℤ L L)
    (hx : ∀ i, d (x i) = 0)
    (he : ∀ p, algebraMap K L (algebraMap (MvPolynomial ι ℚ) K p) = aeval x p) (k : K) :
    d (algebraMap K L k) = 0 := by
  classical
  have h : d (algebraMap K L k) = algebraMap K L ((0 : Derivation ℤ K K) k) := by
    apply intertwine (nonZeroDivisors (MvPolynomial ι ℚ))
    intro p
    rw [he, DoubleOctic.Differential.chain]
    simp [hx]
  simpa using h

end FunctionField

variable [Algebra (MvPolynomial Base ℚ) K] [IsFractionRing (MvPolynomial Base ℚ) K]

def oct (K : Type) [Field K] [Algebra (MvPolynomial Base ℚ) K] : Poly K :=
  family (variableAt K)

omit [CharZero K] [IsFractionRing (MvPolynomial Base ℚ) K] in
theorem pure_oct : Pure octic (oct K) := pure_family _

theorem reg : RegularGradient (oct K) :=
  DoubleOctic.Regular.regular _ (at_zero free) pure_oct

theorem origin : (gradient (oct K)).radical =
    RingHom.ker (DoubleOctic.Parameters.zeroEval K (Fin 4)).toRingHom :=
  DoubleOctic.Regular.radical _ (at_zero free) pure_oct

omit [CharZero K] in
theorem moving [Algebra K L] (u : Fiber L)
    (he : ∀ p, algebraMap K L (algebraMap (MvPolynomial Base ℚ) K p) =
      aeval (baseOf u.x u.j) p) :
    RegularGradient (MvPolynomial.map (algebraMap K L) (oct K)) ∧
      Nonempty (Moving K L (oct K)) := by
  have h : algebraMap K L ∘ (variableAt K : Base → K) = baseOf u.x u.j :=
    funext fun i => (he (X i)).trans (aeval_X _ _)
  have hf : MvPolynomial.map (algebraMap K L) (oct K) = family (baseOf u.x u.j) := by
    rw [oct, family_map, h]
  have hd := fixed u.d u.fixed he
  have hc := DoubleOctic.Coprime.generic u.hx
  refine ⟨?_, ⟨forms column u.x, relative u.d hd, forms_shape _, ?_, hc.1, hc.2, u.motion⟩⟩
  · rw [hf]
    exact DoubleOctic.Regular.regular _ (at_zero u.base) (pure_family _)
  · rw [hf, equation]

variable {F : Type*} [Field F] [Algebra (Poly K) F] [IsFractionRing (Poly K) F]

/-- The first relation for the universal octic. There are no assumptions
on presentations, regular sequences, or solutions of auxiliary equations. -/
theorem first_relation :
    ∃ (G : Poly K) (w : Fin 4 → F), Pure (16, 1) G ∧ G ∉ gradient (oct K) ∧
      let H := algebraMap (Poly K) F (oct K)
      (∑ j, dx K F j (w j)) - (∑ j, dx K F j H * w j) / (2 * H) =
        algebraMap (Poly K) F G / H ^ 2 := by
  let L := FractionRing (MvPolynomial Axis ℚ)
  obtain ⟨u⟩ := fiber (L := L)
  have ht := algebraicIndependent_iff_injective_aeval.mp u.base
  let i : K →ₐ[ℚ] L := IsFractionRing.liftAlgHom ht
  let : Algebra K L := i.toRingHom.toAlgebra
  have he (p : MvPolynomial Base ℚ) :
      algebraMap K L (algebraMap (MvPolynomial Base ℚ) K p) = aeval (baseOf u.x u.j) p :=
    IsFractionRing.lift_algebraMap ht p
  have : Algebra.EssFiniteType ℚ L := finite_type Axis
  have : Algebra.EssFiniteType K L := Algebra.EssFiniteType.of_comp ℚ K L
  have hk : Algebra.trdeg ℚ K = 103 := by
    rw [dimension Base, Fintype.card_sum, count_oct, Fintype.card_fin]
    norm_num
  have hl : Algebra.trdeg ℚ L = 104 := by
    rw [dimension Axis, count_axis]
    norm_num
  obtain ⟨hr, ⟨m⟩⟩ := moving u he
  exact seed (over_base hk hl) _ origin hr m

end
end DoubleOctic.Seed

import HodgeComputer.Constructions.DoubleOctic.Pencil

/-!
# Twisted divergence for every even octic

The solution is rational in the spatial coordinates. The ground field
has characteristic zero. Smoothness and squarefreeness of the target
octic play no role. No homogeneity of the vector components is needed
for the existential certificate.
Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Octic

open MvPolynomial DoubleOctic.Euler DoubleOctic.Grading DoubleOctic.Kernel DoubleOctic.Twist DoubleOctic.OddFrame
  DoubleOctic.Family DoubleOctic.SeedRelation DoubleOctic.Slice DoubleOctic.Seed DoubleOctic.Directions DoubleOctic.Labels
  DoubleOctic.Presentation DoubleOctic.Line DoubleOctic.ClearDenom DoubleOctic.Pencil DoubleOctic.Removal
open scoped Polynomial
noncomputable section

variable {k : Type} [Field k] [CharZero k] (B : Type*) [Field B] [CharZero B]
  [Algebra (Poly k) B] [IsFractionRing (Poly k) B]

theorem along_line {t u : Base → k} {D : Poly Params}
    {N : Fin 4 → Poly Params} {a : Exp} {j : ℕ}
    (hc : Cleared j universal (monomial a 1) D N)
    (hd : MvPolynomial.map (aeval u : Params →ₐ[ℚ] k).toRingHom D ≠ 0)
    (hh : family t ≠ 0) :
    Exact k (algebraMap (Poly k) B (family t))
      (-(algebraMap (Poly k) B (monomial a 1) / algebraMap (Poly k) B (family t) ^ j)) := by
  let L := FractionRing B[X]
  let f := pencil B L t u
  let d := fun i => DoubleOctic.Line.space B L (dx k B i)
  have hH : At (f universal) (algebraMap (Poly k) B (family t)) := by
    have hv := value (B := B) L t u universal
    rw [universal_map] at hv
    simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_X, f] using hv
  have hA : At (f (monomial a 1)) (algebraMap (Poly k) B (monomial a 1)) := by
    have hv := value (B := B) L t u (monomial a 1)
    rwa [map_monomial, map_one (aeval t : Params →ₐ[ℚ] k).toRingHom] at hv
  have hn : algebraMap (Poly k) B (family t) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hh
  have hn' : f universal ≠ 0 := by
    intro h
    rw [h] at hH
    exact hn hH.zero
  have hu : f D ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective B[X] L)).mpr
    (finish (B := B) t hd)
  have he := (evaluate f d (rule L t u) j universal (monomial a 1) D N hn' hu).mp
    (congrArg f hc)
  exact specialize (D := dx k B) hH hn (hA.div (hH.pow j) (pow_ne_zero j hn)).neg
    ⟨_, he⟩

variable {H : Poly k}

theorem one_monomial (hH : Pure octic H) (hn : H ≠ 0)
    {a : Exp} {j : ℕ} (ha : wt a = pole j) (c : k) :
    Exact k (algebraMap (Poly k) B H)
      (-(algebraMap (Poly k) B (monomial a c) / algebraMap (Poly k) B H ^ j)) := by
  obtain ⟨t, rfl⟩ := center k hH
  obtain ⟨D, N, hd, hc⟩ := exists_cleared j a ha
  obtain ⟨u, hu⟩ := avoid k hd
  have h := (along_line B hc hu hn).mul c
  have hm : monomial a c = C c * monomial a (1 : k) := by
    rw [C_mul_monomial, mul_one]
  rw [hm, map_mul, mul_div_assoc]
  rwa [mul_neg] at h

theorem all (hH : Pure octic H) (hn : H ≠ 0)
    (j : ℕ) (P : Poly k) (hp : Pure (pole j) P) :
    Exact k (algebraMap (Poly k) B H)
      (-(algebraMap (Poly k) B P / algebraMap (Poly k) B H ^ j)) := by
  rw [P.as_sum, map_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
  exact exact_sum _ (fun _ h => one_monomial B hH hn (hp.of_mem h) _)

/-- The rational equation at any prescribed even octic, including
singular members of the family. -/
theorem divergence (hH : Pure octic H) (hn : H ≠ 0)
    (j : ℕ) (P : Poly k) (hp : Pure (pole j) P) :
    let h := algebraMap (Poly k) B H
    ∃ w : Fin 4 → B, (∑ i, dx k B i (w i)) -
      (∑ i, dx k B i h * w i) / (2 * h) = -(algebraMap (Poly k) B P / h ^ j) :=
  exact_iff.mp (all B hH hn j P hp)

/-- The pole-one form for the change of variables of the sextic. -/
theorem first (hH : Pure (8,0) H) (hn : H ≠ 0) {G : Poly k} (hg : Pure (8,1) G) :
    let h := algebraMap (Poly k) B H
    ∃ w : Fin 4 → B, (∑ i, dx k B i (w i)) -
      (∑ i, dx k B i h * w i) / (2 * h) = -(algebraMap (Poly k) B G / h) := by
  simpa only [pow_one] using divergence B hH hn 1 G hg

end
end DoubleOctic.Octic

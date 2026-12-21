import Proposal.PowerContact

/-!
# A right inverse at the chosen point in characteristic seven

The first 28 coordinates are the sextic monomials in the first
ternary block. The next 16 are those in the second block with even
last exponent. The final three coordinates give c and the two
tangent directions in the kernel.

We expand the differential once over a general commutative ring,
then check the resulting finite matrix identities over ZMod 7.
-/

namespace Power.Contact

open MvPolynomial Power.Labels
noncomputable section

private abbrev Triple := ℕ × ℕ × ℕ

private def exponent (t : Triple) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![t.1, t.2.1, t.2.2]

private def termsA : Fin 28 → Triple :=
  ![(6, 0, 0), (5, 1, 0), (4, 2, 0), (3, 3, 0), (2, 4, 0), (1, 5, 0),
    (0, 6, 0), (5, 0, 1), (4, 1, 1), (3, 2, 1), (2, 3, 1), (1, 4, 1),
    (0, 5, 1), (4, 0, 2), (3, 1, 2), (2, 2, 2), (1, 3, 2), (0, 4, 2),
    (3, 0, 3), (2, 1, 3), (1, 2, 3), (0, 3, 3), (2, 0, 4), (1, 1, 4),
    (0, 2, 4), (1, 0, 5), (0, 1, 5), (0, 0, 6)]

private def termsB : Fin 16 → Triple :=
  ![(6, 0, 0), (5, 1, 0), (4, 2, 0), (3, 3, 0), (2, 4, 0), (1, 5, 0),
    (0, 6, 0), (4, 0, 2), (3, 1, 2), (2, 2, 2), (1, 3, 2), (0, 4, 2),
    (2, 0, 4), (1, 1, 4), (0, 2, 4), (0, 0, 6)]

variable {R : Type*} [CommRing R]

private def coeffsA (u : Params R) : Fin 28 → R :=
  ![-u 0 - 6*u 2 - u 4 + 240*u 25 - u 45,
    -5*u 0 - u 1 - 180*u 2 - 6*u 3 - u 4 - u 5 + 240*u 26 - 12*u 45,
    -3*u 0 - 5*u 1 - 2160*u 2 - 180*u 3 - u 5 - u 6 + 60*u 25 + 240*u 27 - 36*u 45,
    -3*u 0 - 3*u 1 - 12960*u 2 - 2160*u 3 - u 6 - u 7 + 60*u 26 + 240*u 28,
    -5*u 0 - 3*u 1 - 38880*u 2 - 12960*u 3 - u 7 - u 8 + 60*u 27,
    -u 0 - 5*u 1 - 46656*u 2 - 38880*u 3 - u 8 - u 9 + 60*u 28,
    -u 1 - 46656*u 3 - u 9,
    -u 0 + u 4 - u 10,
    -4*u 0 - u 1 + u 5 - u 10 - u 11,
    -6*u 0 - 4*u 1 + u 6 - u 11 - u 12,
    -4*u 0 - 6*u 1 + u 7 - u 12 - u 13,
    -u 0 - 4*u 1 + u 8 - u 13 - u 14,
    -u 1 + u 9 - u 14,
    -u 0 + u 10 - u 15,
    -3*u 0 - u 1 + u 11 - u 15 - u 16,
    -3*u 0 - 3*u 1 + u 12 - u 16 - u 17,
    -u 0 - 3*u 1 + u 13 - u 17 - u 18,
    -u 1 + u 14 - u 18,
    -u 0 + u 15 - u 19,
    -2*u 0 - u 1 + u 16 - u 19 - u 20,
    -u 0 - 2*u 1 + u 17 - u 20 - u 21,
    -u 1 + u 18 - u 21,
    -u 0 + u 19 - u 22,
    -u 0 - u 1 + u 20 - u 22 - u 23,
    -u 1 + u 21 - u 23,
    -u 0 + u 22 - u 24,
    -u 1 + u 23 - u 24,
    u 24 - u 46]

private def coeffsB (u : Params R) : Fin 16 → R :=
  ![-u 29 - u 32,
    -u 30 - u 33 - 60*u 41,
    -u 29 - u 31 - 4*u 32 - u 34 - 60*u 42,
    -u 30 - 4*u 33 - u 35 - 120*u 41 - 60*u 43,
    -2*u 29 - u 31 - 4*u 34 - u 36 - 120*u 42 - 60*u 44,
    -2*u 30 - 4*u 35 - 120*u 43,
    -2*u 31 - 4*u 36 - 120*u 44,
    -u 29 + u 32 - u 37,
    -u 30 + u 33 - u 38,
    -4*u 29 - u 31 + u 34 - 4*u 37 - u 39,
    -4*u 30 + u 35 - 4*u 38,
    -4*u 31 + u 36 - 4*u 39,
    -u 29 + u 37 - u 40,
    -u 30 + u 38,
    -u 31 + u 39 - 4*u 40,
    u 40 + u 46]

private theorem exponent_inj : Function.Injective exponent := by
  rintro ⟨x, y, z⟩ ⟨a, b, c⟩ h
  have he (i) := DFunLike.congr_fun h i
  have := he 0
  have := he 1
  have := he 2
  simp [exponent] at *
  omega

private theorem termsA_inj : ∀ i j, termsA i = termsA j → i = j := by decide +kernel
private theorem termsB_inj : ∀ i j, termsB i = termsB j → i = j := by decide +kernel

private theorem coverA : ∀ x y z : Fin 7, x.val+y.val+z.val = 6 →
    ∃ i, termsA i = (x.val, y.val, z.val) := by decide +kernel

private theorem coverB : ∀ x y z : Fin 7, x.val+y.val+z.val = 6 → z.val % 2 = 0 →
    ∃ i, termsB i = (x.val, y.val, z.val) := by decide +kernel

private theorem foundA (a : AIdx) : ∃ i, exponent (termsA i) = a.val := by
  obtain ⟨i, hi⟩ := coverA ⟨a.val 0, bound3 a _⟩ ⟨a.val 1, bound3 a _⟩
    ⟨a.val 2, bound3 a _⟩ a.property
  refine ⟨i, ?_⟩
  rw [hi]
  ext j
  fin_cases j <;> simp [exponent]

private theorem foundB (b : BIdx) : ∃ i, exponent (termsB i) = b.val := by
  let a : AIdx := ⟨b.val, b.property.1⟩
  obtain ⟨i, hi⟩ := coverB ⟨b.val 0, bound3 a _⟩ ⟨b.val 1, bound3 a _⟩
    ⟨b.val 2, bound3 a _⟩ b.property.1 b.property.2
  refine ⟨i, ?_⟩
  rw [hi]
  ext j
  fin_cases j <;> simp [exponent]

private def indexA (a : AIdx) : Fin 28 := Classical.choose (foundA a)
private def indexB (b : BIdx) : Fin 16 := Classical.choose (foundB b)

private theorem indexA_spec (a : AIdx) : exponent (termsA (indexA a)) = a.val :=
  Classical.choose_spec (foundA a)

private theorem indexB_spec (b : BIdx) : exponent (termsB (indexB b)) = b.val :=
  Classical.choose_spec (foundB b)

private def number : Axis → Fin 47
  | .inl (.inl a) => ⟨(indexA a).val, by omega⟩
  | .inl (.inr (.inl b)) => ⟨28 + (indexB b).val, by omega⟩
  | .inl (.inr (.inr _)) => 44
  | .inr i => ⟨45 + i.val, by omega⟩

private theorem number_inj : Function.Injective number := by
  intro u v h
  have hv := congrArg Fin.val h
  clear h
  rcases u with (a | b | ⟨⟩) | i <;> rcases v with (a' | b' | ⟨⟩) | j <;>
    simp [number] at *
  all_goals try omega
  · apply Subtype.ext
    rw [← indexA_spec, ← indexA_spec a', Fin.ext hv]
  · apply Subtype.ext
    rw [← indexB_spec, ← indexB_spec b', Fin.ext hv]

private theorem mono (t : Triple) (c : R) :
    monomial (exponent t) c = C c * (X 0 ^ t.1 * (X 1 ^ t.2.1 * X 2 ^ t.2.2)) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun i ↦ pow_zero _)]
  simp [exponent, Fin.prod_univ_succ]

private theorem expandA (u : Params R) :
    dA (fun i ↦ (center i : R)) u =
      ∑ j, monomial (exponent (termsA j)) (coeffsA u j) := by
  simp [dA, dFirst, line, psi, cubic, ell, center, coeffsA, termsA, Fin.sum_univ_succ,
    mono, map_ofNat]
  ring

private theorem expandB (u : Params R) :
    dB (fun i ↦ (center i : R)) u =
      ∑ j, monomial (exponent (termsB j)) (coeffsB u j) := by
  simp [dB, dSecond, quad, low, mid, evenPart, other, center, coeffsB, termsB,
    Fin.sum_univ_succ, mono, map_ofNat]
  ring

private theorem readA (u : Params R) (a : AIdx) :
    (dA (fun i ↦ (center i : R)) u).coeff a.val = coeffsA u (indexA a) := by
  rw [expandA, coeff_sum, Finset.sum_eq_single_of_mem (indexA a) (Finset.mem_univ _)]
  · rw [indexA_spec, coeff_monomial, ite_eq_left rfl]
  intro i _ hi
  rw [coeff_monomial]
  apply ite_eq_right
  intro h
  exact hi (termsA_inj _ _ (exponent_inj (h.trans (indexA_spec a).symm)))

private theorem readB (u : Params R) (b : BIdx) :
    (dB (fun i ↦ (center i : R)) u).coeff b.val = coeffsB u (indexB b) := by
  rw [expandB, coeff_sum, Finset.sum_eq_single_of_mem (indexB b) (Finset.mem_univ _)]
  · rw [indexB_spec, coeff_monomial, ite_eq_left rfl]
  intro i _ hi
  rw [coeff_monomial]
  apply ite_eq_right
  intro h
  exact hi (termsB_inj _ _ (exponent_inj (h.trans (indexB_spec b).symm)))

/-- Preimages in coefficient coordinates, lifted to the integers. -/
private def rows : Fin 47 → Params ℤ :=
  ![![3, 0, 3, 0, 1, 4, 6, 4, 1, 0, 5, 1, 1, 5, 0, 2, 4, 2, 0, 6, 6, 0, 3, 0, 0, 1, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![2, 0, 5, 0, 3, 5, 4, 5, 3, 0, 1, 3, 3, 1, 0, 6, 5, 6, 0, 4, 4, 0, 2, 0, 0, 0, 1, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![2, 0, 2, 0, 3, 5, 4, 5, 3, 0, 1, 3, 3, 1, 0, 6, 5, 6, 0, 4, 4, 0, 2, 0, 0, 5, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![6, 0, 1, 0, 2, 1, 5, 1, 2, 0, 3, 2, 2, 3, 0, 4, 1, 4, 0, 5, 5, 0, 6, 0, 0, 0, 5, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![6, 0, 6, 0, 2, 1, 5, 1, 2, 0, 3, 2, 2, 3, 0, 4, 1, 4, 0, 5, 5, 0, 6, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![4, 0, 3, 0, 6, 3, 1, 3, 6, 0, 2, 6, 6, 2, 0, 5, 3, 5, 0, 1, 1, 0, 4, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![2, 1, 5, 0, 3, 3, 3, 0, 2, 5, 1, 0, 1, 6, 4, 6, 1, 5, 3, 4, 6, 2, 2, 1, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![5, 0, 1, 0, 5, 2, 3, 2, 4, 0, 6, 4, 4, 6, 0, 1, 2, 1, 0, 3, 3, 0, 5, 0, 0, 1, 1, 3, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![4, 0, 0, 0, 6, 4, 1, 3, 6, 0, 2, 6, 6, 2, 0, 5, 3, 5, 0, 1, 1, 0, 4, 0, 0, 5, 1, 2, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 3, 0, 5, 6, 3, 6, 5, 0, 4, 5, 5, 4, 0, 3, 6, 3, 0, 2, 2, 0, 1, 0, 0, 5, 5, 2, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![5, 0, 0, 0, 4, 2, 3, 3, 4, 0, 6, 4, 4, 6, 0, 1, 2, 1, 0, 3, 3, 0, 5, 0, 0, 1, 5, 1, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![3, 0, 2, 0, 1, 4, 6, 4, 2, 0, 5, 1, 1, 5, 0, 2, 4, 2, 0, 6, 6, 0, 3, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![6, 1, 1, 0, 2, 6, 4, 3, 1, 6, 3, 6, 0, 1, 4, 4, 4, 3, 3, 5, 0, 2, 6, 1, 0, 0, 1, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![2, 0, 1, 0, 4, 6, 4, 5, 3, 0, 2, 3, 3, 1, 0, 6, 5, 6, 0, 4, 4, 0, 2, 0, 0, 6, 2, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![5, 0, 3, 0, 4, 3, 4, 2, 4, 0, 6, 5, 4, 6, 0, 1, 2, 1, 0, 3, 3, 0, 5, 0, 0, 3, 6, 4, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![6, 0, 3, 0, 2, 1, 6, 2, 2, 0, 3, 2, 3, 3, 0, 4, 1, 4, 0, 5, 5, 0, 6, 0, 0, 6, 3, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 2, 0, 5, 6, 2, 0, 6, 0, 4, 5, 5, 5, 0, 3, 6, 3, 0, 2, 2, 0, 1, 0, 0, 2, 6, 2, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![2, 1, 3, 0, 3, 3, 3, 0, 3, 6, 1, 0, 1, 6, 5, 6, 1, 5, 3, 4, 6, 2, 2, 1, 0, 1, 2, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 4, 0, 1, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![4, 0, 6, 0, 6, 4, 3, 4, 6, 0, 2, 0, 0, 2, 0, 5, 4, 5, 0, 1, 1, 0, 4, 0, 0, 2, 2, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 5, 0, 0, 0, 1, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 2, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![3, 1, 5, 0, 1, 2, 5, 0, 2, 6, 5, 5, 6, 4, 5, 2, 0, 1, 4, 6, 1, 2, 3, 1, 0, 3, 1, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![4, 0, 3, 0, 0, 6, 4, 4, 6, 0, 3, 1, 0, 2, 0, 6, 4, 5, 0, 2, 1, 0, 4, 0, 0, 4, 3, 2, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![4, 0, 4, 0, 6, 4, 4, 6, 0, 0, 2, 0, 1, 3, 0, 5, 4, 6, 0, 1, 2, 0, 4, 0, 0, 3, 4, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![3, 1, 3, 0, 1, 2, 6, 2, 3, 6, 5, 5, 0, 5, 5, 2, 0, 2, 4, 6, 1, 3, 3, 1, 0, 4, 3, 2, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 6, 3, 1, 3, 6, 0, 5, 1, 1, 5, 0, 4, 1, 4, 0, 3, 3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 6, 3, 1, 3, 6, 0, 5, 1, 1, 5, 0, 4, 1, 4, 0, 3, 3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 1, 0, 0, 6, 2, 4, 4, 2, 6, 5, 6, 2, 6, 5, 4, 5, 5, 4, 3, 6, 3, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 0, 2, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 0, 2, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 0, 2, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 5, 0, 6, 0, 0, 6, 0, 0, 6, 0, 6, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 5, 0, 6, 0, 0, 6, 0, 0, 6, 0, 6, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 1, 0, 4, 0, 0, 4, 0, 0, 4, 0, 3, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 1, 0, 4, 0, 0, 4, 0, 0, 4, 0, 3, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 5, 0, 4, 0, 1, 2, 0, 1, 0, 0, 2, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 4, 0, 5, 0, 0, 5, 0, 0, 3, 0, 5, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 4, 0, 5, 0, 0, 5, 0, 0, 3, 0, 5, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 0, 1, 0, 0, 1, 0, 4, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 0, 1, 0, 0, 1, 0, 4, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 5, 0, 6, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 5, 0, 6, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 5, 0, 6, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 5, 0, 5, 0, 3, 3, 0, 5, 1, 0, 0, 0, 0, 0, 0],
    ![1, 0, 2, 0, 5, 6, 2, 6, 5, 0, 4, 5, 5, 4, 0, 3, 6, 3, 0, 2, 2, 0, 1, 0, 0, 6, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![4, 1, 3, 1, 6, 1, 0, 5, 5, 5, 2, 3, 4, 0, 4, 5, 6, 4, 3, 1, 3, 2, 4, 1, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 1, 0, 0, 6, 2, 4, 4, 2, 6, 5, 6, 2, 6, 5, 4, 5, 5, 4, 3, 6, 3, 2, 2, 1, 0, 0, 0, 0, 5, 0, 6, 2, 0, 2, 0, 4, 4, 0, 2, 6, 0, 0, 0, 0, 0, 1]]

private def row (i : Fin 47) : Params (ZMod 7) := fun j ↦ (rows i j : ZMod 7)

private theorem checkA : ∀ (i : Fin 47) (j : Fin 28),
    coeffsA (row i) j = if j.val = i.val then 1 else 0 := by decide +kernel

private theorem checkB : ∀ (i : Fin 47) (j : Fin 16),
    coeffsB (row i) j = if 28 + j.val = i.val then 1 else 0 := by decide +kernel

private theorem checkC : ∀ i : Fin 47,
    row i 45 = if 44 = i.val then 1 else 0 := by decide +kernel

/-- Differential preimages of base coordinates and the two kernel vectors. -/
def vec (i : Axis) : Params ℤ := rows (number i)

@[simp] theorem vec_t : vec (.inr 0) = tvec := by rfl
@[simp] theorem vec_k : vec (.inr 1) = kvec := by rfl

theorem table (i : Axis) (j : Base) :
    delta (fun a ↦ (center a : ZMod 7)) (fun a ↦ (vec i a : ZMod 7)) j =
      if Sum.inl j = i then 1 else 0 := by
  have he : (number (.inl j)).val = (number i).val ↔ Sum.inl j = i :=
    ⟨fun h ↦ number_inj (Fin.ext h), fun h ↦ congrArg (fun t ↦ (number t).val) h⟩
  change delta (fun a ↦ (center a : ZMod 7)) (row (number i)) j = _
  simp only [← he]
  rcases j with a | b | ⟨⟩
  · rw [delta, readA, checkA]
    rfl
  · rw [delta, readB, checkB]
    rfl
  · rw [delta, checkC]
    rfl

end
end Power.Contact

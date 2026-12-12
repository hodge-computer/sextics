import Proposal.GeometricTraceBoundary
import Mathlib.Data.Finsupp.Weight
import Proposal.GeometricCurveRegularPair

/-!
# Pole reduction and the normalized trace on the curve Čech quotient

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-!
## Arbitrary homogeneous poles in the actual curve Cech quotient

The sparse four-generator quotient has no homogeneous components above
degree nine. The proof uses the existing degree-nine calculation and
proves that each coordinate annihilates its actual normalization class.
This is used to reduce arbitrary homogeneous overlap sections to the
degree-nine simple-pole image. All localization and homogeneous-section
objects are the existing objects of `GeometricDegreeOneCech`.
-/

noncomputable section

namespace CycleQ2GeometricCechPoleReduction

open MvPolynomial CycleQ2SeedTrace CycleQ2SeedCechTheta CycleQ2NormalConnecting
  CycleQ2GeometricProjectiveCurve CycleQ2GeometricKoszulTrace

private theorem mon_class (r : ℂ) (hr : r ^ 3 = 2) (a b c d : ℕ)
    (hn : a + b + c + d = 9) :
    reducedQuotient r (mon a b c d) = traceValue r a b c d • normalizationClass r := by
  have hp : (mon a b c d).IsHomogeneous 9 := hn ▸ mon_homogeneous a b c d
  have h := degreeNine_class_eq_trace_smul r hr
    (show reducedQuotient r (mon a b c d) ∈ degreeNinePiece r from ⟨_, hp, rfl⟩)
  simpa only [reducedTrace_mk, traceLinear_mon] using h

private theorem x0_mul_normalization (r : ℂ) (hr : r ^ 3 = 2) :
    reducedQuotient r (X 0) * normalizationClass r = 0 := by
  have hnonzero : -(r ^ 2 / 6) ≠ (0 : ℂ) := by
    have hr0 : r ≠ 0 := by intro h; simp [h] at hr
    exact neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 hr0) (by norm_num))
  have hq : reducedQuotient r (mon 1 7 0 1) =
      (-(r ^ 2 / 6)) • normalizationClass r := by
    have ht : traceValue r 1 7 0 1 = -(r ^ 2 / 6) := by
      norm_num [traceValue]
      ring
    simpa only [ht] using mon_class r hr 1 7 0 1 (by norm_num)
  have hz : reducedQuotient r (X 0) * reducedQuotient r (mon 1 7 0 1) = 0 := by
    rw [← map_mul]
    have heq : (X 0 : Poly) * mon 1 7 0 1 = mon 2 7 0 1 := by simp [mon]; ring
    rw [heq]
    change reducedQuotient r (mon (0 + 2) 7 0 1) = 0
    rw [quotient_mon_add_two]
    have hzero : reducedQuotient r (mon 0 8 0 2) = 0 :=
      quotient_mon_bd_add_two_zero r 0 6 0 0
    rw [hzero, smul_zero]
  rw [hq, mul_smul_comm] at hz
  exact (smul_eq_zero.mp hz).resolve_left hnonzero

/-- Every coordinate annihilates the actual nonzero degree-nine class.
No assertion about a geometric trace is used here. -/
theorem coordinate_mul_normalization (r : ℂ) (hr : r ^ 3 = 2) (i : Fin 4) :
    reducedQuotient r (X i) * normalizationClass r = 0 := by
  have hx0 := x0_mul_normalization r hr
  have hx1 : reducedQuotient r (X 1) * normalizationClass r = 0 := by
    have hq : reducedQuotient r (mon 0 9 0 0) =
        (-(4 * Complex.I / 3)) • normalizationClass r := by
      have ht : traceValue r 0 9 0 0 = -(4 * Complex.I / 3) := by
        norm_num [traceValue]
        ring
      simpa only [ht] using mon_class r hr 0 9 0 0 (by norm_num)
    calc
      reducedQuotient r (X 1) * normalizationClass r =
          reducedQuotient r (X 0) * reducedQuotient r (mon 0 9 0 0) := by
        unfold normalizationClass
        rw [← map_mul, ← map_mul]
        apply congrArg (reducedQuotient r)
        simp only [mon, pow_zero, pow_one, mul_one]
        ring
      _ = 0 := by rw [hq, mul_smul_comm, hx0, smul_zero]
  have hx2 : reducedQuotient r (X 2) * normalizationClass r = 0 := by
    have hq : reducedQuotient r (mon 0 8 1 0) = 0 := by
      simpa [traceValue] using mon_class r hr 0 8 1 0 (by norm_num)
    calc
      reducedQuotient r (X 2) * normalizationClass r =
          reducedQuotient r (X 0) * reducedQuotient r (mon 0 8 1 0) := by
        unfold normalizationClass
        rw [← map_mul, ← map_mul]
        apply congrArg (reducedQuotient r)
        simp only [mon, pow_zero, pow_one, mul_one]
        ring
      _ = 0 := by rw [hq, mul_zero]
  have hx3 : reducedQuotient r (X 3) * normalizationClass r = 0 := by
    have hq : reducedQuotient r (mon 1 7 0 1) =
        (-(r ^ 2 / 6)) • normalizationClass r := by
      have ht : traceValue r 1 7 0 1 = -(r ^ 2 / 6) := by
        norm_num [traceValue]
        ring
      simpa only [ht] using mon_class r hr 1 7 0 1 (by norm_num)
    calc
      reducedQuotient r (X 3) * normalizationClass r =
          reducedQuotient r (X 1) * reducedQuotient r (mon 1 7 0 1) := by
        unfold normalizationClass
        rw [← map_mul, ← map_mul]
        apply congrArg (reducedQuotient r)
        simp only [mon, pow_zero, pow_one, mul_one]
        ring
      _ = 0 := by rw [hq, mul_smul_comm, hx1, smul_zero]
  fin_cases i
  · exact hx0
  · exact hx1
  · exact hx2
  · exact hx3

private theorem positive_monomial_mul_normalization (r : ℂ) (hr : r ^ 3 = 2)
    (d : Fin 4 →₀ ℕ) (hd : 0 < d.degree) (z : ℂ) :
    reducedQuotient r (monomial d z) * normalizationClass r = 0 := by
  classical
  have hd0 : d ≠ 0 := by intro h; simp [h] at hd
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hd0
  have hle : Finsupp.single i 1 ≤ d :=
    Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
  have heq : d = Finsupp.single i 1 + (d - Finsupp.single i 1) :=
    (add_tsub_cancel_of_le hle).symm
  have hmon : monomial d z = (X i : Poly) * monomial (d - Finsupp.single i 1) z := by
    rw [X, monomial_mul, one_mul, ← heq]
  rw [hmon, map_mul, mul_right_comm, coordinate_mul_normalization r hr i, zero_mul]

/-- The actual sparse quotient has no homogeneous components above its
degree-nine normalization class. This is an ideal-membership statement
for every polynomial, not a bounded list of tested monomials. -/
theorem homogeneous_mem_reducedIdeal_of_degree_gt_nine
    (r : ℂ) (hr : r ^ 3 = 2) {n : ℕ} (hn : 9 < n)
    {p : Poly} (hp : p.IsHomogeneous n) : p ∈ reducedIdeal r := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change reducedQuotient r p = 0
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => exact map_zero _
  | add p q _ _ hp hq => rw [map_add, hp, hq, add_zero]
  | monomial d z hd =>
      have hdegree : d.degree = n := by
        simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using hd
      obtain ⟨e, hed, he⟩ := Finsupp.exists_le_degree_eq d 9 (by omega)
      have hsplit : d = (d - e) + e := (tsub_add_cancel_of_le hed).symm
      have hpositive : 0 < (d - e).degree := by
        have hs : d.degree = (d - e).degree + e.degree := by
          simpa only [map_add] using congrArg Finsupp.degree hsplit
        omega
      have hehom : (monomial e (1 : ℂ)).IsHomogeneous 9 := isHomogeneous_monomial _ he
      have hclass := degreeNine_class_eq_trace_smul r hr
        (show reducedQuotient r (monomial e (1 : ℂ)) ∈ degreeNinePiece r from
          ⟨_, hehom, rfl⟩)
      have hmon : monomial d z = monomial (d - e) z * monomial e (1 : ℂ) := by
        rw [monomial_mul, mul_one, ← hsplit]
      rw [hmon, map_mul, hclass, mul_smul_comm,
        positive_monomial_mul_normalization r hr (d - e) hpositive z, smul_zero]

end CycleQ2GeometricCechPoleReduction

end

/-!
## Surjectivity of the actual homogeneous simple-pole presentation

Arbitrary degree-one overlap sections are reduced by their two pole orders.
Above degree nine, the actual numerator lies in the four-generator ideal.
Homogeneous coefficient extraction lowers one pole order in each summand;
sections with only one denominator are actual chart boundaries.
-/

noncomputable section

namespace CycleQ2GeometricCechPoleReduction

open MvPolynomial CycleQ2SeedTrace CycleQ2SeedCechTheta CycleQ2NormalConnecting
  CycleQ2GeometricProjectiveCurve CycleQ2GeometricKoszulTrace

theorem high_degree_curve_relation (r : ℂ) (hr : r ^ 3 = 2)
    {n : ℕ} (hn : 9 < n) (p : Poly) (hp : p.IsHomogeneous n) :
    ∃ c d : Poly, c.IsHomogeneous (n - 4) ∧ d.IsHomogeneous (n - 4) ∧
      curveMap r 0 p = curveMap r 0 c * curveG1 r 0 + curveMap r 0 d * curveG2 r 0 := by
  have hr0 : r ≠ 0 := by intro h; simp [h] at hr
  have hmem := homogeneous_mem_reducedIdeal_of_degree_gt_nine r hr hn hp
  rw [← fourGeneratorIdeal_zero_eq_reducedIdeal r hr0] at hmem
  obtain ⟨a, b, c, d, _, _, hc, hd, he⟩ :=
    CycleQ2GeometricGradedWitness.degree_witness _ _ _ _ p
      (relation_zero_homogeneous r) (sparse_curveH_homogeneous 0)
      (firstQuartic_homogeneous r) secondQuartic_homogeneous hp hmem
  refine ⟨c, d, hc, hd, ?_⟩
  simpa only [map_add, map_mul, curveMap_f1, curveMap_h, mul_zero, zero_add,
    curveMap_firstQuartic, curveMap_secondQuartic] using
    (congrArg (curveMap r 0) he).symm

/-- An actual overlap fraction with independent pole orders at the two
quartics. The balanced denominator only presents the same localization. -/
def mixedFraction (r : ℂ) (n m : ℕ) (a : CurveRing r 0) : Overlap r 0 :=
  awayFraction r 0 (curveG1 r 0 * curveG2 r 0) (n + m)
    (a * curveG1 r 0 ^ m * curveG2 r 0 ^ n)

theorem mixedFraction_add (r : ℂ) (n m : ℕ) (a b : CurveRing r 0) :
    mixedFraction r n m (a + b) = mixedFraction r n m a + mixedFraction r n m b := by
  simp only [mixedFraction, awayFraction, add_mul, Localization.add_mk_self]

theorem mixedFraction_mul_first (r : ℂ) (n m : ℕ) (a : CurveRing r 0) :
    mixedFraction r (n + 1) m (a * curveG1 r 0) = mixedFraction r n m a := by
  simp only [mixedFraction, awayFraction, Localization.mk_eq_mk']
  apply IsLocalization.mk'_eq_of_eq
  change (curveG1 r 0 * curveG2 r 0) ^ (n + 1 + m) *
      (a * curveG1 r 0 ^ m * curveG2 r 0 ^ n) =
    (curveG1 r 0 * curveG2 r 0) ^ (n + m) *
      (a * curveG1 r 0 * curveG1 r 0 ^ m * curveG2 r 0 ^ (n + 1))
  rw [show n + 1 + m = (n + m) + 1 by omega, pow_succ, pow_succ]
  ring

theorem mixedFraction_mul_second (r : ℂ) (n m : ℕ) (a : CurveRing r 0) :
    mixedFraction r n (m + 1) (a * curveG2 r 0) = mixedFraction r n m a := by
  simp only [mixedFraction, awayFraction, Localization.mk_eq_mk']
  apply IsLocalization.mk'_eq_of_eq
  change (curveG1 r 0 * curveG2 r 0) ^ (n + (m + 1)) *
      (a * curveG1 r 0 ^ m * curveG2 r 0 ^ n) =
    (curveG1 r 0 * curveG2 r 0) ^ (n + m) *
      (a * curveG2 r 0 * curveG1 r 0 ^ (m + 1) * curveG2 r 0 ^ n)
  rw [show n + (m + 1) = (n + m) + 1 by omega, pow_succ, pow_succ]
  ring

theorem mixedFraction_balanced (r : ℂ) (n : ℕ) (a : CurveRing r 0) :
    mixedFraction r n n a = awayFraction r 0 (curveG1 r 0 * curveG2 r 0) n a := by
  simp only [mixedFraction, awayFraction, Localization.mk_eq_mk']
  apply IsLocalization.mk'_eq_of_eq
  change (curveG1 r 0 * curveG2 r 0) ^ (n + n) * a =
    (curveG1 r 0 * curveG2 r 0) ^ n *
      (a * curveG1 r 0 ^ n * curveG2 r 0 ^ n)
  rw [pow_add, mul_pow]
  ring

def mixedRepresentative (r : ℂ) (n m : ℕ) (p : Poly)
    (hp : p.IsHomogeneous (1 + 4 * (n + m))) : OverlapDegreeOne r 0 :=
  ⟨mixedFraction r n m (curveMap r 0 p), by
    apply awayFraction_mem_degreeOne r 0 _ 8 (curveG12_mem_grade r 0) (n + m)
    have hgrade := SetLike.mul_mem_graded
      (SetLike.mul_mem_graded (curveMap_mem_grade r 0 hp)
        (SetLike.pow_mem_graded m (curveG1_mem_grade r 0)))
      (SetLike.pow_mem_graded n (curveG2_mem_grade r 0))
    have hdegree : 1 + 4 * (n + m) + m * 4 + n * 4 = 1 + (n + m) * 8 := by omega
    simpa only [nsmul_eq_mul, Nat.cast_id, hdegree] using hgrade⟩

def mixedCechClass (r : ℂ) (n m : ℕ) (p : Poly)
    (hp : p.IsHomogeneous (1 + 4 * (n + m))) : DegreeOneCech r 0 :=
  QuotientAddGroup.mk (mixedRepresentative r n m p hp)

theorem mixedCechClass_add (r : ℂ) (n m : ℕ) (p q : Poly)
    (hp : p.IsHomogeneous (1 + 4 * (n + m)))
    (hq : q.IsHomogeneous (1 + 4 * (n + m))) :
    mixedCechClass r n m (p + q) (hp.add hq) =
      mixedCechClass r n m p hp + mixedCechClass r n m q hq := by
  have hrep : mixedRepresentative r n m (p + q) (hp.add hq) =
      mixedRepresentative r n m p hp + mixedRepresentative r n m q hq := by
    apply Subtype.ext
    exact (congrArg (mixedFraction r n m) (map_add (curveMap r 0) p q)).trans
      (mixedFraction_add r n m _ _)
  change (QuotientAddGroup.mk' (degreeOneBoundaries r 0)) _ =
    (QuotientAddGroup.mk' (degreeOneBoundaries r 0)) _ +
      (QuotientAddGroup.mk' (degreeOneBoundaries r 0)) _
  rw [hrep, map_add]

def firstPoleSection (r : ℂ) (n : ℕ) (p : Poly)
    (hp : p.IsHomogeneous (1 + 4 * n)) : FirstDegreeOne r 0 :=
  ⟨awayFraction r 0 (curveG1 r 0) n (curveMap r 0 p),
    awayFraction_mem_degreeOne r 0 _ 4 (curveG1_mem_grade r 0) n _
      (by simpa only [Nat.mul_comm] using curveMap_mem_grade r 0 hp)⟩

def secondPoleSection (r : ℂ) (m : ℕ) (p : Poly)
    (hp : p.IsHomogeneous (1 + 4 * m)) : SecondDegreeOne r 0 :=
  ⟨awayFraction r 0 (curveG2 r 0) m (curveMap r 0 p),
    awayFraction_mem_degreeOne r 0 _ 4 (curveG2_mem_grade r 0) m _
      (by simpa only [Nat.mul_comm] using curveMap_mem_grade r 0 hp)⟩

theorem mixedRepresentative_first (r : ℂ) (n : ℕ) (p : Poly)
    (hp : p.IsHomogeneous (1 + 4 * (n + 0))) :
    mixedRepresentative r n 0 p hp =
      firstDegreeOneRestriction r 0 (firstPoleSection r n p (by simpa using hp)) := by
  apply Subtype.ext
  change mixedFraction r n 0 (curveMap r 0 p) =
    awayRestriction r 0 (curveG1 r 0) (curveG2 r 0) (curveG1 r 0 * curveG2 r 0) rfl
      (awayFraction r 0 (curveG1 r 0) n (curveMap r 0 p))
  rw [awayRestriction_fraction]
  simp only [mixedFraction, Nat.add_zero, pow_zero, mul_one]

theorem mixedRepresentative_second (r : ℂ) (m : ℕ) (p : Poly)
    (hp : p.IsHomogeneous (1 + 4 * (0 + m))) :
    mixedRepresentative r 0 m p hp =
      secondDegreeOneRestriction r 0 (secondPoleSection r m p (by simpa using hp)) := by
  apply Subtype.ext
  change mixedFraction r 0 m (curveMap r 0 p) =
    awayRestriction r 0 (curveG2 r 0) (curveG1 r 0) (curveG1 r 0 * curveG2 r 0)
      (mul_comm _ _) (awayFraction r 0 (curveG2 r 0) m (curveMap r 0 p))
  rw [awayRestriction_fraction]
  simp only [mixedFraction, Nat.zero_add, pow_zero, mul_one]

theorem mixedCechClass_first_zero (r : ℂ) (n : ℕ) (p : Poly)
    (hp : p.IsHomogeneous (1 + 4 * (n + 0))) : mixedCechClass r n 0 p hp = 0 := by
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  refine ⟨(firstPoleSection r n p (by simpa using hp), 0), ?_⟩
  rw [mixedRepresentative_first]
  simp [degreeOneCoboundary]

theorem mixedCechClass_second_zero (r : ℂ) (m : ℕ) (p : Poly)
    (hp : p.IsHomogeneous (1 + 4 * (0 + m))) : mixedCechClass r 0 m p hp = 0 := by
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  refine ⟨(0, -(secondPoleSection r m p (by simpa using hp))), ?_⟩
  rw [mixedRepresentative_second]
  simp [degreeOneCoboundary]

theorem mixedCechClass_one_one (r : ℂ) (p : Poly) (hp : p.IsHomogeneous 9) :
    mixedCechClass r 1 1 p hp = degreeNineCechClass r 0 p hp := by
  apply congrArg QuotientAddGroup.mk
  apply Subtype.ext
  exact mixedFraction_balanced r 1 (curveMap r 0 p)

theorem degreeNineCechClass_zero (r : ℂ) :
    degreeNineCechClass r 0 0 (isHomogeneous_zero (Fin 4) ℂ 9) = 0 := by
  have hz : degreeNineRepresentative r 0 0 (isHomogeneous_zero (Fin 4) ℂ 9) = 0 := by
    apply Subtype.ext
    change awayFraction r 0 (curveG1 r 0 * curveG2 r 0) 1 (curveMap r 0 0) = 0
    rw [map_zero]
    exact Localization.mk_zero _
  change (QuotientAddGroup.mk' (degreeOneBoundaries r 0)) _ = 0
  rw [hz, map_zero]

theorem degreeNineCechClass_add (r : ℂ) (p q : Poly)
    (hp : p.IsHomogeneous 9) (hq : q.IsHomogeneous 9) :
    degreeNineCechClass r 0 (p + q) (hp.add hq) =
      degreeNineCechClass r 0 p hp + degreeNineCechClass r 0 q hq := by
  rw [← mixedCechClass_one_one, ← mixedCechClass_one_one, ← mixedCechClass_one_one]
  exact mixedCechClass_add r 1 1 p q hp hq

theorem mixedCechClass_relation (r : ℂ) (n m : ℕ) (p c d : Poly)
    (hp : p.IsHomogeneous (1 + 4 * ((n + 1) + (m + 1))))
    (hc : c.IsHomogeneous (1 + 4 * (n + (m + 1))))
    (hd : d.IsHomogeneous (1 + 4 * ((n + 1) + m)))
    (hrelation : curveMap r 0 p =
      curveMap r 0 c * curveG1 r 0 + curveMap r 0 d * curveG2 r 0) :
    mixedCechClass r (n + 1) (m + 1) p hp =
      mixedCechClass r n (m + 1) c hc + mixedCechClass r (n + 1) m d hd := by
  have hrep : mixedRepresentative r (n + 1) (m + 1) p hp =
      mixedRepresentative r n (m + 1) c hc + mixedRepresentative r (n + 1) m d hd := by
    apply Subtype.ext
    change mixedFraction r (n + 1) (m + 1) (curveMap r 0 p) =
      mixedFraction r n (m + 1) (curveMap r 0 c) +
        mixedFraction r (n + 1) m (curveMap r 0 d)
    rw [hrelation, mixedFraction_add, mixedFraction_mul_first, mixedFraction_mul_second]
  change (QuotientAddGroup.mk' (degreeOneBoundaries r 0)) _ =
    (QuotientAddGroup.mk' (degreeOneBoundaries r 0)) _ +
      (QuotientAddGroup.mk' (degreeOneBoundaries r 0)) _
  rw [hrep, map_add]

/-- Every pair of homogeneous pole orders reduces to an actual
degree-nine numerator with simple poles at both quartics. -/
theorem mixedCechClass_exists_degreeNine (r : ℂ) (hr : r ^ 3 = 2)
    (n m : ℕ) (p : Poly) (hp : p.IsHomogeneous (1 + 4 * (n + m))) :
    ∃ (q : Poly) (hq : q.IsHomogeneous 9),
      mixedCechClass r n m p hp = degreeNineCechClass r 0 q hq := by
  have aux : ∀ s n m, n + m = s →
      ∀ (p : Poly) (hp : p.IsHomogeneous (1 + 4 * (n + m))),
        ∃ (q : Poly) (hq : q.IsHomogeneous 9),
          mixedCechClass r n m p hp = degreeNineCechClass r 0 q hq := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
        intro n m hsum p hp
        cases n with
        | zero =>
            refine ⟨0, isHomogeneous_zero (Fin 4) ℂ 9, ?_⟩
            rw [mixedCechClass_second_zero, degreeNineCechClass_zero]
        | succ n =>
            cases m with
            | zero =>
                refine ⟨0, isHomogeneous_zero (Fin 4) ℂ 9, ?_⟩
                rw [mixedCechClass_first_zero, degreeNineCechClass_zero]
            | succ m =>
                by_cases hbase : n = 0 ∧ m = 0
                · obtain ⟨rfl, rfl⟩ := hbase
                  exact ⟨p, hp, mixedCechClass_one_one r p hp⟩
                · have hhigh : 9 < 1 + 4 * ((n + 1) + (m + 1)) := by omega
                  obtain ⟨c, d, hc, hd, hrelation⟩ :=
                    high_degree_curve_relation r hr hhigh p hp
                  have hc' : c.IsHomogeneous (1 + 4 * (n + (m + 1))) := by
                    convert hc using 1; omega
                  have hd' : d.IsHomogeneous (1 + 4 * ((n + 1) + m)) := by
                    convert hd using 1; omega
                  obtain ⟨qc, hqc, heqc⟩ :=
                    ih (n + (m + 1)) (by omega) n (m + 1) rfl c hc'
                  obtain ⟨qd, hqd, heqd⟩ :=
                    ih ((n + 1) + m) (by omega) (n + 1) m rfl d hd'
                  refine ⟨qc + qd, hqc.add hqd, ?_⟩
                  rw [mixedCechClass_relation r n m p c d hp hc' hd' hrelation,
                    heqc, heqd, degreeNineCechClass_add]
  exact aux (n + m) n m rfl p hp

/-- The degree-nine simple-pole construction is surjective onto the
entire actual degree-one Cech quotient, including arbitrary pole orders.
No geometric Serre-duality or comparison assumption is supplied. -/
theorem degreeNineCechClass_surjective (r : ℂ) (hr : r ^ 3 = 2)
    (z : DegreeOneCech r 0) :
    ∃ (p : Poly) (hp : p.IsHomogeneous 9), degreeNineCechClass r 0 p hp = z := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  obtain ⟨n, a, ha, hax⟩ := x.property
  obtain ⟨p, hp, hpa⟩ := ha
  change p.IsHomogeneous (1 + n * 8) at hp
  change curveMap r 0 p = a at hpa
  have hp' : p.IsHomogeneous (1 + 4 * (n + n)) := by
    convert hp using 1 <;> omega
  have hx : mixedRepresentative r n n p hp' = x := by
    apply Subtype.ext
    change mixedFraction r n n (curveMap r 0 p) = (x : Overlap r 0)
    rw [mixedFraction_balanced, hpa]
    exact hax
  obtain ⟨q, hq, heq⟩ := mixedCechClass_exists_degreeNine r hr n n p hp'
  refine ⟨q, hq, ?_⟩
  rw [← heq]
  change QuotientAddGroup.mk (mixedRepresentative r n n p hp') = QuotientAddGroup.mk x
  exact congrArg QuotientAddGroup.mk hx

/-- A complex multiple of the fixed normalization numerator, retaining
the actual degree-one Cech quotient rather than introducing a new space. -/
def normalizedCechClass (r c : ℂ) : DegreeOneCech r 0 :=
  degreeNineCechClass r 0 (C c * mon 1 8 0 0) ((mon_homogeneous 1 8 0 0).C_mul c)

theorem degreeNineCechClass_eq_normalized (r : ℂ) (hr : r ^ 3 = 2)
    (p : Poly) (hp : p.IsHomogeneous 9) :
    degreeNineCechClass r 0 p hp = normalizedCechClass r (traceLinear r p) := by
  have hr0 : r ≠ 0 := by intro h; simp [h] at hr
  have hmem := homogeneous_degreeNine_mod_trace r hr hp
  have heq := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw [map_sub, sub_eq_zero] at heq
  exact degreeNineCechClass_eq_of_reducedQuotient_eq r hr0 p _ hp
    ((mon_homogeneous 1 8 0 0).C_mul (traceLinear r p)) heq

/-- Every actual homogeneous Cech class, with no bound on its initial
pole orders, is represented by a complex multiple of `x0*x1^8/(g1*g2)`.
Uniqueness of this scalar requires the independent nonvanishing result. -/
theorem normalizedCechClass_surjective (r : ℂ) (hr : r ^ 3 = 2) :
    Function.Surjective (normalizedCechClass r) := by
  intro z
  obtain ⟨p, hp, hpz⟩ := degreeNineCechClass_surjective r hr z
  exact ⟨traceLinear r p, (degreeNineCechClass_eq_normalized r hr p hp).symm.trans hpz⟩

end CycleQ2GeometricCechPoleReduction

end

/-!
## The normalized trace coordinate on the entire actual Cech quotient

The actual quartic regular-pair theorem gives the converse to the
homogeneous boundary construction. Together with arbitrary-pole reduction,
this makes the fixed normalization numerator a bijective complex scalar
coordinate on the existing degree-one Cech quotient. These are actual
localization classes; no Serre-duality identification is assumed here.
-/

noncomputable section

namespace CycleQ2GeometricCechTrace

open MvPolynomial CycleQ2SeedTrace CycleQ2SeedCechTheta CycleQ2NormalConnecting
  CycleQ2GeometricProjectiveCurve CycleQ2GeometricKoszulTrace
  CycleQ2GeometricCechPoleReduction

/-- The finite normalized trace detects exactly the zero class in the
actual homogeneous quotient, including arbitrary-pole chart boundaries. -/
theorem degreeNineCechClass_eq_zero_iff_trace_zero
    (r : ℂ) (hr : r ^ 3 = 2) (p : Poly) (hp : p.IsHomogeneous 9) :
    degreeNineCechClass r 0 p hp = 0 ↔ traceLinear r p = 0 := by
  have hr0 : r ≠ 0 := by intro h; simp [h] at hr
  constructor
  · intro hz
    have hmem := (degreeNineCechClass_eq_zero_iff_reducedIdeal r hr0
      (CycleQ2GeometricCurveRegularPair.curveG1_regular r hr0)
      (CycleQ2GeometricCurveRegularPair.curveG2_regular_mod_curveG1 r hr0) p hp).mp hz
    exact traceLinear_zero_of_mem r hr hmem
  · exact CycleQ2GeometricTraceBoundary.degreeNineCechClass_zero_of_trace_zero r hr p hp

/-- Two homogeneous numerator representatives give the same actual
Cech class exactly when their computed traces agree. -/
theorem degreeNineCechClass_eq_iff_trace_eq
    (r : ℂ) (hr : r ^ 3 = 2) (p q : Poly)
    (hp : p.IsHomogeneous 9) (hq : q.IsHomogeneous 9) :
    degreeNineCechClass r 0 p hp = degreeNineCechClass r 0 q hq ↔
      traceLinear r p = traceLinear r q := by
  calc
    degreeNineCechClass r 0 p hp = degreeNineCechClass r 0 q hq ↔
        degreeNineCechClass r 0 (p - q) (hp.sub hq) = 0 := by
      rw [degreeNineCechClass_sub, sub_eq_zero]
    _ ↔ traceLinear r (p - q) = 0 :=
      degreeNineCechClass_eq_zero_iff_trace_zero r hr (p - q) (hp.sub hq)
    _ ↔ traceLinear r p = traceLinear r q := by rw [map_sub, sub_eq_zero]

theorem normalizedCechClass_injective (r : ℂ) (hr : r ^ 3 = 2) :
    Function.Injective (normalizedCechClass r) := by
  intro c d hcd
  have hp : (C c * mon 1 8 0 0).IsHomogeneous 9 :=
    (mon_homogeneous 1 8 0 0).C_mul c
  have hq : (C d * mon 1 8 0 0).IsHomogeneous 9 :=
    (mon_homogeneous 1 8 0 0).C_mul d
  have heq := (degreeNineCechClass_eq_iff_trace_eq r hr _ _ hp hq).mp hcd
  have hnormal : traceLinear r (mon 1 8 0 0) = 1 := trace_normalized r hr
  simpa only [traceLinear_C_mul, hnormal, mul_one] using heq

/-- Every class has exactly one scalar normalization coordinate. -/
theorem normalizedCechClass_bijective (r : ℂ) (hr : r ^ 3 = 2) :
    Function.Bijective (normalizedCechClass r) :=
  ⟨normalizedCechClass_injective r hr, normalizedCechClass_surjective r hr⟩

theorem existsUnique_normalizedCechClass (r : ℂ) (hr : r ^ 3 = 2)
    (z : DegreeOneCech r 0) : ∃! c : ℂ, normalizedCechClass r c = z :=
  (normalizedCechClass_bijective r hr).existsUnique z

end CycleQ2GeometricCechTrace

end

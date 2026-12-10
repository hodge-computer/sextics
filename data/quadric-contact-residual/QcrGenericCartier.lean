import Proposal.QcrFermatCartier

/-!
# Generic Cartier and Čech descent

This companion compares the thirty-open Jacobian cover with homogeneous Laurent
cochains, proves global Griffiths numerator surjectivity, and constructs the full
determinant-twisted character action on cohomology. Averaging gives homogeneous
numerators in the full polynomial character. It also proves invertibility after
field base change of an existing Cartier matrix.

Identification of this polynomial character with `NumeratorSector`, Cartier
equivariance for the full group, and unconditional Cartier matrix existence
remain to be established.
-/

set_option autoImplicit false

noncomputable section

namespace QcrGenericCartier

open MvPolynomial QcrMonomials QcrEtaleCharts QcrHodgeFrame QcrCartierLift
open QcrFermatCartier HodgeComputer.CechDeRham
open scoped BigOperators

attribute [local irreducible] overlapCYTangentEquiv overlapCYScalarEquiv chartCYTangentEquiv

section PrincipalCech

universe u
variable {A : Type u} [CommRing A]

/-- Restriction between principal localizations when the first denominator
divides the second. -/
private def principalMap (x y : A) (h : x ∣ y) : Localization.Away x →+* Localization.Away y :=
  IsLocalization.Away.lift x (IsLocalization.Away.isUnit_of_dvd y h)

@[simp] private theorem principalMap_algebraMap (x y : A) (h : x ∣ y) (a : A) :
    principalMap x y h (algebraMap A (Localization.Away x) a) =
      algebraMap A (Localization.Away y) a :=
  IsLocalization.Away.lift_eq x _ a

/-- A pairwise intersection in a finite principal cover. -/
private abbrev PrincipalPair {ι : Type*} (s : ι → A) (i j : ι) :=
  Localization.Away (s i * s j)

/-- A triple intersection in a finite principal cover. -/
private abbrev PrincipalTriple {ι : Type*} (s : ι → A) (i j k : ι) :=
  Localization.Away (s i * s j * s k)

private def principalLeft {ι : Type*} (s : ι → A) (i j : ι) :
    Localization.Away (s i) →+* PrincipalPair s i j :=
  principalMap _ _ (dvd_mul_right _ _)

private def principalRight {ι : Type*} (s : ι → A) (i j : ι) :
    Localization.Away (s j) →+* PrincipalPair s i j :=
  principalMap _ _ (dvd_mul_left _ _)

private def principalTripleLeft {ι : Type*} (s : ι → A) (i j k : ι) :
    PrincipalPair s i j →+* PrincipalTriple s i j k :=
  principalMap _ _ (dvd_mul_right _ _)

private def principalTripleOuter {ι : Type*} (s : ι → A) (i j k : ι) :
    PrincipalPair s i k →+* PrincipalTriple s i j k :=
  principalMap _ _ ⟨s j, by ac_rfl⟩

private def principalTripleMiddle {ι : Type*} (s : ι → A) (i j k : ι) :
    PrincipalPair s j k →+* PrincipalTriple s i j k :=
  principalMap _ _ ⟨s i, by ac_rfl⟩

/-- A finite family of localized one-cochains has one common denominator exponent. -/
private theorem principalCech_uniform_denominator {ι : Type*} [Fintype ι]
    (s : ι → A) (c : (i j : ι) → PrincipalPair s i j) :
    ∃ N : ℕ, ∃ r : ι → ι → A, ∀ i j,
      algebraMap A (PrincipalPair s i j) (s i * s j) ^ N * c i j =
        algebraMap A (PrincipalPair s i j) (r i j) := by
  classical
  choose n r hr using fun i j ↦ IsLocalization.Away.surj (s i * s j) (c i j)
  let N := Finset.univ.sup fun ij : ι × ι ↦ n ij.1 ij.2
  refine ⟨N, fun i j ↦ (s i * s j) ^ (N - n i j) * r i j, fun i j ↦ ?_⟩
  have hle : n i j ≤ N :=
    Finset.le_sup (f := fun ij : ι × ι ↦ n ij.1 ij.2) (Finset.mem_univ (i, j))
  have hp : algebraMap A (PrincipalPair s i j) (s i * s j) ^ N =
      algebraMap A (PrincipalPair s i j) (s i * s j) ^ (N - n i j) *
        algebraMap A (PrincipalPair s i j) (s i * s j) ^ n i j := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  calc
    _ = algebraMap A (PrincipalPair s i j) (s i * s j) ^ (N - n i j) *
        (c i j * algebraMap A (PrincipalPair s i j) (s i * s j) ^ n i j) := by
      rw [hp]
      ac_rfl
    _ = _ := by rw [hr]; simp only [map_mul, map_pow]

/-- After clearing pairwise denominators, the polynomial cocycle relation vanishes
on each triple localization. -/
private theorem principalCech_relation_locally_zero {ι : Type*}
    (s : ι → A) (c : (i j : ι) → PrincipalPair s i j) (N : ℕ) (r : ι → ι → A)
    (hr : ∀ i j, algebraMap A (PrincipalPair s i j) (s i * s j) ^ N * c i j =
      algebraMap A (PrincipalPair s i j) (r i j))
    (hc : ∀ i j k, principalTripleMiddle s i j k (c j k) -
      principalTripleOuter s i j k (c i k) + principalTripleLeft s i j k (c i j) = 0)
    (i j k : ι) :
    algebraMap A (PrincipalTriple s i j k)
      (s i ^ N * r j k - s j ^ N * r i k + s k ^ N * r i j) = 0 := by
  let f := algebraMap A (PrincipalTriple s i j k)
  have hl := congrArg (principalTripleLeft s i j k) (hr i j)
  have ho := congrArg (principalTripleOuter s i j k) (hr i k)
  have hm := congrArg (principalTripleMiddle s i j k) (hr j k)
  simp only [map_mul, map_pow, principalTripleLeft, principalTripleOuter,
    principalTripleMiddle, principalMap_algebraMap] at hl ho hm
  change f _ = 0
  calc
    _ = f (s i * s j * s k) ^ N *
        (principalTripleMiddle s i j k (c j k) -
          principalTripleOuter s i j k (c i k) + principalTripleLeft s i j k (c i j)) := by
      simp only [map_add, map_sub, map_mul, map_pow]
      have hleft : (f (s i) * f (s j)) ^ N *
          principalTripleLeft s i j k (c i j) = f (r i j) := hl
      have houter : (f (s i) * f (s k)) ^ N *
          principalTripleOuter s i j k (c i k) = f (r i k) := ho
      have hmiddle : (f (s j) * f (s k)) ^ N *
          principalTripleMiddle s i j k (c j k) = f (r j k) := hm
      rw [← hleft, ← houter, ← hmiddle]
      simp only [mul_pow]
      ring
    _ = 0 := by rw [hc, mul_zero]

/-- Enlarging a common denominator makes the cocycle relation an equality in
the base ring, even when that ring has zero divisors. -/
private theorem principalCech_exact_denominators {ι : Type*} [Fintype ι]
    (s : ι → A) (c : (i j : ι) → PrincipalPair s i j)
    (hc : ∀ i j k, principalTripleMiddle s i j k (c j k) -
      principalTripleOuter s i j k (c i k) + principalTripleLeft s i j k (c i j) = 0) :
    ∃ N : ℕ, ∃ r : ι → ι → A,
      (∀ i j, algebraMap A (PrincipalPair s i j) (s i * s j) ^ N * c i j =
        algebraMap A (PrincipalPair s i j) (r i j)) ∧
      ∀ i j k, s i ^ N * r j k - s j ^ N * r i k + s k ^ N * r i j = 0 := by
  classical
  obtain ⟨N, r, hr⟩ := principalCech_uniform_denominator s c
  have hex (i j k : ι) : ∃ m : ℕ, (s i * s j * s k) ^ m *
      (s i ^ N * r j k - s j ^ N * r i k + s k ^ N * r i j) = 0 := by
    have hz := principalCech_relation_locally_zero s c N r hr hc i j k
    obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq (s i * s j * s k)
      (hz.trans (map_zero (algebraMap A (PrincipalTriple s i j k))).symm)
    exact ⟨m, by simpa only [mul_zero] using hm⟩
  choose m hm using hex
  let M := Finset.univ.sup fun ijk : ι × ι × ι ↦ m ijk.1 ijk.2.1 ijk.2.2
  have hkill (i j k : ι) : (s i * s j * s k) ^ M *
      (s i ^ N * r j k - s j ^ N * r i k + s k ^ N * r i j) = 0 := by
    have hle : m i j k ≤ M := Finset.le_sup
      (f := fun ijk : ι × ι × ι ↦ m ijk.1 ijk.2.1 ijk.2.2)
      (Finset.mem_univ (i, j, k))
    calc
      _ = (s i * s j * s k) ^ (M - m i j k) *
          ((s i * s j * s k) ^ m i j k *
            (s i ^ N * r j k - s j ^ N * r i k + s k ^ N * r i j)) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
      _ = 0 := by rw [hm, mul_zero]
  refine ⟨N + M, fun i j ↦ (s i * s j) ^ M * r i j, ?_, ?_⟩
  · intro i j
    calc
      _ = algebraMap A (PrincipalPair s i j) (s i * s j) ^ M *
          (algebraMap A (PrincipalPair s i j) (s i * s j) ^ N * c i j) := by
        rw [pow_add]
        ring
      _ = algebraMap A (PrincipalPair s i j) (s i * s j) ^ M *
          algebraMap A (PrincipalPair s i j) (r i j) := by rw [hr]
      _ = _ := by simp only [map_mul, map_pow]
  · intro i j k
    calc
      _ = (s i * s j * s k) ^ M *
          (s i ^ N * r j k - s j ^ N * r i k + s k ^ N * r i j) := by
        simp only [pow_add, mul_pow]
        ring
      _ = 0 := hkill i j k

/-- A finite principal cover admits a partition of unity at every common power. -/
private theorem principal_partition_of_unity {ι : Type*} [Fintype ι]
    (s : ι → A) (hs : Ideal.span (Set.range s) = ⊤) (N : ℕ) :
    ∃ a : ι → A, ∑ i, a i * s i ^ N = 1 := by
  have hpow : Ideal.span (Set.range fun i ↦ s i ^ N) = ⊤ := by
    have he : (fun x : A ↦ x ^ N) '' Set.range s = Set.range (fun i ↦ s i ^ N) := by
      ext x
      simp
    rw [← he]
    exact Ideal.span_pow_eq_top (Set.range s) hs N
  have hmem : (1 : A) ∈ Ideal.span (Set.range fun i ↦ s i ^ N) := by
    rw [hpow]
    trivial
  obtain ⟨a, ha⟩ := (Ideal.mem_span_range_iff_exists_fun).mp hmem
  exact ⟨a, by simpa only [smul_eq_mul] using ha⟩

/-- Every scalar one-cocycle on a finite principal cover of an affine ring is
a coboundary. No reducedness or domain hypothesis is needed. -/
private theorem principalCech_H1_vanish {ι : Type*} [Fintype ι]
    (s : ι → A) (hs : Ideal.span (Set.range s) = ⊤)
    (c : (i j : ι) → PrincipalPair s i j)
    (hc : ∀ i j k, principalTripleMiddle s i j k (c j k) -
      principalTripleOuter s i j k (c i k) + principalTripleLeft s i j k (c i j) = 0) :
    ∃ b : (i : ι) → Localization.Away (s i),
      ∀ i j, c i j = principalRight s i j (b j) - principalLeft s i j (b i) := by
  classical
  obtain ⟨N, r, hr, hrel⟩ := principalCech_exact_denominators s c hc
  obtain ⟨a, ha⟩ := principal_partition_of_unity s hs N
  let t (j : ι) := ∑ i, a i * r i j
  have hpoly (i j : ι) : s i ^ N * t j - s j ^ N * t i = r i j := by
    calc
      _ = ∑ k, a k * (s k ^ N * r i j) := by
        dsimp only [t]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro k _
        linear_combination -a k * hrel k i j
      _ = (∑ k, a k * s k ^ N) * r i j := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := by rw [ha, one_mul]
  let hu (j : ι) : IsUnit (algebraMap A (Localization.Away (s j)) (s j) ^ N) :=
    (IsLocalization.Away.algebraMap_isUnit (s j)).pow N
  let b (j : ι) : Localization.Away (s j) :=
    (↑(hu j).unit⁻¹ : Localization.Away (s j)) * algebraMap A _ (t j)
  have hb (j : ι) : algebraMap A (Localization.Away (s j)) (s j) ^ N * b j =
      algebraMap A _ (t j) := by
    dsimp only [b]
    rw [← mul_assoc, (hu j).mul_val_inv, one_mul]
  refine ⟨b, fun i j ↦ ?_⟩
  let f := algebraMap A (PrincipalPair s i j)
  have hl := congrArg (principalLeft s i j) (hb i)
  have hright := congrArg (principalRight s i j) (hb j)
  simp only [map_mul, map_pow, principalLeft, principalRight,
    principalMap_algebraMap] at hl hright
  have hL : f (s i) ^ N * principalLeft s i j (b i) = f (t i) := hl
  have hR : f (s j) ^ N * principalRight s i j (b j) = f (t j) := hright
  apply ((IsLocalization.Away.algebraMap_isUnit
    (S := PrincipalPair s i j) (s i * s j)).pow N).mul_right_inj.mp
  rw [hr]
  change f (r i j) = f (s i * s j) ^ N * _
  calc
    _ = f (s i ^ N * t j - s j ^ N * t i) := congrArg f (hpoly i j).symm
    _ = f (s i) ^ N * (f (s j) ^ N * principalRight s i j (b j)) -
        f (s j) ^ N * (f (s i) ^ N * principalLeft s i j (b i)) := by
      rw [map_sub, map_mul, map_mul, map_pow, map_pow, hL, hR]
    _ = _ := by simp only [map_mul, mul_pow]; ring

private theorem koszul_sub (x y z s a b c dx dy dz : A) :
    x * (s * a - (y * dz - z * dy)) -
      y * (s * b - (x * dz - z * dx)) +
      z * (s * c - (x * dy - y * dx)) = s * (x * a - y * b + z * c) := by
  ring

private theorem koszul_scale (u : Aˣ) (x y z a b c : A) :
    (u : A) ^ 2 * (x * a - y * b + z * c) =
      (u : A) ^ 3 * ((↑u⁻¹ * x) * a - (↑u⁻¹ * y) * b + (↑u⁻¹ * z) * c) := by
  have hu : (u : A) ^ 3 * (↑u⁻¹ : A) = (u : A) ^ 2 := by
    rw [pow_succ, mul_assoc, Units.mul_inv, mul_one]
  simp only [mul_add, mul_sub, ← mul_assoc, hu]

private theorem koszul_swap_first (x y z a b c d : A) (h : c + d = 0) :
    (x * a - y * b + z * c) + (y * b - x * a + z * d) = 0 := by
  linear_combination z * h

private theorem koszul_swap_last (x y z a b c d : A) (h : a + d = 0) :
    (x * a - y * b + z * c) + (x * d - z * c + y * b) = 0 := by
  linear_combination x * h

private theorem koszul_square (x y z w a b c d e f : A) :
    x * (y * a - z * b + w * c) - y * (x * a - z * d + w * e) +
      z * (x * b - y * d + w * f) - w * (x * c - y * e + z * f) = 0 := by
  ring

private theorem koszul_correct (x y z a b c d e f : A)
    (h : x * a - y * b + z * c = x * d - y * e + z * f) :
    x * (a - d) - y * (b - e) + z * (c - f) = 0 := by
  linear_combination h

private theorem correct_sub (s t a b q : A) (h : s * t = 1) :
    s * a - b = s * (a - t * q) - (b - q) := by
  linear_combination q * h

private theorem normal_difference (s z a b c d e f : A) :
    s * ((a - b) - z * (c - d)) - (e - f) =
      (f - s * (b - z * d)) - (e - s * (a - z * c)) := by
  ring

end PrincipalCech

section InstanceShortcuts

universe u
variable {R : Type u} [CommRing R] (F : MvPolynomial (Fin 6) R)

/-! Section-local shortcuts for the instances that typeclass resolution keeps
re-deriving on chart and Laurent hypersurface rings. Each is the instance that
resolution already finds, so nothing changes up to unfolding. -/

@[reducible] private def chartRing_commRing (a : Fin 6) :
    CommRing (chartRing F a) := inferInstance

@[reducible] private def chartRing_ring (a : Fin 6) :
    Ring (chartRing F a) := inferInstance

@[reducible] private def chartRing_commSemiring (a : Fin 6) :
    CommSemiring (chartRing F a) := inferInstance

@[reducible] private def chartRing_semiring (a : Fin 6) :
    Semiring (chartRing F a) := inferInstance

@[reducible] private def chartRing_monoidWithZero (a : Fin 6) :
    MonoidWithZero (chartRing F a) := inferInstance

@[reducible] private def chartRing_monoid (a : Fin 6) :
    Monoid (chartRing F a) := inferInstance

@[reducible] private def chartRing_commMonoid (a : Fin 6) :
    CommMonoid (chartRing F a) := inferInstance

@[reducible] private def chartRing_addCommGroup (a : Fin 6) :
    AddCommGroup (chartRing F a) := inferInstance

@[reducible] private def chartRing_addGroup (a : Fin 6) :
    AddGroup (chartRing F a) := inferInstance

@[reducible] private def chartRing_addCommMonoid (a : Fin 6) :
    AddCommMonoid (chartRing F a) := inferInstance

@[reducible] private def chartRing_addMonoid (a : Fin 6) :
    AddMonoid (chartRing F a) := inferInstance

@[reducible] private def chartRing_distribMulAction (a : Fin 6) :
    DistribMulAction (chartRing F a) (chartRing F a) := inferInstance

@[reducible] private def chartRing_algebra (a : Fin 6) :
    Algebra R (chartRing F a) := inferInstance

@[reducible] private def chartRing_module (a : Fin 6) :
    Module R (chartRing F a) := inferInstance

@[reducible] private def laurentRing_commRing (S : Finset (Fin 6)) :
    CommRing (laurentHypersurfaceRing F S) := inferInstance

@[reducible] private def laurentRing_ring (S : Finset (Fin 6)) :
    Ring (laurentHypersurfaceRing F S) := inferInstance

@[reducible] private def laurentRing_commSemiring (S : Finset (Fin 6)) :
    CommSemiring (laurentHypersurfaceRing F S) := inferInstance

@[reducible] private def laurentRing_semiring (S : Finset (Fin 6)) :
    Semiring (laurentHypersurfaceRing F S) := inferInstance

@[reducible] private def laurentRing_monoidWithZero (S : Finset (Fin 6)) :
    MonoidWithZero (laurentHypersurfaceRing F S) := inferInstance

@[reducible] private def laurentRing_monoid (S : Finset (Fin 6)) :
    Monoid (laurentHypersurfaceRing F S) := inferInstance

@[reducible] private def laurentRing_commMonoid (S : Finset (Fin 6)) :
    CommMonoid (laurentHypersurfaceRing F S) := inferInstance

@[reducible] private def laurentRing_addCommGroup (S : Finset (Fin 6)) :
    AddCommGroup (laurentHypersurfaceRing F S) := inferInstance

@[reducible] private def laurentRing_addGroup (S : Finset (Fin 6)) :
    AddGroup (laurentHypersurfaceRing F S) := inferInstance

@[reducible] private def laurentRing_addCommMonoid (S : Finset (Fin 6)) :
    AddCommMonoid (laurentHypersurfaceRing F S) := inferInstance

@[reducible] private def laurentRing_addMonoid (S : Finset (Fin 6)) :
    AddMonoid (laurentHypersurfaceRing F S) := inferInstance

attribute [local instance] laurentRing_semiring laurentRing_addCommMonoid laurentRing_monoidWithZero
  laurentRing_monoid laurentRing_addMonoid

@[reducible] private def laurentRing_distribMulAction (S : Finset (Fin 6)) :
    DistribMulAction (laurentHypersurfaceRing F S) (laurentHypersurfaceRing F S) := inferInstance

@[reducible] private def laurentRing_algebra (S : Finset (Fin 6)) :
    Algebra R (laurentHypersurfaceRing F S) := inferInstance

@[reducible] private def laurentRing_module (S : Finset (Fin 6)) :
    Module R (laurentHypersurfaceRing F S) := inferInstance

end InstanceShortcuts

section ChartInstances

attribute [local instance]
  chartRing_commRing chartRing_ring chartRing_commSemiring chartRing_semiring
  chartRing_monoidWithZero chartRing_monoid chartRing_commMonoid chartRing_addCommGroup
  chartRing_addGroup chartRing_addCommMonoid chartRing_addMonoid chartRing_distribMulAction
  chartRing_algebra chartRing_module laurentRing_commRing laurentRing_ring
  laurentRing_commSemiring laurentRing_semiring laurentRing_monoidWithZero laurentRing_monoid
  laurentRing_commMonoid laurentRing_addCommGroup laurentRing_addGroup laurentRing_addCommMonoid
  laurentRing_addMonoid laurentRing_distribMulAction laurentRing_algebra laurentRing_module

section AffineJacobianCech

universe u
variable {R : Type u} [CommRing R]

/-- The five partial-derivative denominators in an ordinary coordinate patch. -/
private abbrev affineJacobianCover (F : MvPolynomial (Fin 6) R) (a : Fin 6) :
    AffineCoord a → chartRing F a := fun i ↦ dehomogPart a i.1 F

private theorem affine_overlapDenominator (F : MvPolynomial (Fin 6) R) (a : Fin 6)
    (i j : AffineCoord a) :
    overlapDenominator F (affineChartIdx a i) (affineChartIdx a j) =
      affineJacobianCover F a i * affineJacobianCover F a j := by
  simp [overlapDenominator, affineChartIdx]

/-- Actual same-patch overlaps agree with pairwise principal localizations. -/
private def affinePairEquiv (F : MvPolynomial (Fin 6) R) (a : Fin 6)
    (i j : AffineCoord a) :
    overlapRing F (affineChartIdx a i) (affineChartIdx a j) ≃ₐ[chartRing F a]
      PrincipalPair (affineJacobianCover F a) i j := by
  let T := overlapRing F (affineChartIdx a i) (affineChartIdx a j)
  let : IsLocalization.Away
      (affineJacobianCover F a i * affineJacobianCover F a j) T :=
    Eq.mp (congrArg (fun d : chartRing F a ↦ IsLocalization.Away d T)
      (affine_overlapDenominator F a i j)) inferInstance
  exact IsLocalization.algEquiv
    (Submonoid.powers (affineJacobianCover F a i * affineJacobianCover F a j)) _ _

private theorem affinePairEquiv_left (F : MvPolynomial (Fin 6) R) (a : Fin 6)
    (i j : AffineCoord a) :
    (affinePairEquiv F a i j).toRingHom.comp
        (resLeft F (affineChartIdx a i) (affineChartIdx a j)).toRingHom =
      principalLeft (affineJacobianCover F a) i j := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (affineJacobianCover F a i))
  apply RingHom.ext
  intro x
  change affinePairEquiv F a i j
    (resLeft F (affineChartIdx a i) (affineChartIdx a j)
      (algebraMap (chartRing F a) _ x)) = _
  rw [resLeft_base]
  simpa only [RingHom.comp_apply, principalLeft, principalMap_algebraMap,
    overlapBase, IsScalarTower.toAlgHom_apply] using
    (affinePairEquiv F a i j).commutes x

private theorem affinePairEquiv_right (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (a : Fin 6) (i j : AffineCoord a) :
    (affinePairEquiv F a i j).toRingHom.comp
        (resRight F hF (affineChartIdx a i) (affineChartIdx a j)).toRingHom =
      principalRight (affineJacobianCover F a) i j := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (affineJacobianCover F a j))
  apply RingHom.ext
  intro x
  change affinePairEquiv F a i j
    (resRight F hF (affineChartIdx a i) (affineChartIdx a j)
      (algebraMap (chartRing F a) _ x)) = _
  rw [resRight_base, overlapRightBase_same]
  simpa only [RingHom.comp_apply, principalRight, principalMap_algebraMap,
    overlapBase, IsScalarTower.toAlgHom_apply] using
    (affinePairEquiv F a i j).commutes x

/-- The actual triple denominator and the product of the three partials invert
the same elements; this is the map needed to transfer the cocycle equation. -/
private def affineTripleToPrincipal (F : MvPolynomial (Fin 6) R) (a : Fin 6)
    (i j k : AffineCoord a) :
    tripleOverlapRing F (affineChartIdx a i) (affineChartIdx a j) (affineChartIdx a k) →+*
      PrincipalTriple (affineJacobianCover F a) i j k := by
  let s := affineJacobianCover F a
  let T := PrincipalTriple s i j k
  have hi : IsUnit (algebraMap (chartRing F a) T (s i)) :=
    IsLocalization.Away.isUnit_of_dvd (s i * s j * s k) ⟨s j * s k, by ac_rfl⟩
  have hj : IsUnit (algebraMap (chartRing F a) T (s j)) :=
    IsLocalization.Away.isUnit_of_dvd (s i * s j * s k) ⟨s i * s k, by ac_rfl⟩
  have hk : IsUnit (algebraMap (chartRing F a) T (s k)) :=
    IsLocalization.Away.isUnit_of_dvd (s i * s j * s k) ⟨s i * s j, by ac_rfl⟩
  apply IsLocalization.Away.lift
    (overlapDenominator F (affineChartIdx a i) (affineChartIdx a j) *
      overlapDenominator F (affineChartIdx a i) (affineChartIdx a k))
  rw [affine_overlapDenominator, affine_overlapDenominator, map_mul, map_mul, map_mul]
  exact (hi.mul hj).mul (hi.mul hk)

@[simp] private theorem affineTripleToPrincipal_base (F : MvPolynomial (Fin 6) R) (a : Fin 6)
    (i j k : AffineCoord a) (x : chartRing F a) :
    affineTripleToPrincipal F a i j k
        (tripleBase F (affineChartIdx a i) (affineChartIdx a j) (affineChartIdx a k) x) =
      algebraMap (chartRing F a) (PrincipalTriple (affineJacobianCover F a) i j k) x := by
  simp only [affineTripleToPrincipal, tripleBase, IsScalarTower.toAlgHom_apply]
  rw [IsLocalization.Away.lift_eq]

private theorem affineTripleToPrincipal_left (F : MvPolynomial (Fin 6) R) (a : Fin 6)
    (i j k : AffineCoord a) :
    (affineTripleToPrincipal F a i j k).comp
        (overlapToTripleLeft F (affineChartIdx a i) (affineChartIdx a j)
          (affineChartIdx a k)).toRingHom =
      (principalTripleLeft (affineJacobianCover F a) i j k).comp
        (affinePairEquiv F a i j).toRingHom := by
  apply IsLocalization.ringHom_ext
    (Submonoid.powers (overlapDenominator F (affineChartIdx a i) (affineChartIdx a j)))
  apply RingHom.ext
  intro x
  change affineTripleToPrincipal F a i j k
      (overlapToTripleLeft F (affineChartIdx a i) (affineChartIdx a j) (affineChartIdx a k)
        (overlapBase F (affineChartIdx a i) (affineChartIdx a j) x)) =
    principalTripleLeft (affineJacobianCover F a) i j k
      (affinePairEquiv F a i j (overlapBase F (affineChartIdx a i) (affineChartIdx a j) x))
  rw [overlapToTripleLeft_base, affineTripleToPrincipal_base]
  simp only [overlapBase, IsScalarTower.toAlgHom_apply, AlgEquiv.commutes,
    principalTripleLeft, principalMap_algebraMap]

private theorem affineTripleToPrincipal_outer (F : MvPolynomial (Fin 6) R) (a : Fin 6)
    (i j k : AffineCoord a) :
    (affineTripleToPrincipal F a i j k).comp
        (overlapToTripleOuter F (affineChartIdx a i) (affineChartIdx a j)
          (affineChartIdx a k)).toRingHom =
      (principalTripleOuter (affineJacobianCover F a) i j k).comp
        (affinePairEquiv F a i k).toRingHom := by
  apply IsLocalization.ringHom_ext
    (Submonoid.powers (overlapDenominator F (affineChartIdx a i) (affineChartIdx a k)))
  apply RingHom.ext
  intro x
  change affineTripleToPrincipal F a i j k
      (overlapToTripleOuter F (affineChartIdx a i) (affineChartIdx a j) (affineChartIdx a k)
        (overlapBase F (affineChartIdx a i) (affineChartIdx a k) x)) =
    principalTripleOuter (affineJacobianCover F a) i j k
      (affinePairEquiv F a i k (overlapBase F (affineChartIdx a i) (affineChartIdx a k) x))
  rw [overlapToTripleOuter_base, affineTripleToPrincipal_base]
  simp only [overlapBase, IsScalarTower.toAlgHom_apply, AlgEquiv.commutes,
    principalTripleOuter, principalMap_algebraMap]

private theorem affineTripleToPrincipal_middle (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (a : Fin 6) (i j k : AffineCoord a) :
    (affineTripleToPrincipal F a i j k).comp
        (overlapToTripleMiddle F hF (affineChartIdx a i) (affineChartIdx a j)
          (affineChartIdx a k)).toRingHom =
      (principalTripleMiddle (affineJacobianCover F a) i j k).comp
        (affinePairEquiv F a j k).toRingHom := by
  apply IsLocalization.ringHom_ext
    (Submonoid.powers (overlapDenominator F (affineChartIdx a j) (affineChartIdx a k)))
  apply RingHom.ext
  intro x
  change affineTripleToPrincipal F a i j k
      (overlapToTripleMiddle F hF (affineChartIdx a i) (affineChartIdx a j) (affineChartIdx a k)
        (overlapBase F (affineChartIdx a j) (affineChartIdx a k) x)) =
    principalTripleMiddle (affineJacobianCover F a) i j k
      (affinePairEquiv F a j k (overlapBase F (affineChartIdx a j) (affineChartIdx a k) x))
  rw [overlapToTripleMiddle_base, overlapRightBase_same, overlapToTripleLeft_base,
    affineTripleToPrincipal_base]
  simp only [overlapBase, IsScalarTower.toAlgHom_apply, AlgEquiv.commutes,
    principalTripleMiddle, principalMap_algebraMap]

/-- Scalar Čech one-cocycles on the five actual Jacobian opens of an affine
coordinate patch are coboundaries in those same chart rings. -/
private theorem affineJacobian_H1_vanish (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F) (a : Fin 6)
    (c : (i j : AffineCoord a) → overlapRing F (affineChartIdx a i) (affineChartIdx a j))
    (hc : ∀ i j k,
      overlapToTripleMiddle F hF (affineChartIdx a i) (affineChartIdx a j) (affineChartIdx a k)
          (c j k) -
        overlapToTripleOuter F (affineChartIdx a i) (affineChartIdx a j) (affineChartIdx a k)
          (c i k) +
        overlapToTripleLeft F (affineChartIdx a i) (affineChartIdx a j) (affineChartIdx a k)
          (c i j) = 0) :
    ∃ b : (i : AffineCoord a) → etaleChartRing F (affineChartIdx a i), ∀ i j,
      c i j = resRight F hF (affineChartIdx a i) (affineChartIdx a j) (b j) -
        resLeft F (affineChartIdx a i) (affineChartIdx a j) (b i) := by
  let c' (i j : AffineCoord a) := affinePairEquiv F a i j (c i j)
  have hc' (i j k : AffineCoord a) :
      principalTripleMiddle (affineJacobianCover F a) i j k (c' j k) -
        principalTripleOuter (affineJacobianCover F a) i j k (c' i k) +
        principalTripleLeft (affineJacobianCover F a) i j k (c' i j) = 0 := by
    have h := congrArg (affineTripleToPrincipal F a i j k) (hc i j k)
    have hl := RingHom.congr_fun (affineTripleToPrincipal_left F a i j k) (c i j)
    have ho := RingHom.congr_fun (affineTripleToPrincipal_outer F a i j k) (c i k)
    have hm := RingHom.congr_fun (affineTripleToPrincipal_middle F hF a i j k) (c j k)
    change affineTripleToPrincipal F a i j k
        (overlapToTripleLeft F (affineChartIdx a i) (affineChartIdx a j) (affineChartIdx a k)
          (c i j)) = principalTripleLeft (affineJacobianCover F a) i j k (c' i j) at hl
    change affineTripleToPrincipal F a i j k
        (overlapToTripleOuter F (affineChartIdx a i) (affineChartIdx a j) (affineChartIdx a k)
          (c i k)) = principalTripleOuter (affineJacobianCover F a) i j k (c' i k) at ho
    change affineTripleToPrincipal F a i j k
        (overlapToTripleMiddle F hF (affineChartIdx a i) (affineChartIdx a j) (affineChartIdx a k)
          (c j k)) = principalTripleMiddle (affineJacobianCover F a) i j k (c' j k) at hm
    exact (congrArg₂ (· + ·) (congrArg₂ (· - ·) hm ho) hl).symm.trans
      ((congrArg (· + _) (RingHom.map_sub (affineTripleToPrincipal F a i j k) _ _).symm).trans
        ((RingHom.map_add (affineTripleToPrincipal F a i j k) _ _).symm.trans
          (h.trans (RingHom.map_zero (affineTripleToPrincipal F a i j k)))))
  obtain ⟨b, hb⟩ := principalCech_H1_vanish (affineJacobianCover F a)
    (chartJacobianIdeal_eq_top F hF hs a) c' hc'
  refine ⟨b, fun i j ↦ ?_⟩
  apply (affinePairEquiv F a i j).injective
  have hl := RingHom.congr_fun (affinePairEquiv_left F a i j) (b i)
  have hr := RingHom.congr_fun (affinePairEquiv_right F hF a i j) (b j)
  change affinePairEquiv F a i j
      (resLeft F (affineChartIdx a i) (affineChartIdx a j) (b i)) =
    principalLeft (affineJacobianCover F a) i j (b i) at hl
  change affinePairEquiv F a i j
      (resRight F hF (affineChartIdx a i) (affineChartIdx a j) (b j)) =
    principalRight (affineJacobianCover F a) i j (b j) at hr
  exact (hb i j).trans ((map_sub (affinePairEquiv F a i j) _ _).trans
    (congrArg₂ (· - ·) hr hl)).symm

end AffineJacobianCech

section PointRestriction

universe u
variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]

private theorem overlap_hom_ext (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx)
    (f g : overlapRing F ia jb →ₐ[R] B)
    (h : ∀ k, f (overlapCoord F ia jb k) = g (overlapCoord F ia jb k)) : f = g := by
  apply IsLocalization.algHom_ext (Submonoid.powers (overlapDenominator F ia jb))
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro k
  change f (overlapBase F ia jb (chartMap F ia.1.2 (X k))) =
    g (overlapBase F ia jb (chartMap F ia.1.2 (X k)))
  simpa only [overlapCoord, chartCoord, dehomog_X_ne] using h k.1

set_option genInjectivity false in
set_option genSizeOfSpec false in
private structure TriplePoint (F : MvPolynomial (Fin 6) R) (ia jb kc : ChartIdx)
    (B : Type u) [CommRing B] [Algebra R B] extends PairPoint F ia jb B where
  thirdUnit : Bˣ
  third_spec : coord kc.1.2 = thirdUnit
  third_partial : IsUnit (aeval coord (pderiv kc.1.1 F))

namespace TriplePoint

variable {F : MvPolynomial (Fin 6) R} {ia jb kc : ChartIdx}

private def outer (pt : TriplePoint F ia jb kc B) : PairPoint F ia kc B where
  coord := pt.coord
  equation := pt.equation
  leftUnit := pt.leftUnit
  rightUnit := pt.thirdUnit
  left_spec := pt.left_spec
  right_spec := pt.third_spec
  left_partial := pt.left_partial
  right_partial := pt.third_partial

private def middle (pt : TriplePoint F ia jb kc B) : PairPoint F jb kc B where
  coord := pt.coord
  equation := pt.equation
  leftUnit := pt.rightUnit
  rightUnit := pt.thirdUnit
  left_spec := pt.right_spec
  right_spec := pt.third_spec
  left_partial := pt.right_partial
  right_partial := pt.third_partial

private def map (pt : TriplePoint F ia jb kc B) (hF : F.IsHomogeneous 6) :
    tripleOverlapRing F ia jb kc →ₐ[R] B :=
  IsLocalization.Away.liftAlgHom
    (overlapDenominator F ia jb * overlapDenominator F ia kc)
    (f := pt.toPairPoint.leftChart hF)
    (by
      rw [map_mul]
      exact (pt.toPairPoint.denominator_unit hF).mul (pt.outer.denominator_unit hF))

@[simp] private theorem map_base (pt : TriplePoint F ia jb kc B) (hF : F.IsHomogeneous 6)
    (x : chartRing F ia.1.2) :
    pt.map hF (tripleBase F ia jb kc x) = pt.toPairPoint.leftChart hF x := by
  simp only [map, tripleBase, IsScalarTower.toAlgHom_apply]
  rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  rfl

private theorem left_square (pt : TriplePoint F ia jb kc B) (hF : F.IsHomogeneous 6) :
    (pt.map hF).comp (overlapToTripleLeft F ia jb kc) = pt.toPairPoint.overlapMap hF := by
  apply overlap_hom_ext
  intro k
  change pt.map hF (overlapToTripleLeft F ia jb kc
    (overlapBase F ia jb (chartCoord F ia.1.2 k))) = _
  rw [overlapToTripleLeft_base, pt.map_base, PairPoint.overlapMap_coord]
  exact chartPointMap_coord F hF pt.coord pt.equation ia.1.2 pt.leftUnit pt.left_spec k

private theorem outer_square (pt : TriplePoint F ia jb kc B) (hF : F.IsHomogeneous 6) :
    (pt.map hF).comp (overlapToTripleOuter F ia jb kc) = pt.outer.overlapMap hF := by
  apply overlap_hom_ext
  intro k
  change pt.map hF (overlapToTripleOuter F ia jb kc
    (overlapBase F ia kc (chartCoord F ia.1.2 k))) = _
  rw [overlapToTripleOuter_base, pt.map_base, PairPoint.overlapMap_coord]
  exact chartPointMap_coord F hF pt.coord pt.equation ia.1.2 pt.leftUnit pt.left_spec k

private theorem middle_square (pt : TriplePoint F ia jb kc B) (hF : F.IsHomogeneous 6) :
    (pt.map hF).comp (overlapToTripleMiddle F hF ia jb kc) = pt.middle.overlapMap hF := by
  apply overlap_hom_ext
  intro k
  have hl (x : overlapRing F ia jb) :
      pt.map hF (overlapToTripleLeft F ia jb kc x) = pt.toPairPoint.overlapMap hF x :=
    AlgHom.congr_fun (pt.left_square hF) x
  change pt.map hF (overlapToTripleMiddle F hF ia jb kc
    (overlapBase F jb kc (chartCoord F jb.1.2 k))) = _
  rw [overlapToTripleMiddle_base, hl, overlapRightBase_coord, map_mul,
    PairPoint.inverseScale, PairPoint.overlapMap_coord, PairPoint.overlapMap_coord]
  change ((↑pt.rightUnit⁻¹ : B) * (pt.leftUnit : B)) *
    ((↑pt.leftUnit⁻¹ : B) * pt.coord k) = (↑pt.rightUnit⁻¹ : B) * pt.coord k
  calc
    _ = (↑pt.rightUnit⁻¹ : B) *
        (((pt.leftUnit : B) * (↑pt.leftUnit⁻¹ : B)) * pt.coord k) := by ac_rfl
    _ = _ := by rw [Units.mul_inv, one_mul]

private theorem map_scale (pt : TriplePoint F ia jb kc B) (hF : F.IsHomogeneous 6) :
    pt.map hF (tripleScale F ia jb kc : tripleOverlapRing F ia jb kc) =
      (↑pt.leftUnit⁻¹ : B) * pt.rightUnit := by
  change pt.map hF (overlapToTripleLeft F ia jb kc (overlapScale F ia jb)) = _
  have h := AlgHom.congr_fun (pt.left_square hF) (overlapScale F ia jb)
  exact h.trans (congrArg (fun v : Bˣ ↦ (v : B)) (pt.toPairPoint.scale_unit hF))

end TriplePoint

private abbrev ScalarCech0 (F : MvPolynomial (Fin 6) R) :=
  (ia : ChartIdx) → etaleChartRing F ia

private abbrev ScalarCech1 (F : MvPolynomial (Fin 6) R) :=
  (ia jb : ChartIdx) → overlapRing F ia jb

private def IsTwistedCocycle (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (n : ℕ) (c : ScalarCech1 F) : Prop :=
  ∀ ia jb kc, (tripleScale F ia jb kc : tripleOverlapRing F ia jb kc) ^ n *
      overlapToTripleMiddle F hF ia jb kc (c jb kc) -
    overlapToTripleOuter F ia jb kc (c ia kc) +
    overlapToTripleLeft F ia jb kc (c ia jb) = 0

private theorem twisted_cocycle_at_point (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (n : ℕ) (c : ScalarCech1 F)
    (hc : IsTwistedCocycle F hF n c) (ia jb kc : ChartIdx)
    (pt : TriplePoint F ia jb kc B) :
    (pt.rightUnit : B) ^ n * pt.middle.overlapMap hF (c jb kc) -
      (pt.leftUnit : B) ^ n * pt.outer.overlapMap hF (c ia kc) +
      (pt.leftUnit : B) ^ n * pt.toPairPoint.overlapMap hF (c ia jb) = 0 := by
  have hl := AlgHom.congr_fun (pt.left_square hF) (c ia jb)
  have ho := AlgHom.congr_fun (pt.outer_square hF) (c ia kc)
  have hm := AlgHom.congr_fun (pt.middle_square hF) (c jb kc)
  simp only [AlgHom.comp_apply] at hl ho hm
  have he := congrArg (pt.map hF) (hc ia jb kc)
  simp only [map_add, map_sub, map_mul, map_pow, map_zero, hl, ho, hm, pt.map_scale hF] at he
  have hunit : (pt.leftUnit : B) ^ n * ((↑pt.leftUnit⁻¹ : B) * pt.rightUnit) ^ n =
      (pt.rightUnit : B) ^ n := by
    rw [← mul_pow, ← mul_assoc, Units.mul_inv, one_mul]
  have h := congrArg (fun x : B ↦ (pt.leftUnit : B) ^ n * x) he
  simpa only [mul_add, mul_sub, ← mul_assoc, hunit, mul_zero] using h

end PointRestriction

section TwistedCech

universe u
variable {R : Type u} [CommRing R]

private def twistedDelta0 (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (n : ℕ) (b : ScalarCech0 F) : ScalarCech1 F := fun ia jb ↦
  (overlapScale F ia jb : overlapRing F ia jb) ^ n * resRight F hF ia jb (b jb) -
    resLeft F ia jb (b ia)

private theorem triple_scale_mul (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (ia jb kc : ChartIdx) :
    (tripleScale F ia jb kc : tripleOverlapRing F ia jb kc) *
      overlapToTripleMiddle F hF ia jb kc (overlapScale F jb kc) =
        overlapToTripleOuter F ia jb kc (overlapScale F ia kc) := by
  let u := Units.map (overlapToTripleMiddle F hF ia jb kc).toMonoidHom (overlapScale F jb kc)
  let v := tripleScale F ia jb kc
  let w := Units.map (overlapToTripleOuter F ia jb kc).toMonoidHom (overlapScale F ia kc)
  have h : u⁻¹ * v⁻¹ = w⁻¹ := Units.ext (triple_inverse_scale F hF ia jb kc)
  have h' := congrArg Inv.inv h
  simp only [mul_inv_rev, inv_inv] at h'
  exact congrArg (fun x : (tripleOverlapRing F ia jb kc)ˣ ↦
    (x : tripleOverlapRing F ia jb kc)) h'

private theorem twistedDelta0_cocycle (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (n : ℕ) (b : ScalarCech0 F) : IsTwistedCocycle F hF n (twistedDelta0 F hF n b) := by
  intro ia jb kc
  have hl := AlgHom.congr_fun (triple_resLeft_cocycle F ia jb kc) (b ia)
  have hm := AlgHom.congr_fun (triple_resMiddle_cocycle F hF ia jb kc) (b jb)
  have hr := AlgHom.congr_fun (triple_resRight_cocycle F hF ia jb kc) (b kc)
  simp only [AlgHom.comp_apply] at hl hm hr
  have hscale : (tripleScale F ia jb kc : tripleOverlapRing F ia jb kc) ^ n *
      overlapToTripleMiddle F hF ia jb kc (overlapScale F jb kc) ^ n =
        overlapToTripleOuter F ia jb kc (overlapScale F ia kc) ^ n := by
    rw [← mul_pow, triple_scale_mul F hF]
  have hs : overlapToTripleLeft F ia jb kc (overlapScale F ia jb) =
      (tripleScale F ia jb kc : tripleOverlapRing F ia jb kc) := rfl
  simp only [twistedDelta0, map_sub, map_mul, map_pow, hl, hm, hr, hs]
  calc
    _ = ((tripleScale F ia jb kc : tripleOverlapRing F ia jb kc) ^ n *
          overlapToTripleMiddle F hF ia jb kc (overlapScale F jb kc) ^ n -
        overlapToTripleOuter F ia jb kc (overlapScale F ia kc) ^ n) *
          overlapToTripleMiddle F hF ia jb kc (resRight F hF jb kc (b kc)) := by ring
    _ = 0 := by rw [hscale, sub_self, zero_mul]

private theorem IsTwistedCocycle.sub {F : MvPolynomial (Fin 6) R} {hF : F.IsHomogeneous 6}
    {n : ℕ} {c d : ScalarCech1 F} (hc : IsTwistedCocycle F hF n c)
    (hd : IsTwistedCocycle F hF n d) :
    IsTwistedCocycle F hF n (fun ia jb ↦ c ia jb - d ia jb) := by
  intro ia jb kc
  simp only [map_sub, mul_sub]
  linear_combination hc ia jb kc - hd ia jb kc

private theorem twistedCocycle_affine_primitives (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F) (n : ℕ)
    (c : ScalarCech1 F) (hc : IsTwistedCocycle F hF n c) :
    ∃ b : ScalarCech0 F, ∀ (a : Fin 6) (i j : AffineCoord a),
      c (affineChartIdx a i) (affineChartIdx a j) =
        twistedDelta0 F hF n b (affineChartIdx a i) (affineChartIdx a j) := by
  have hex (a : Fin 6) := affineJacobian_H1_vanish F hF hs a
    (fun i j ↦ c (affineChartIdx a i) (affineChartIdx a j))
    (fun i j k ↦ by
      simpa only [tripleScale, overlapScale_same, map_one, Units.val_one, one_pow, one_mul]
        using hc (affineChartIdx a i) (affineChartIdx a j) (affineChartIdx a k))
  choose b hb using hex
  refine ⟨fun ia ↦ b ia.1.2 ⟨ia.1.1, ia.2⟩, fun a i j ↦ ?_⟩
  simpa only [twistedDelta0, overlapScale_same, Units.val_one, one_pow, one_mul] using hb a i j

private theorem twistedCocycle_affine_reduction (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F) (n : ℕ)
    (c : ScalarCech1 F) (hc : IsTwistedCocycle F hF n c) :
    ∃ b : ScalarCech0 F, ∃ d : ScalarCech1 F,
      IsTwistedCocycle F hF n d ∧
      (∀ ia jb, c ia jb = d ia jb + twistedDelta0 F hF n b ia jb) ∧
      ∀ (a : Fin 6) (i j : AffineCoord a),
        d (affineChartIdx a i) (affineChartIdx a j) = 0 := by
  obtain ⟨b, hb⟩ := twistedCocycle_affine_primitives F hF hs n c hc
  refine ⟨b, fun ia jb ↦ c ia jb - twistedDelta0 F hF n b ia jb,
    hc.sub (twistedDelta0_cocycle F hF n b), fun ia jb ↦ ?_, fun a i j ↦ ?_⟩
  · exact (sub_add_cancel _ _).symm
  · exact sub_eq_zero.mpr (hb a i j)

end TwistedCech

section CoordinateDescent

universe u
variable {R B C : Type u} [CommRing R] [CommRing B] [CommRing C]
variable [Algebra R B] [Algebra R C]

private theorem point_partial_span_eq_top (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F) (z : Fin 6 → B)
    (hz : aeval z F = 0) (a : Fin 6) (v : Bˣ) (hv : z a = v) :
    Ideal.span (Set.range (fun i : AffineCoord a ↦ aeval z (pderiv i.1 F))) = ⊤ := by
  obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun (chartRing F a)).mp
    ((Ideal.eq_top_iff_one _).mp (chartJacobianIdeal_eq_top F hF hs a))
  let f := chartPointMap F hF z hz a v hv
  rw [Ideal.eq_top_iff_one]
  refine (Submodule.mem_span_range_iff_exists_fun B).mpr
    ⟨fun i ↦ f (u i) * (↑v⁻¹ : B) ^ 5, ?_⟩
  have h := congrArg f hu
  simp only [map_sum, smul_eq_mul, map_mul, map_one, f, chartPointMap_partial] at h
  simpa only [smul_eq_mul, mul_assoc] using h

private theorem product_cover_span_eq_top {I J : Type*} [Fintype I] [Fintype J]
    (s : I → B) (t : J → B) (hs : Ideal.span (Set.range s) = ⊤)
    (ht : Ideal.span (Set.range t) = ⊤) :
    Ideal.span (Set.range (fun ij : I × J ↦ s ij.1 * t ij.2)) = ⊤ := by
  obtain ⟨u, hu⟩ := principal_partition_of_unity s hs 1
  obtain ⟨v, hv⟩ := principal_partition_of_unity t ht 1
  simp only [pow_one] at hu hv
  rw [Ideal.eq_top_iff_one]
  refine (Submodule.mem_span_range_iff_exists_fun B).mpr ⟨fun ij ↦ u ij.1 * v ij.2, ?_⟩
  simp only [smul_eq_mul]
  calc
    _ = ∑ i, ∑ j, (u i * s i) * (v j * t j) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = (∑ i, u i * s i) * (∑ j, v j * t j) := by rw [Finset.sum_mul_sum]
    _ = 1 := by rw [hu, hv, one_mul]

set_option genInjectivity false in
set_option genSizeOfSpec false in
private structure CoordinatePairPoint (F : MvPolynomial (Fin 6) R) (a b : Fin 6)
    (B : Type u) [CommRing B] [Algebra R B] where
  coord : Fin 6 → B
  equation : aeval coord F = 0
  leftUnit : Bˣ
  rightUnit : Bˣ
  left_spec : coord a = leftUnit
  right_spec : coord b = rightUnit

namespace CoordinatePairPoint

variable {F : MvPolynomial (Fin 6) R} {a b : Fin 6}

private def derivativeValue (pt : CoordinatePairPoint F a b B) (i : Fin 6) : B :=
  aeval pt.coord (pderiv i F)

private def cover (pt : CoordinatePairPoint F a b B) (ij : AffineCoord a × AffineCoord b) : B :=
  pt.derivativeValue ij.1.1 * pt.derivativeValue ij.2.1

private theorem cover_span_eq_top (pt : CoordinatePairPoint F a b B)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F) :
    Ideal.span (Set.range pt.cover) = ⊤ := by
  exact product_cover_span_eq_top (B := B)
    (fun i : AffineCoord a ↦ pt.derivativeValue i.1)
    (fun j : AffineCoord b ↦ pt.derivativeValue j.1)
    (point_partial_span_eq_top F hF hs pt.coord pt.equation a pt.leftUnit pt.left_spec)
    (point_partial_span_eq_top F hF hs pt.coord pt.equation b pt.rightUnit pt.right_spec)

private def jacobianPair (pt : CoordinatePairPoint F a b B) (φ : B →ₐ[R] C)
    (i : AffineCoord a) (j : AffineCoord b)
    (hi : IsUnit (φ (pt.derivativeValue i.1))) (hj : IsUnit (φ (pt.derivativeValue j.1))) :
    PairPoint F (affineChartIdx a i) (affineChartIdx b j) C where
  coord := fun k ↦ φ (pt.coord k)
  equation := (MvPolynomial.comp_aeval_apply pt.coord φ F).symm.trans
    ((congrArg φ pt.equation).trans (map_zero φ))
  leftUnit := Units.map φ.toMonoidHom pt.leftUnit
  rightUnit := Units.map φ.toMonoidHom pt.rightUnit
  left_spec := congrArg φ pt.left_spec
  right_spec := congrArg φ pt.right_spec
  left_partial := by
    rw [← MvPolynomial.comp_aeval_apply]
    exact hi
  right_partial := by
    rw [← MvPolynomial.comp_aeval_apply]
    exact hj

private abbrev LocalizedRing (pt : CoordinatePairPoint F a b B) (ij : AffineCoord a × AffineCoord b) :=
  Localization.Away (pt.cover ij)

private def localizedPair (pt : CoordinatePairPoint F a b B) (ij : AffineCoord a × AffineCoord b) :
    PairPoint F (affineChartIdx a ij.1) (affineChartIdx b ij.2) (pt.LocalizedRing ij) :=
  pt.jacobianPair (IsScalarTower.toAlgHom R B (pt.LocalizedRing ij)) ij.1 ij.2
    (IsLocalization.Away.isUnit_of_dvd (pt.cover ij) (dvd_mul_right _ _))
    (IsLocalization.Away.isUnit_of_dvd (pt.cover ij) (dvd_mul_left _ _))

private def localizedCochain (pt : CoordinatePairPoint F a b B) (hF : F.IsHomogeneous 6)
    (n : ℕ) (c : ScalarCech1 F) (ij : AffineCoord a × AffineCoord b) : pt.LocalizedRing ij :=
  algebraMap B (pt.LocalizedRing ij) (pt.leftUnit : B) ^ n *
    (pt.localizedPair ij).overlapMap hF (c (affineChartIdx a ij.1) (affineChartIdx b ij.2))

end CoordinatePairPoint

private theorem point_overlapMap_comp {D : Type u} [CommRing D] [Algebra R D]
    {F : MvPolynomial (Fin 6) R} {ia jb : ChartIdx}
    (pt : PairPoint F ia jb B) (qt : PairPoint F ia jb D) (hF : F.IsHomogeneous 6)
    (φ : B →ₐ[R] D) (hcoord : ∀ k, φ (pt.coord k) = qt.coord k)
    (hunit : Units.map φ.toMonoidHom pt.leftUnit = qt.leftUnit) :
    φ.comp (pt.overlapMap hF) = qt.overlapMap hF := by
  apply overlap_hom_ext
  intro k
  change φ (pt.overlapMap hF (overlapCoord F ia jb k)) = _
  rw [PairPoint.overlapMap_coord, PairPoint.overlapMap_coord, map_mul, hcoord]
  have hu := congrArg (fun v : Dˣ ↦ (↑v⁻¹ : D)) hunit
  exact congrArg (· * qt.coord k) hu

namespace CoordinatePairPoint

variable {F : MvPolynomial (Fin 6) R} {a b : Fin 6}

private theorem localizedCochain_map [Algebra B C] [IsScalarTower R B C]
    (pt : CoordinatePairPoint F a b B) (hF : F.IsHomogeneous 6)
    (n : ℕ) (c : ScalarCech1 F) (ij : AffineCoord a × AffineCoord b)
    (ψ : pt.LocalizedRing ij →ₐ[B] C)
    (hi : IsUnit (algebraMap B C (pt.derivativeValue ij.1.1)))
    (hj : IsUnit (algebraMap B C (pt.derivativeValue ij.2.1))) :
    ψ (pt.localizedCochain hF n c ij) = algebraMap B C (pt.leftUnit : B) ^ n *
      (pt.jacobianPair (IsScalarTower.toAlgHom R B C) ij.1 ij.2 hi hj).overlapMap hF
        (c (affineChartIdx a ij.1) (affineChartIdx b ij.2)) := by
  let qt := pt.jacobianPair (IsScalarTower.toAlgHom R B C) ij.1 ij.2 hi hj
  have hm := point_overlapMap_comp (pt.localizedPair ij) qt hF (ψ.restrictScalars R)
    (fun k ↦ ψ.commutes (pt.coord k))
    (Units.ext (ψ.commutes (pt.leftUnit : B)))
  have he := AlgHom.congr_fun hm (c (affineChartIdx a ij.1) (affineChartIdx b ij.2))
  change ψ (_ ^ n * _) = _
  rw [map_mul, map_pow, ψ.commutes]
  exact congrArg (algebraMap B C (pt.leftUnit : B) ^ n * ·) he

private theorem reducedCocycle_glue (pt : CoordinatePairPoint F a b B)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F) (n : ℕ)
    (c : ScalarCech1 F) (hc : IsTwistedCocycle F hF n c)
    (hvan : ∀ (d : Fin 6) (i j : AffineCoord d),
      c (affineChartIdx d i) (affineChartIdx d j) = 0) :
    ∃! x : B, ∀ ij : AffineCoord a × AffineCoord b,
      algebraMap B (pt.LocalizedRing ij) x = pt.localizedCochain hF n c ij := by
  apply indexed_localization_glue pt.cover (pt.cover_span_eq_top hF hs)
  intro ij kl
  let D := Localization.Away (pt.cover ij * pt.cover kl)
  let φ := IsScalarTower.toAlgHom R B D
  have hij : IsUnit (φ (pt.cover ij)) :=
    IsLocalization.Away.isUnit_of_dvd (pt.cover ij * pt.cover kl) (dvd_mul_right _ _)
  have hkl : IsUnit (φ (pt.cover kl)) :=
    IsLocalization.Away.isUnit_of_dvd (pt.cover ij * pt.cover kl) (dvd_mul_left _ _)
  have hij' : IsUnit (φ (pt.derivativeValue ij.1.1) * φ (pt.derivativeValue ij.2.1)) := by
    simpa only [cover, map_mul] using hij
  have hkl' : IsUnit (φ (pt.derivativeValue kl.1.1) * φ (pt.derivativeValue kl.2.1)) := by
    simpa only [cover, map_mul] using hkl
  let hi := isUnit_of_mul_isUnit_left hij'
  let hj := isUnit_of_mul_isUnit_right hij'
  let hk := isUnit_of_mul_isUnit_left hkl'
  let hl := isUnit_of_mul_isUnit_right hkl'
  let L : pt.LocalizedRing ij →ₐ[B] D := {
    toRingHom := principalLeft pt.cover ij kl
    commutes' := principalMap_algebraMap _ _ _ }
  let T : pt.LocalizedRing kl →ₐ[B] D := {
    toRingHom := principalRight pt.cover ij kl
    commutes' := principalMap_algebraMap _ _ _ }
  change L (pt.localizedCochain hF n c ij) = T (pt.localizedCochain hF n c kl)
  rw [pt.localizedCochain_map hF n c ij L hi hj, pt.localizedCochain_map hF n c kl T hk hl]
  let aa : CoordinatePairPoint F a a B := {
    coord := pt.coord, equation := pt.equation
    leftUnit := pt.leftUnit, rightUnit := pt.leftUnit
    left_spec := pt.left_spec, right_spec := pt.left_spec }
  let p1 : TriplePoint F (affineChartIdx a ij.1) (affineChartIdx a kl.1)
      (affineChartIdx b ij.2) D := {
    toPairPoint := aa.jacobianPair φ ij.1 kl.1 hi hk
    thirdUnit := Units.map φ.toMonoidHom pt.rightUnit
    third_spec := congrArg φ pt.right_spec
    third_partial := (pt.jacobianPair φ ij.1 ij.2 hi hj).right_partial }
  let p2 : TriplePoint F (affineChartIdx a kl.1) (affineChartIdx b ij.2)
      (affineChartIdx b kl.2) D := {
    toPairPoint := pt.jacobianPair φ kl.1 ij.2 hk hj
    thirdUnit := Units.map φ.toMonoidHom pt.rightUnit
    third_spec := congrArg φ pt.right_spec
    third_partial := (pt.jacobianPair φ kl.1 kl.2 hk hl).right_partial }
  have he1 := twisted_cocycle_at_point F hF n c hc _ _ _ p1
  have he2 := twisted_cocycle_at_point F hF n c hc _ _ _ p2
  rw [hvan a ij.1 kl.1, map_zero, mul_zero, add_zero] at he1
  rw [hvan b ij.2 kl.2, map_zero, mul_zero, zero_sub] at he2
  change φ (pt.leftUnit : B) ^ n *
      (pt.jacobianPair φ kl.1 ij.2 hk hj).overlapMap hF
        (c (affineChartIdx a kl.1) (affineChartIdx b ij.2)) -
    φ (pt.leftUnit : B) ^ n *
      (pt.jacobianPair φ ij.1 ij.2 hi hj).overlapMap hF
        (c (affineChartIdx a ij.1) (affineChartIdx b ij.2)) = 0 at he1
  change -(φ (pt.leftUnit : B) ^ n *
      (pt.jacobianPair φ kl.1 kl.2 hk hl).overlapMap hF
        (c (affineChartIdx a kl.1) (affineChartIdx b kl.2))) +
    φ (pt.leftUnit : B) ^ n *
      (pt.jacobianPair φ kl.1 ij.2 hk hj).overlapMap hF
        (c (affineChartIdx a kl.1) (affineChartIdx b ij.2)) = 0 at he2
  simp only [φ, IsScalarTower.toAlgHom_apply] at he1 he2
  apply sub_eq_zero.mp
  linear_combination he2 - he1

/-- The descended element has the prescribed value at every point where the
selected pair of Jacobian derivatives is invertible. -/
private theorem reducedCocycle_glue_eval (pt : CoordinatePairPoint F a b B)
    (hF : F.IsHomogeneous 6) (n : ℕ) (c : ScalarCech1 F) (x : B)
    (hx : ∀ ij, algebraMap B (pt.LocalizedRing ij) x = pt.localizedCochain hF n c ij)
    (φ : B →ₐ[R] C) (i : AffineCoord a) (j : AffineCoord b)
    (hi : IsUnit (φ (pt.derivativeValue i.1)))
    (hj : IsUnit (φ (pt.derivativeValue j.1))) :
    φ x = φ (pt.leftUnit : B) ^ n *
      (pt.jacobianPair φ i j hi hj).overlapMap hF
        (c (affineChartIdx a i) (affineChartIdx b j)) := by
  have hu : IsUnit (φ (pt.cover (i, j))) := by
    simpa only [cover, map_mul] using hi.mul hj
  let ψ : pt.LocalizedRing (i, j) →ₐ[R] C :=
    IsLocalization.Away.liftAlgHom (pt.cover (i, j)) (f := φ) hu
  have hb (r : B) : ψ (algebraMap B (pt.LocalizedRing (i, j)) r) = φ r :=
    IsLocalization.Away.lift_eq _ hu r
  have hm := point_overlapMap_comp (pt.localizedPair (i, j))
    (pt.jacobianPair φ i j hi hj) hF ψ (fun k ↦ hb (pt.coord k))
      (Units.ext (hb (pt.leftUnit : B)))
  have he := congrArg ψ (hx (i, j))
  rw [hb] at he
  calc
    φ x = ψ (pt.localizedCochain hF n c (i, j)) := he
    _ = φ (pt.leftUnit : B) ^ n *
        ψ ((pt.localizedPair (i, j)).overlapMap hF
          (c (affineChartIdx a i) (affineChartIdx b j))) := by
      simp only [localizedCochain, map_mul, map_pow, hb]
    _ = _ := congrArg (φ (pt.leftUnit : B) ^ n * ·)
      (AlgHom.congr_fun hm (c (affineChartIdx a i) (affineChartIdx b j)))

end CoordinatePairPoint

/-- An ordinary coordinate-patch intersection, with the first coordinate normalized. -/
private abbrev CoordinateOverlapRing (F : MvPolynomial (Fin 6) R) (a b : Fin 6) :=
  Localization.Away (chartCoord F a b)

private def coordinateOverlapPoint (F : MvPolynomial (Fin 6) R) (a b : Fin 6) :
    CoordinatePairPoint F a b (CoordinateOverlapRing F a b) where
  coord k := algebraMap (chartRing F a) (CoordinateOverlapRing F a b) (chartCoord F a k)
  equation := by
    have h := MvPolynomial.comp_aeval_apply (chartCoord F a)
      (IsScalarTower.toAlgHom R (chartRing F a) (CoordinateOverlapRing F a b)) F
    simp only [IsScalarTower.toAlgHom_apply] at h
    rw [← h, chartCoord_eval, chart_equation, map_zero]
  leftUnit := 1
  rightUnit := (IsLocalization.Away.algebraMap_isUnit (chartCoord F a b)).unit
  left_spec := by rw [chartCoord_self, map_one]; rfl
  right_spec := (IsUnit.unit_spec _).symm

private def coordinateOverlapRestriction (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) :
    CoordinateOverlapRing F ia.1.2 jb.1.2 →ₐ[R] overlapRing F ia jb :=
  IsLocalization.Away.liftAlgHom (chartCoord F ia.1.2 jb.1.2)
    (f := overlapBase F ia jb) (overlap_units F ia jb).2.1

@[simp] private theorem coordinateOverlapRestriction_base (F : MvPolynomial (Fin 6) R)
    (ia jb : ChartIdx) (x : chartRing F ia.1.2) :
    coordinateOverlapRestriction F ia jb (algebraMap _ _ x) = overlapBase F ia jb x :=
  IsLocalization.Away.lift_eq _ (overlap_units F ia jb).2.1 x

/-- A reduced thirty-open cocycle is the restriction of a cochain on the six
coordinate-patch intersections. -/
private theorem reducedCocycle_coordinate_descent (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F) (n : ℕ)
    (c : ScalarCech1 F) (hc : IsTwistedCocycle F hF n c)
    (hvan : ∀ (a : Fin 6) (i j : AffineCoord a),
      c (affineChartIdx a i) (affineChartIdx a j) = 0) :
    ∃ q : ∀ a b, CoordinateOverlapRing F a b, ∀ ia jb,
      coordinateOverlapRestriction F ia jb (q ia.1.2 jb.1.2) = c ia jb := by
  choose q hq using fun a b ↦
    (coordinateOverlapPoint F a b).reducedCocycle_glue hF hs n c hc hvan
  refine ⟨q, fun ia jb ↦ ?_⟩
  let pt := coordinateOverlapPoint F ia.1.2 jb.1.2
  let φ := coordinateOverlapRestriction F ia jb
  let i : AffineCoord ia.1.2 := ⟨ia.1.1, ia.2⟩
  let j : AffineCoord jb.1.2 := ⟨jb.1.1, jb.2⟩
  have hcoord (k : Fin 6) : φ (pt.coord k) = overlapCoord F ia jb k :=
    coordinateOverlapRestriction_base F ia jb _
  have hd (k : Fin 6) : φ (pt.derivativeValue k) =
      aeval (overlapCoord F ia jb) (pderiv k F) := by
    rw [CoordinatePairPoint.derivativeValue, MvPolynomial.comp_aeval_apply]
    exact congrArg (fun z ↦ aeval z (pderiv k F)) (funext hcoord)
  have hi : IsUnit (φ (pt.derivativeValue i.1)) := by
    rw [hd, overlapCoord_eval]
    exact (overlap_units F ia jb).1
  have hj : IsUnit (φ (pt.derivativeValue j.1)) := by
    rw [hd, overlapCoord_eval]
    exact (overlap_units F ia jb).2.2
  have he := pt.reducedCocycle_glue_eval hF n c (q ia.1.2 jb.1.2)
    (hq ia.1.2 jb.1.2).1 φ i j hi hj
  have hm : (pt.jacobianPair φ i j hi hj).overlapMap hF =
      AlgHom.id R (overlapRing F ia jb) := by
    apply overlap_hom_ext
    intro k
    rw [PairPoint.overlapMap_coord]
    change φ (↑(1 : (CoordinateOverlapRing F ia.1.2 jb.1.2)ˣ)⁻¹) *
      φ (pt.coord k) = overlapCoord F ia jb k
    simp only [inv_one, Units.val_one, map_one, one_mul, hcoord]
  rw [hm] at he
  change φ (q ia.1.2 jb.1.2) = φ 1 ^ n * c ia jb at he
  simpa only [map_one, one_pow, one_mul] using he

/-- Every twisted scalar cocycle on the Jacobian refinement is cohomologous
to the restriction of a cochain on the six coordinate intersections. -/
private theorem twistedCocycle_coordinate_reduction (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F) (n : ℕ)
    (c : ScalarCech1 F) (hc : IsTwistedCocycle F hF n c) :
    ∃ b : ScalarCech0 F, ∃ q : ∀ a b, CoordinateOverlapRing F a b,
      IsTwistedCocycle F hF n
        (fun ia jb ↦ coordinateOverlapRestriction F ia jb (q ia.1.2 jb.1.2)) ∧
      ∀ ia jb, c ia jb = coordinateOverlapRestriction F ia jb (q ia.1.2 jb.1.2) +
        twistedDelta0 F hF n b ia jb := by
  obtain ⟨b, d, hd, hcd, hzero⟩ := twistedCocycle_affine_reduction F hF hs n c hc
  obtain ⟨q, hq⟩ := reducedCocycle_coordinate_descent F hF hs n d hd hzero
  refine ⟨b, q, ?_, fun ia jb ↦ ?_⟩
  · have he : (fun ia jb ↦ coordinateOverlapRestriction F ia jb (q ia.1.2 jb.1.2)) = d :=
      funext fun ia ↦ funext fun jb ↦ hq ia jb
    exact he.symm ▸ hd
  · exact (hcd ia jb).trans (congrArg (· + twistedDelta0 F hF n b ia jb) (hq ia jb).symm)

end CoordinateDescent

section LaurentRestriction

universe u
variable {R : Type u} [CommRing R]

private def regularLaurentInclusion (S T : Finset (Fin 6)) (hST : S ⊆ T) :
    regularLaurentRing R S →ₐ[R] regularLaurentRing R T where
  toFun f := ⟨f.1, fun e k hk he ↦ f.2 e k (fun h ↦ hk (hST h)) he⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

/-- Inverting one additional coordinate is enough to pass between regular
Laurent rings on nested coordinate opens. -/
private theorem regularLaurent_clear_coordinate (S : Finset (Fin 6)) (b : Fin 6)
    (f : regularLaurentRing R (insert b S)) :
    ∃ N : ℕ, LaurentRegular S
      ((polynomialToLaurent (X b : MvPolynomial (Fin 6) R)) ^ N * f.1) := by
  let N := laurentDenominatorShift f.1 b
  refine ⟨N, fun e k hk he ↦ ?_⟩
  rw [polynomialToLaurent_X, AddMonoidAlgebra.single_pow, one_pow,
    AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
  by_cases hkb : k = b
  · subst k
    by_contra h
    have hs : (- (N • Pi.single b (1 : ℤ)) + e) ∈ f.1.coeff.support :=
      Finsupp.mem_support_iff.mpr h
    have hb := Finset.le_sup (f := fun t : Fin 6 → ℤ ↦ (-t b).toNat) hs
    change (-((- (N • Pi.single b (1 : ℤ)) + e : Fin 6 → ℤ) b)).toNat ≤ N at hb
    have hv : (N • Pi.single b (1 : ℤ) : Fin 6 → ℤ) b = (N : ℤ) := by
      simp
    simp only [Pi.add_apply, Pi.neg_apply, hv] at hb
    omega
  · apply f.2 _ k (by simpa only [Finset.mem_insert, not_or] using And.intro hkb hk)
    simpa only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
      Pi.single_eq_of_ne hkb, smul_zero, neg_zero, zero_add] using he

private theorem regularLaurent_insert_isLocalization (S : Finset (Fin 6)) (b : Fin 6) :
    letI := (regularLaurentInclusion (R := R) S (insert b S) (Finset.subset_insert b S)).toAlgebra
    IsLocalization.Away (polynomialToRegularLaurent S (X b : MvPolynomial (Fin 6) R))
      (regularLaurentRing R (insert b S)) := by
  let := (regularLaurentInclusion (R := R) S (insert b S) (Finset.subset_insert b S)).toAlgebra
  apply IsLocalization.Away.mk
  · change IsUnit (polynomialToRegularLaurent (insert b S) (X b : MvPolynomial (Fin 6) R))
    rw [polynomialToRegularLaurent_X_unit _ b (Finset.mem_insert_self b S)]
    exact Units.isUnit _
  · intro f
    obtain ⟨N, hN⟩ := regularLaurent_clear_coordinate S b f
    refine ⟨N, ⟨_, hN⟩, ?_⟩
    apply Subtype.ext
    exact mul_comm _ _
  · intro f g h
    have he : f = g := Subtype.ext
      (congrArg (fun z : regularLaurentRing R (insert b S) ↦ z.1) h)
    exact ⟨0, congrArg (fun z ↦ _ ^ (0 : ℕ) * z) he⟩

/-- Extend evaluation after inverting one additional coordinate. -/
private def regularLaurent_insert_lift {B : Type u} [CommRing B] [Algebra R B]
    (S : Finset (Fin 6)) (b : Fin 6) (f : regularLaurentRing R S →ₐ[R] B)
    (hb : IsUnit (f (polynomialToRegularLaurent S (X b)))) :
    regularLaurentRing R (insert b S) →ₐ[R] B := by
  letI := (regularLaurentInclusion (R := R) S (insert b S) (Finset.subset_insert b S)).toAlgebra
  letI : IsScalarTower R (regularLaurentRing R S) (regularLaurentRing R (insert b S)) :=
    IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  letI := regularLaurent_insert_isLocalization (R := R) S b
  exact IsLocalization.Away.liftAlgHom (polynomialToRegularLaurent S (X b)) hb

private theorem regularLaurent_insert_lift_base {B : Type u} [CommRing B] [Algebra R B]
    (S : Finset (Fin 6)) (b : Fin 6) (f : regularLaurentRing R S →ₐ[R] B)
    (hb : IsUnit (f (polynomialToRegularLaurent S (X b)))) (x : regularLaurentRing R S) :
    regularLaurent_insert_lift S b f hb
      (regularLaurentInclusion S (insert b S) (Finset.subset_insert b S) x) = f x := by
  let := (regularLaurentInclusion (R := R) S (insert b S) (Finset.subset_insert b S)).toAlgebra
  let := regularLaurent_insert_isLocalization (R := R) S b
  exact IsLocalization.Away.lift_eq _ hb x

private theorem laurentHomogeneous_pow (d : ℤ) (f : LaurentRing R)
    (hf : LaurentHomogeneous d f) (N : ℕ) :
    LaurentHomogeneous ((N : ℤ) * d) (f ^ N) := by
  induction N with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, pow_zero]
    change LaurentHomogeneous 0 (AddMonoidAlgebra.single 0 (1 : R))
    exact laurentHomogeneous_single _ _ _ (by simp)
  | succ N hN =>
    simpa only [pow_succ, Nat.cast_succ, add_mul, one_mul] using
      laurentHomogeneous_mul _ _ hN hf

private theorem unit_fraction_homogenize {A : Type*} [CommRing A]
    (u v : Aˣ) (N n : ℕ) (z t : A)
    (h : z * ((↑u⁻¹ : A) * (v : A)) ^ N = t) :
    (u : A) ^ (n + N) * (↑v⁻¹ : A) ^ N * t = (u : A) ^ n * z := by
  rw [← h]
  calc
    _ = (u : A) ^ n * ((u : A) * (↑u⁻¹ : A)) ^ N *
        ((v : A) * (↑v⁻¹ : A)) ^ N * z := by rw [pow_add, mul_pow, mul_pow, mul_pow]; ring
    _ = _ := by rw [Units.mul_inv, Units.mul_inv, one_pow, mul_one, mul_one]

private theorem isHomogeneous_of_polynomialToLaurent (P : MvPolynomial (Fin 6) R) (n : ℕ)
    (hP : LaurentHomogeneous (n : ℤ) (polynomialToLaurent P)) : P.IsHomogeneous n := by
  intro e he
  change Finsupp.weight (fun _ : Fin 6 ↦ (1 : ℕ)) e = n
  rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum]
  have hd : (∑ k : Fin 6, (e k : ℤ)) = n := by
    by_contra hd
    have hz := hP (polynomialLaurentExponent e) hd
    have hc : (polynomialToLaurent P).coeff (polynomialLaurentExponent e) = P.coeff e :=
      Finsupp.mapDomain_apply_of_injective polynomialLaurentExponent_injective P.coeff e
    exact he (hc.symm.trans hz)
  exact_mod_cast hd

private theorem unit_pow_cancel {A : Type*} [CommRing A] (u : Aˣ)
    (N n : ℕ) (x : A) :
    (u : A) ^ n * (↑u⁻¹ : A) ^ (N + n) * ((u : A) ^ N * x) = x := by
  calc
    _ = ((u : A) * (↑u⁻¹ : A)) ^ n *
        ((u : A) * (↑u⁻¹ : A)) ^ N * x := by rw [pow_add, mul_pow, mul_pow]; ring
    _ = x := by rw [Units.mul_inv, one_pow, one_pow, one_mul, one_mul]

/-- A homogeneous Laurent section on a single coordinate open is recovered
from its dehomogenization, with precisely its original degree. -/
private theorem regularLaurent_homogeneous_reconstruct (a : Fin 6) (n : ℕ)
    (f : regularLaurentRing R {a}) (hf : LaurentHomogeneous n f.1) :
    polynomialToLaurent (X a ^ n : MvPolynomial (Fin 6) R) *
      affineLaurentLift a (regularLaurentDehomog a f) = f.1 := by
  obtain ⟨N, hN⟩ := regularLaurent_clear_coordinate ∅ a f
  obtain ⟨P, hP⟩ := laurentRegular_empty_range _ hN
  have hPh : P.IsHomogeneous (N + n) := by
    apply isHomogeneous_of_polynomialToLaurent
    rw [hP]
    have h := laurentHomogeneous_mul _ _
      (polynomialToLaurent_homogeneous (X a ^ N : MvPolynomial (Fin 6) R)
        (isHomogeneous_X_pow a N)) hf
    simpa only [map_pow, Nat.cast_add] using h
  have he : polynomialToRegularLaurent {a} P =
      polynomialToRegularLaurent {a} (X a ^ N) * f := by
    apply Subtype.ext
    change polynomialToLaurent P = polynomialToLaurent (X a ^ N) * f.1
    rw [map_pow]
    exact hP
  have hd := congrArg (regularLaurentDehomog a) he
  rw [regularLaurentDehomog_polynomialToRegularLaurent, map_mul,
    regularLaurentDehomog_polynomialToRegularLaurent, map_pow, dehomog_X_self,
    one_pow, one_mul] at hd
  rw [← hd, affineLaurentLift_dehomog a P hPh, hP, map_pow, polynomialToLaurent_X]
  change (laurentMonomialUnit R (Pi.single a 1) : LaurentRing R) ^ n *
    ((↑(laurentMonomialUnit R (Pi.single a 1))⁻¹ : LaurentRing R) ^ (N + n) *
      ((laurentMonomialUnit R (Pi.single a 1) : LaurentRing R) ^ N * f.1)) = f.1
  exact (mul_assoc _ _ _).symm.trans (unit_pow_cancel _ N n f.1)

private theorem laurentChartMap_coord (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (S : Finset (Fin 6)) (a : Fin 6) (ha : a ∈ S) (k : Fin 6) :
    laurentChartMap F hF S a ha (chartCoord F a k) =
      (↑(laurentHypersurfaceCoordinateUnit F S a ha)⁻¹ : laurentHypersurfaceRing F S) *
        laurentHypersurfaceCoord F S k := by
  rw [chartCoord, laurentChartMap_apply,
    affineRegularLaurentMap_dehomog S a ha _ (isHomogeneous_X R k), pow_one, map_mul]
  rfl

private theorem laurentChartMap_coordinate_isUnit (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (S : Finset (Fin 6)) (a b : Fin 6)
    (ha : a ∈ S) (hb : b ∈ S) :
    IsUnit (laurentChartMap F hF S a ha (chartCoord F a b)) := by
  rw [laurentChartMap_coord, laurentHypersurfaceCoord_unit F S b hb]
  exact ((laurentHypersurfaceCoordinateUnit F S a ha)⁻¹).isUnit.mul
    (laurentHypersurfaceCoordinateUnit F S b hb).isUnit

private def coordinateOverlapLaurentMap (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (S : Finset (Fin 6)) (a b : Fin 6) (ha : a ∈ S) (hb : b ∈ S) :
    CoordinateOverlapRing F a b →ₐ[R] laurentHypersurfaceRing F S := by
  let f : chartRing F a →ₐ[R] laurentHypersurfaceRing F S := laurentChartMap F hF S a ha
  have hu : IsUnit (f (chartCoord F a b)) := laurentChartMap_coordinate_isUnit F hF S a b ha hb
  exact IsLocalization.Away.liftAlgHom (A := R) (R := chartRing F a)
    (S := CoordinateOverlapRing F a b) (P := laurentHypersurfaceRing F S)
    (chartCoord F a b) (f := f) hu

private theorem coordinateOverlapLaurentMap_base (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (S : Finset (Fin 6)) (a b : Fin 6)
    (ha : a ∈ S) (hb : b ∈ S) (x : chartRing F a) :
    coordinateOverlapLaurentMap F hF S a b ha hb (algebraMap _ _ x) =
      laurentChartMap F hF S a ha x := by
  dsimp only [coordinateOverlapLaurentMap]
  rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  rfl

private def laurentCoordinatePoint (F : MvPolynomial (Fin 6) R)
    (S : Finset (Fin 6)) (a b : Fin 6) (ha : a ∈ S) (hb : b ∈ S) :
    CoordinatePairPoint F a b (laurentHypersurfaceRing F S) where
  coord := laurentHypersurfaceCoord F S
  equation := laurentHypersurface_equation F S
  leftUnit := laurentHypersurfaceCoordinateUnit F S a ha
  rightUnit := laurentHypersurfaceCoordinateUnit F S b hb
  left_spec := laurentHypersurfaceCoord_unit F S a ha
  right_spec := laurentHypersurfaceCoord_unit F S b hb

/-- Homogeneous Laurent restriction and evaluation on a Jacobian overlap form
a commuting square, including the change of normalized coordinate. -/
private theorem coordinateOverlapLaurentMap_point_square {B : Type u} [CommRing B] [Algebra R B]
    (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6) (S : Finset (Fin 6))
    (a b : Fin 6) (ha : a ∈ S) (hb : b ∈ S)
    (φ : laurentHypersurfaceRing F S →ₐ[R] B)
    (i : AffineCoord a) (j : AffineCoord b)
    (hi : IsUnit (φ (aeval (laurentHypersurfaceCoord F S) (pderiv i.1 F))))
    (hj : IsUnit (φ (aeval (laurentHypersurfaceCoord F S) (pderiv j.1 F)))) :
    φ.comp (coordinateOverlapLaurentMap F hF S a b ha hb) =
      (((laurentCoordinatePoint F S a b ha hb).jacobianPair φ i j hi hj).overlapMap hF).comp
        (coordinateOverlapRestriction F (affineChartIdx a i) (affineChartIdx b j)) := by
  apply IsLocalization.algHom_ext (Submonoid.powers (chartCoord F a b))
  apply AlgHom.ext
  intro x
  change φ (coordinateOverlapLaurentMap F hF S a b ha hb (algebraMap _ _ x)) =
    ((laurentCoordinatePoint F S a b ha hb).jacobianPair φ i j hi hj).overlapMap hF
      (coordinateOverlapRestriction F (affineChartIdx a i) (affineChartIdx b j)
        (algebraMap _ _ x))
  let pt := (laurentCoordinatePoint F S a b ha hb).jacobianPair φ i j hi hj
  have he := AlgHom.congr_fun (laurentChartMap_comp_eq_chartPointMap F hF S a ha φ
    pt.equation pt.left_spec) x
  exact (congrArg φ (coordinateOverlapLaurentMap_base F hF S a b ha hb x)).trans
    (he.trans ((pt.overlapMap_base hF x).symm.trans
      (congrArg (pt.overlapMap hF)
        (coordinateOverlapRestriction_base F (affineChartIdx a i) (affineChartIdx b j) x).symm)))

/-- A coordinate cochain whose pullback is closed on the Jacobian refinement
is a homogeneous Laurent cocycle on every triple coordinate intersection. -/
private theorem coordinateCocycle_laurent_closed (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F) (n : ℕ)
    (q : ∀ a b, CoordinateOverlapRing F a b)
    (hc : IsTwistedCocycle F hF n
      (fun ia jb ↦ coordinateOverlapRestriction F ia jb (q ia.1.2 jb.1.2)))
    (S : Finset (Fin 6)) (a b k : Fin 6) (ha : a ∈ S) (hb : b ∈ S) (hk : k ∈ S) :
    laurentHypersurfaceCoord F S b ^ n *
        coordinateOverlapLaurentMap F hF S b k hb hk (q b k) -
      laurentHypersurfaceCoord F S a ^ n *
        coordinateOverlapLaurentMap F hF S a k ha hk (q a k) +
      laurentHypersurfaceCoord F S a ^ n *
        coordinateOverlapLaurentMap F hF S a b ha hb (q a b) = 0 := by
  let B := laurentHypersurfaceRing F S
  let g (i : Fin 6) : B := aeval (laurentHypersurfaceCoord F S) (pderiv i F)
  let s (ijk : AffineCoord a × AffineCoord b × AffineCoord k) : B :=
    g ijk.1.1 * (g ijk.2.1.1 * g ijk.2.2.1)
  have hspan : Ideal.span (Set.range s) = ⊤ :=
    product_cover_span_eq_top (B := B) (fun i : AffineCoord a ↦ g i.1)
      (fun jl : AffineCoord b × AffineCoord k ↦ g jl.1.1 * g jl.2.1)
      (laurentHypersurface_partial_span_eq_top F hF hs S a ha)
      (product_cover_span_eq_top (B := B) (fun j : AffineCoord b ↦ g j.1)
        (fun l : AffineCoord k ↦ g l.1)
        (laurentHypersurface_partial_span_eq_top F hF hs S b hb)
        (laurentHypersurface_partial_span_eq_top F hF hs S k hk))
  apply Localization.algebraMap_injective_of_span_eq_top (Set.range s) hspan
  funext ⟨_, ⟨⟨i, j, l⟩, rfl⟩⟩
  let D := Localization.Away (s (i, j, l))
  let φ := IsScalarTower.toAlgHom R B D
  have hu := IsLocalization.Away.algebraMap_isUnit (S := D) (s (i, j, l))
  have hu' : IsUnit (φ (g i.1)) ∧ IsUnit (φ (g j.1)) ∧ IsUnit (φ (g l.1)) := by
    simpa only [φ, IsScalarTower.toAlgHom_apply, s, map_mul, IsUnit.mul_iff] using hu
  let pt : TriplePoint F (affineChartIdx a i) (affineChartIdx b j)
      (affineChartIdx k l) D := {
    toPairPoint := (laurentCoordinatePoint F S a b ha hb).jacobianPair φ i j hu'.1 hu'.2.1
    thirdUnit := Units.map φ.toMonoidHom (laurentHypersurfaceCoordinateUnit F S k hk)
    third_spec := congrArg φ (laurentHypersurfaceCoord_unit F S k hk)
    third_partial := ((laurentCoordinatePoint F S a k ha hk).jacobianPair
      φ i l hu'.1 hu'.2.2).right_partial }
  let c : ScalarCech1 F := fun ia jb ↦ coordinateOverlapRestriction F ia jb (q ia.1.2 jb.1.2)
  have he := twisted_cocycle_at_point F hF n c hc _ _ _ pt
  have hL := AlgHom.congr_fun
    (coordinateOverlapLaurentMap_point_square F hF S a b ha hb φ i j hu'.1 hu'.2.1) (q a b)
  have hO := AlgHom.congr_fun
    (coordinateOverlapLaurentMap_point_square F hF S a k ha hk φ i l hu'.1 hu'.2.2) (q a k)
  have hM := AlgHom.congr_fun
    (coordinateOverlapLaurentMap_point_square F hF S b k hb hk φ j l hu'.2.1 hu'.2.2) (q b k)
  change φ (coordinateOverlapLaurentMap F hF S a b ha hb (q a b)) =
    pt.toPairPoint.overlapMap hF (c (affineChartIdx a i) (affineChartIdx b j)) at hL
  change φ (coordinateOverlapLaurentMap F hF S a k ha hk (q a k)) =
    pt.outer.overlapMap hF (c (affineChartIdx a i) (affineChartIdx k l)) at hO
  change φ (coordinateOverlapLaurentMap F hF S b k hb hk (q b k)) =
    pt.middle.overlapMap hF (c (affineChartIdx b j) (affineChartIdx k l)) at hM
  change φ (_ - _ + _) = φ 0
  simp only [map_add, map_sub, map_mul, map_pow, map_zero, hL, hO, hM,
    laurentHypersurfaceCoord_unit F S a ha, laurentHypersurfaceCoord_unit F S b hb]
  exact he

/-- Every affine coordinate-intersection function has a regular homogeneous
Laurent lift of any prescribed nonnegative twist. -/
private theorem coordinateOverlap_homogeneous_lift (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (a b : Fin 6) (n : ℕ) (q : CoordinateOverlapRing F a b) :
    ∃ L : regularLaurentRing R {a, b}, LaurentHomogeneous n L.1 ∧
      ∀ (S : Finset (Fin 6)) (hab : {a, b} ⊆ S),
        laurentHypersurfaceMap F S (regularLaurentInclusion {a, b} S hab L) =
          laurentHypersurfaceCoord F S a ^ n * coordinateOverlapLaurentMap F hF S a b
            (hab (by simp)) (hab (by simp)) q := by
  let den := IsLocalization.Away.sec (chartCoord F a b) q
  let N := den.2
  obtain ⟨Q, hQ⟩ := Ideal.Quotient.mk_surjective den.1
  change chartMap F a Q = den.1 at hQ
  have hfrac := IsLocalization.Away.sec_spec (chartCoord F a b) q
  change q * algebraMap (chartRing F a) (CoordinateOverlapRing F a b)
    ((chartCoord F a b) ^ N) = algebraMap _ _ den.1 at hfrac
  rw [← hQ] at hfrac
  let V (S : Finset (Fin 6)) (ha : a ∈ S) (hb : b ∈ S) : regularLaurentRing R S :=
    polynomialToRegularLaurent S (X a ^ (n + N)) *
      (↑(regularLaurentCoordinateUnit R S b hb)⁻¹ : regularLaurentRing R S) ^ N *
        affineRegularLaurentMap S a ha Q
  let W : LaurentRing R := polynomialToLaurent (X a ^ (n + N)) *
    (↑(laurentMonomialUnit R (Pi.single b 1))⁻¹ : LaurentRing R) ^ N * affineLaurentLift a Q
  have hV (S : Finset (Fin 6)) (ha : a ∈ S) (hb : b ∈ S) : (V S ha hb).1 = W := by
    change polynomialToLaurent (X a ^ (n + N)) *
      (↑(laurentMonomialUnit R (Pi.single b 1))⁻¹ : LaurentRing R) ^ N *
        (affineRegularLaurentMap S a ha Q : LaurentRing R) = W
    rw [affineRegularLaurentMap_val]
  have hinv : LaurentHomogeneous (-1)
      (↑(laurentMonomialUnit R (Pi.single b 1))⁻¹ : LaurentRing R) := by
    apply laurentHomogeneous_single
    simp
  have hW : LaurentHomogeneous n W := by
    have h := laurentHomogeneous_mul _ _
      (laurentHomogeneous_mul _ _
        (polynomialToLaurent_homogeneous (X a ^ (n + N) : MvPolynomial (Fin 6) R)
          (isHomogeneous_X_pow a (n + N)))
        (laurentHomogeneous_pow (-1) _ hinv N)) (affineLaurentLift_homogeneous a Q)
    simpa only [Nat.cast_add, mul_neg_one, add_neg_cancel_right, add_zero] using h
  refine ⟨V {a, b} (by simp) (by simp), (hV _ _ _).symm ▸ hW, ?_⟩
  intro S hab
  let ha : a ∈ S := hab (by simp)
  let hb : b ∈ S := hab (by simp)
  have hinc : regularLaurentInclusion {a, b} S hab (V {a, b} (by simp) (by simp)) =
      V S ha hb := Subtype.ext ((hV _ _ _).trans (hV _ _ _).symm)
  rw [hinc]
  have he := congrArg (coordinateOverlapLaurentMap F hF S a b ha hb) hfrac
  simp only [map_mul, map_pow, coordinateOverlapLaurentMap_base,
    laurentChartMap_coord, laurentChartMap_apply] at he
  rw [laurentHypersurfaceCoord_unit F S b hb] at he
  dsimp only [V]
  simp only [map_mul, map_pow]
  change laurentHypersurfaceCoord F S a ^ (n + N) *
    (↑(laurentHypersurfaceCoordinateUnit F S b hb)⁻¹ : laurentHypersurfaceRing F S) ^ N *
      laurentHypersurfaceMap F S (affineRegularLaurentMap S a ha Q) = _
  rw [laurentHypersurfaceCoord_unit F S a ha]
  have hh := unit_fraction_homogenize (A := laurentHypersurfaceRing F S)
    (laurentHypersurfaceCoordinateUnit F S a ha)
    (laurentHypersurfaceCoordinateUnit F S b hb) N n
    (coordinateOverlapLaurentMap F hF S a b ha hb q)
    (laurentHypersurfaceMap F S (affineRegularLaurentMap S a ha Q)) he
  exact hh

private theorem homogeneousLaurent_kernel (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (d : ℤ) (S : Finset (Fin 6))
    (c : LaurentPiece R d) (hc : LaurentRegularOn S c)
    (hz : laurentHypersurfaceMap F S
      ⟨laurentPieceMap d c, (laurentRegular_piece_iff S d c).mpr hc⟩ = 0) :
    ∃ t : LaurentPiece R (d - 6), LaurentRegularOn S t ∧ c = laurentEquationMul F d t := by
  obtain ⟨T, hT⟩ := (laurentHypersurfaceMap_kernel F S _).mp hz
  have hv : laurentPieceMap d c = polynomialToLaurent F * T.1 := congrArg Subtype.val hT
  have he := congrArg (laurentComponent d) hv
  rw [laurentComponent_piece] at he
  have hm := laurentComponent_mul_right 6 (d - 6) (polynomialToLaurent F) T.1
    (polynomialToLaurent_homogeneous F hF)
  rw [show (6 : ℤ) + (d - 6) = d by omega] at hm
  exact ⟨laurentComponent (d - 6) T.1, laurentComponent_regular S _ T.1 T.2,
    he.trans hm⟩

/-- The descended scalar cocycle has a homogeneous Laurent primitive modulo
the hypersurface equation. -/
private theorem coordinateCocycle_laurent_primitive (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F) (n : ℕ)
    (q : ∀ a b, CoordinateOverlapRing F a b)
    (hc : IsTwistedCocycle F hF n
      (fun ia jb ↦ coordinateOverlapRestriction F ia jb (q ia.1.2 jb.1.2))) :
    ∃ f : ∀ a : Fin 6, regularLaurentRing R {a},
      (∀ a, LaurentHomogeneous n (f a).1) ∧
      ∀ (S : Finset (Fin 6)) (a b : Fin 6) (ha : a ∈ S) (hb : b ∈ S),
        laurentHypersurfaceCoord F S a ^ n *
            coordinateOverlapLaurentMap F hF S a b ha hb (q a b) =
          laurentHypersurfaceMap F S
            (regularLaurentInclusion {b} S (Finset.singleton_subset_iff.mpr hb) (f b) -
              regularLaurentInclusion {a} S (Finset.singleton_subset_iff.mpr ha) (f a)) := by
  choose L hLhom hLeval using fun a b ↦ coordinateOverlap_homogeneous_lift F hF a b n (q a b)
  let l (a b : Fin 6) : LaurentPiece R n := laurentComponent n (L a b).1
  have hlval (a b : Fin 6) : laurentPieceMap n (l a b) = (L a b).1 :=
    laurentPiece_component n _ (hLhom a b)
  have hlreg (a b : Fin 6) : LaurentRegularOn {a, b} (l a b) :=
    laurentComponent_regular {a, b} n (L a b).1 (L a b).2
  have hcycle (a b k : Fin 6) : ∃ t : LaurentPiece R ((n : ℤ) - 6),
      LaurentRegularOn {a, b, k} t ∧
        l b k - l a k + l a b = laurentEquationMul F n t := by
    have hreg : LaurentRegularOn {a, b, k} (l b k - l a k + l a b) := by
      intro e i hi hneg
      have hbk : i ∉ ({b, k} : Finset (Fin 6)) := by simp_all
      have hak : i ∉ ({a, k} : Finset (Fin 6)) := by simp_all
      have hab : i ∉ ({a, b} : Finset (Fin 6)) := by simp_all
      simp only [Finsupp.add_apply, Finsupp.sub_apply, hlreg b k e i hbk hneg,
        hlreg a k e i hak hneg, hlreg a b e i hab hneg, sub_zero, zero_add]
    apply homogeneousLaurent_kernel F hF n {a, b, k} _ hreg
    let W : regularLaurentRing R {a, b, k} :=
      regularLaurentInclusion {b, k} {a, b, k} (by simp) (L b k) -
        regularLaurentInclusion {a, k} {a, b, k} (by simp) (L a k) +
        regularLaurentInclusion {a, b} {a, b, k} (by simp) (L a b)
    have hW : (⟨laurentPieceMap n (l b k - l a k + l a b),
        (laurentRegular_piece_iff _ _ _).mpr hreg⟩ : regularLaurentRing R {a, b, k}) = W := by
      apply Subtype.ext
      change laurentPieceMap n (l b k - l a k + l a b) =
        (L b k).1 - (L a k).1 + (L a b).1
      rw [map_add, map_sub, hlval, hlval, hlval]
    rw [hW]
    dsimp only [W]
    rw [map_add, map_sub, hLeval b k, hLeval a k, hLeval a b]
    exact coordinateCocycle_laurent_closed F hF hs n q hc {a, b, k} a b k
      (by simp) (by simp) (by simp)
  obtain ⟨v, t, hv, ht, hδ⟩ := hypersurfaceLaurent_H1_vanish F hF hs n l hlreg hcycle
  let f (a : Fin 6) : regularLaurentRing R {a} :=
    ⟨laurentPieceMap n (v a), (laurentRegular_piece_iff {a} n (v a)).mpr (hv a)⟩
  refine ⟨f, fun a ↦ laurentHomogeneous_piece n (v a), ?_⟩
  intro S a b ha hb
  have hab : {a, b} ⊆ S := by simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨ha, hb⟩
  let T : regularLaurentRing R S := ⟨laurentPieceMap ((n : ℤ) - 6) (t a b), by
    apply (laurentRegular_piece_iff S _ _).mpr
    intro e k hk hneg
    exact ht a b e k (fun h ↦ hk (hab h)) hneg⟩
  have he : regularLaurentInclusion {a, b} S hab (L a b) =
      regularLaurentInclusion {b} S (Finset.singleton_subset_iff.mpr hb) (f b) -
        regularLaurentInclusion {a} S (Finset.singleton_subset_iff.mpr ha) (f a) +
          polynomialToRegularLaurent S F * T := by
    apply Subtype.ext
    change (L a b).1 = laurentPieceMap n (v b) - laurentPieceMap n (v a) +
      polynomialToLaurent F * laurentPieceMap ((n : ℤ) - 6) (t a b)
    have hh := congrArg (laurentPieceMap n) (hδ a b)
    simpa only [map_add, map_sub, hlval, laurentEquationMul_val F hF] using hh
  have hz : laurentHypersurfaceMap F S (polynomialToRegularLaurent S F) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  exact (hLeval a b S hab).symm.trans ((congrArg (laurentHypersurfaceMap F S) he).trans
    ((map_add (laurentHypersurfaceMap F S) _ _).trans
      ((congrArg (_ + ·) ((map_mul (laurentHypersurfaceMap F S) _ _).trans
        ((congrArg (· * _) hz).trans (zero_mul _)))).trans (add_zero _))))

private def regularLaurentOverlapBase (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) :
    regularLaurentRing R {ia.1.2} →ₐ[R] overlapRing F ia jb :=
  (overlapBase F ia jb).comp ((chartMap F ia.1.2).comp (regularLaurentDehomog ia.1.2))

private theorem regularLaurentOverlapBase_coordinate_isUnit (F : MvPolynomial (Fin 6) R)
    (ia jb : ChartIdx) :
    IsUnit (regularLaurentOverlapBase F ia jb (polynomialToRegularLaurent {ia.1.2} (X jb.1.2))) := by
  change IsUnit (overlapBase F ia jb
    (chartMap F ia.1.2 (regularLaurentDehomog ia.1.2 (polynomialToRegularLaurent {ia.1.2} (X jb.1.2)))))
  rw [regularLaurentDehomog_polynomialToRegularLaurent]
  exact (overlap_units F ia jb).2.1

private def regularLaurentOverlapEval (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) :
    regularLaurentRing R {jb.1.2, ia.1.2} →ₐ[R] overlapRing F ia jb :=
  regularLaurent_insert_lift (R := R) (B := overlapRing F ia jb)
    {ia.1.2} jb.1.2 (regularLaurentOverlapBase F ia jb)
    (regularLaurentOverlapBase_coordinate_isUnit F ia jb)

private theorem regularLaurentOverlapEval_polynomial (F P : MvPolynomial (Fin 6) R)
    (ia jb : ChartIdx) :
    regularLaurentOverlapEval F ia jb (polynomialToRegularLaurent {jb.1.2, ia.1.2} P) =
      aeval (overlapCoord F ia jb) P := by
  have h := regularLaurent_insert_lift_base (R := R) (B := overlapRing F ia jb)
    {ia.1.2} jb.1.2 (regularLaurentOverlapBase F ia jb)
    (regularLaurentOverlapBase_coordinate_isUnit F ia jb) (polynomialToRegularLaurent {ia.1.2} P)
  change regularLaurentOverlapEval F ia jb (polynomialToRegularLaurent {jb.1.2, ia.1.2} P) =
    overlapBase F ia jb (chartMap F ia.1.2
      (regularLaurentDehomog ia.1.2 (polynomialToRegularLaurent {ia.1.2} P))) at h
  rw [regularLaurentDehomog_polynomialToRegularLaurent] at h
  exact h.trans (overlapCoord_eval F P ia jb).symm

private theorem regularLaurentOverlapEval_left (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx)
    (f : regularLaurentRing R {ia.1.2}) :
    regularLaurentOverlapEval F ia jb
      (regularLaurentInclusion {ia.1.2} {jb.1.2, ia.1.2} (by simp) f) =
        resLeft F ia jb (etaleChartMap F ia (regularLaurentDehomog ia.1.2 f)) := by
  have h := regularLaurent_insert_lift_base (R := R) (B := overlapRing F ia jb)
    {ia.1.2} jb.1.2 (regularLaurentOverlapBase F ia jb)
    (regularLaurentOverlapBase_coordinate_isUnit F ia jb) f
  exact h.trans (resLeft_apply F ia jb (regularLaurentDehomog ia.1.2 f)).symm

private theorem regularLaurentOverlapEval_affine_left (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx)
    (Q : MvPolynomial (AffineCoord ia.1.2) R) :
    regularLaurentOverlapEval F ia jb
      (affineRegularLaurentMap {jb.1.2, ia.1.2} ia.1.2 (by simp) Q) =
        resLeft F ia jb (etaleChartMap F ia Q) := by
  have he : regularLaurentInclusion {ia.1.2} {jb.1.2, ia.1.2} (by simp)
      (affineRegularLaurentMap {ia.1.2} ia.1.2 (by simp) Q) =
      affineRegularLaurentMap {jb.1.2, ia.1.2} ia.1.2 (by simp) Q :=
    Subtype.ext ((affineRegularLaurentMap_val {ia.1.2} ia.1.2 (by simp) Q).trans
      (affineRegularLaurentMap_val {jb.1.2, ia.1.2} ia.1.2 (by simp) Q).symm)
  have h := regularLaurentOverlapEval_left F ia jb
    (affineRegularLaurentMap {ia.1.2} ia.1.2 (by simp) Q)
  rw [he, regularLaurentDehomog_affineRegularLaurentMap] at h
  exact h

private theorem regularLaurentOverlapEval_rightUnit (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) :
    Units.map (regularLaurentOverlapEval F ia jb).toMonoidHom
      (regularLaurentCoordinateUnit R {jb.1.2, ia.1.2} jb.1.2 (by simp)) =
        overlapScale F ia jb := by
  apply Units.ext
  have hc := regularLaurentOverlapEval_polynomial F (X jb.1.2) ia jb
  rw [aeval_X] at hc
  have h₁ := congrArg (regularLaurentOverlapEval F ia jb)
    (polynomialToRegularLaurent_X_unit {jb.1.2, ia.1.2} jb.1.2 (by simp)).symm
  have h₂ := (overlap_units F ia jb).2.1.unit_spec
  exact h₁.trans (hc.trans h₂.symm)

private theorem regularLaurentOverlapEval_affine_right (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (ia jb : ChartIdx)
    (Q : MvPolynomial (AffineCoord jb.1.2) R) :
    regularLaurentOverlapEval F ia jb
      (affineRegularLaurentMap {jb.1.2, ia.1.2} jb.1.2 (by simp) Q) =
        resRight F hF ia jb (etaleChartMap F jb Q) := by
  let φ := regularLaurentOverlapEval F ia jb
  have hz : (fun k ↦ φ (polynomialToRegularLaurent {jb.1.2, ia.1.2} (X k))) =
      overlapCoord F ia jb := by
    funext k
    exact (regularLaurentOverlapEval_polynomial F (X k) ia jb).trans (aeval_X (overlapCoord F ia jb) k)
  have he := normalizedEval_natural φ jb.1.2
    (fun k ↦ polynomialToRegularLaurent {jb.1.2, ia.1.2} (X k))
    (regularLaurentCoordinateUnit R {jb.1.2, ia.1.2} jb.1.2 (by simp))
  have hn := congrArg₂ (fun z u ↦ normalizedEval (R := R) jb.1.2 z u) hz
    (regularLaurentOverlapEval_rightUnit F ia jb)
  have hcomp := he.trans hn
  exact (AlgHom.congr_fun hcomp Q).trans (resRight_apply F hF ia jb Q).symm

private theorem regularLaurentOverlapEval_right (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (ia jb : ChartIdx) (n : ℕ)
    (f : regularLaurentRing R {jb.1.2}) (hf : LaurentHomogeneous n f.1) :
    regularLaurentOverlapEval F ia jb
      (regularLaurentInclusion {jb.1.2} {jb.1.2, ia.1.2} (by simp) f) =
        (overlapScale F ia jb : overlapRing F ia jb) ^ n *
          resRight F hF ia jb (etaleChartMap F jb (regularLaurentDehomog jb.1.2 f)) := by
  have he : regularLaurentInclusion {jb.1.2} {jb.1.2, ia.1.2} (by simp) f =
      polynomialToRegularLaurent {jb.1.2, ia.1.2} (X jb.1.2 ^ n) *
        affineRegularLaurentMap {jb.1.2, ia.1.2} jb.1.2 (by simp)
          (regularLaurentDehomog jb.1.2 f) := by
    apply Subtype.ext
    change f.1 = polynomialToLaurent (X jb.1.2 ^ n) *
      (affineRegularLaurentMap {jb.1.2, ia.1.2} jb.1.2 (by simp)
        (regularLaurentDehomog jb.1.2 f) : LaurentRing R)
    rw [affineRegularLaurentMap_val]
    exact (regularLaurent_homogeneous_reconstruct jb.1.2 n f hf).symm
  let φ := regularLaurentOverlapEval F ia jb
  have hp := regularLaurentOverlapEval_polynomial F (X jb.1.2 ^ n) ia jb
  have hpow := map_pow (aeval (overlapCoord F ia jb)) (X jb.1.2 : MvPolynomial (Fin 6) R) n
  have hx := (aeval_X (R := R) (overlapCoord F ia jb) jb.1.2).trans
    (overlap_units F ia jb).2.1.unit_spec.symm
  have hp' := hp.trans (hpow.trans (congrArg (fun x : overlapRing F ia jb ↦ x ^ n) hx))
  have ha := regularLaurentOverlapEval_affine_right F hF ia jb (regularLaurentDehomog jb.1.2 f)
  have hm := map_mul φ (polynomialToRegularLaurent {jb.1.2, ia.1.2} (X jb.1.2 ^ n))
    (affineRegularLaurentMap {jb.1.2, ia.1.2} jb.1.2 (by simp) (regularLaurentDehomog jb.1.2 f))
  exact (congrArg φ he).trans (hm.trans (congrArg₂ (fun x y : overlapRing F ia jb ↦ x * y) hp' ha))

private theorem regularLaurentOverlapEval_equation (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) :
    regularLaurentOverlapEval F ia jb
      (polynomialToRegularLaurent {jb.1.2, ia.1.2} F) = 0 := by
  have h₁ := regularLaurentOverlapEval_polynomial F F ia jb
  have h₂ := overlapCoord_eval F F ia jb
  have h₃ := congrArg (overlapBase F ia jb) (chart_equation F ia.1.2)
  exact h₁.trans (h₂.trans (h₃.trans (map_zero (overlapBase F ia jb))))

private def laurentHypersurfaceOverlapEval (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx) :
    laurentHypersurfaceRing F {jb.1.2, ia.1.2} →ₐ[R] overlapRing F ia jb := by
  let φ := regularLaurentOverlapEval F ia jb
  have hker : Ideal.span {polynomialToRegularLaurent {jb.1.2, ia.1.2} F} ≤
      RingHom.ker φ.toRingHom :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (regularLaurentOverlapEval_equation F ia jb))
  exact Ideal.Quotient.liftₐ _ φ (fun x hx ↦ hker hx)

private theorem laurentHypersurfaceOverlapEval_apply (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx)
    (f : regularLaurentRing R {jb.1.2, ia.1.2}) :
    laurentHypersurfaceOverlapEval F ia jb (laurentHypersurfaceMap F {jb.1.2, ia.1.2} f) =
      regularLaurentOverlapEval F ia jb f := rfl

private theorem laurentHypersurfaceOverlapEval_coord (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx)
    (k : Fin 6) :
    laurentHypersurfaceOverlapEval F ia jb (laurentHypersurfaceCoord F {jb.1.2, ia.1.2} k) =
      overlapCoord F ia jb k := by
  have h := regularLaurentOverlapEval_polynomial F (X k) ia jb
  exact h.trans (aeval_X (overlapCoord F ia jb) k)

private theorem laurentHypersurfaceOverlapEval_coordinate_square (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (ia jb : ChartIdx) :
    (laurentHypersurfaceOverlapEval F ia jb).comp
      (coordinateOverlapLaurentMap F hF {jb.1.2, ia.1.2} ia.1.2 jb.1.2 (by simp) (by simp)) =
        coordinateOverlapRestriction F ia jb := by
  apply IsLocalization.algHom_ext (Submonoid.powers (chartCoord F ia.1.2 jb.1.2))
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro k
  change laurentHypersurfaceOverlapEval F ia jb
    (coordinateOverlapLaurentMap F hF {jb.1.2, ia.1.2} ia.1.2 jb.1.2 (by simp) (by simp)
      (algebraMap _ _ (chartMap F ia.1.2 (X k)))) =
        coordinateOverlapRestriction F ia jb (algebraMap _ _ (chartMap F ia.1.2 (X k)))
  have h₀ := coordinateOverlapLaurentMap_base F hF {jb.1.2, ia.1.2} ia.1.2 jb.1.2
    (by simp) (by simp) (chartMap F ia.1.2 (X k))
  have h₁ := regularLaurentOverlapEval_affine_left F ia jb (X k)
  have h₂ := resLeft_apply F ia jb (X k)
  have h₃ := coordinateOverlapRestriction_base F ia jb (chartMap F ia.1.2 (X k))
  have hh : laurentHypersurfaceOverlapEval F ia jb
      (laurentChartMap F hF {jb.1.2, ia.1.2} ia.1.2 (by simp) (chartMap F ia.1.2 (X k))) =
        overlapBase F ia jb (chartMap F ia.1.2 (X k)) := h₁.trans h₂
  exact (congrArg (laurentHypersurfaceOverlapEval F ia jb) h₀).trans (hh.trans h₃.symm)

private theorem coordinateCocycle_isCoboundary (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F) (n : ℕ)
    (q : ∀ a b, CoordinateOverlapRing F a b)
    (hc : IsTwistedCocycle F hF n
      (fun ia jb ↦ coordinateOverlapRestriction F ia jb (q ia.1.2 jb.1.2))) :
    ∃ u : ScalarCech0 F, ∀ ia jb,
      coordinateOverlapRestriction F ia jb (q ia.1.2 jb.1.2) = twistedDelta0 F hF n u ia jb := by
  obtain ⟨f, hf, hprimitive⟩ := coordinateCocycle_laurent_primitive F hF hs n q hc
  let u : ScalarCech0 F := fun ia ↦ etaleChartMap F ia (regularLaurentDehomog ia.1.2 (f ia.1.2))
  refine ⟨u, fun ia jb ↦ ?_⟩
  let S : Finset (Fin 6) := {jb.1.2, ia.1.2}
  let E := laurentHypersurfaceOverlapEval F ia jb
  have he := congrArg E (hprimitive S ia.1.2 jb.1.2 (by simp [S]) (by simp [S]))
  have hx := laurentHypersurfaceOverlapEval_coord F ia jb ia.1.2
  have hza : overlapCoord F ia jb ia.1.2 = 1 := by
    change overlapBase F ia jb (chartCoord F ia.1.2 ia.1.2) = 1
    rw [chartCoord_self, map_one]
  have hpow := (map_pow E (laurentHypersurfaceCoord F S ia.1.2) n).trans
    ((congrArg (fun x : overlapRing F ia jb ↦ x ^ n) (hx.trans hza)).trans (one_pow n))
  have hq := AlgHom.congr_fun (laurentHypersurfaceOverlapEval_coordinate_square F hF ia jb)
    (q ia.1.2 jb.1.2)
  change E (coordinateOverlapLaurentMap F hF S ia.1.2 jb.1.2 (by simp [S]) (by simp [S])
    (q ia.1.2 jb.1.2)) = coordinateOverlapRestriction F ia jb (q ia.1.2 jb.1.2) at hq
  have hl := (map_mul E (laurentHypersurfaceCoord F S ia.1.2 ^ n)
    (coordinateOverlapLaurentMap F hF S ia.1.2 jb.1.2 (by simp [S]) (by simp [S])
      (q ia.1.2 jb.1.2))).trans
        ((congrArg₂ (fun x y : overlapRing F ia jb ↦ x * y) hpow hq).trans (one_mul _))
  let fa := regularLaurentInclusion {ia.1.2} S (by simp [S]) (f ia.1.2)
  let fb := regularLaurentInclusion {jb.1.2} S (by simp [S]) (f jb.1.2)
  have hrR := regularLaurentOverlapEval_right F hF ia jb n (f jb.1.2) (hf jb.1.2)
  have hrL := regularLaurentOverlapEval_left F ia jb (f ia.1.2)
  have hr : E (laurentHypersurfaceMap F S (fb - fa)) = twistedDelta0 F hF n u ia jb :=
    (laurentHypersurfaceOverlapEval_apply F ia jb (fb - fa)).trans
      ((map_sub (regularLaurentOverlapEval F ia jb) fb fa).trans
        (congrArg₂ (fun x y : overlapRing F ia jb ↦ x - y) hrR hrL))
  exact hl.symm.trans (he.trans hr)

/-- Čech `H¹(O_X(n))` vanishes on the actual thirty-open Jacobian cover, for
every nonnegative twist. No cover-comparison hypothesis is assumed. -/
private theorem twistedCocycle_H1_vanish (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F) (n : ℕ)
    (c : ScalarCech1 F) (hc : IsTwistedCocycle F hF n c) :
    ∃ u : ScalarCech0 F, ∀ ia jb, c ia jb = twistedDelta0 F hF n u ia jb := by
  obtain ⟨b, q, hq, he⟩ := twistedCocycle_coordinate_reduction F hF hs n c hc
  obtain ⟨u, hu⟩ := coordinateCocycle_isCoboundary F hF hs n q hq
  refine ⟨fun ia ↦ u ia + b ia, fun ia jb ↦ ?_⟩
  calc
    c ia jb = coordinateOverlapRestriction F ia jb (q ia.1.2 jb.1.2) +
        twistedDelta0 F hF n b ia jb := he ia jb
    _ = twistedDelta0 F hF n u ia jb + twistedDelta0 F hF n b ia jb :=
      congrArg (· + twistedDelta0 F hF n b ia jb) (hu ia jb)
    _ = twistedDelta0 F hF n (fun kc ↦ u kc + b kc) ia jb := by
      simp only [twistedDelta0, map_add, mul_add]
      ring

end LaurentRestriction

end ChartInstances

section EulerHomotopy

universe u
variable {R : Type u} [CommRing R]

/-- The homogeneous Koszul homotopy in exterior degree three divides by six. -/
private theorem homogeneous_trivector_euler_lift (h6 : IsUnit (6 : R))
    (T : Fin 6 → Fin 6 → Fin 6 → MvPolynomial (Fin 6) R)
    (hT : ∀ i j k, (T i j k).IsHomogeneous 3)
    (h12 : ∀ i j k, T i j k = -T j i k)
    (h23 : ∀ i j k, T i j k = -T i k j)
    (hcycle : ∀ i j k l,
      X i * T j k l - X j * T i k l + X k * T i j l - X l * T i j k = 0) :
    ∃ Q : Fin 6 → Fin 6 → MvPolynomial (Fin 6) R,
      (∀ i k, (Q i k).IsHomogeneous 2) ∧ (∀ i k, Q i k = -Q k i) ∧
      ∀ i k l, T i k l = X i * Q k l - X k * Q i l + X l * Q i k := by
  classical
  let S (i k : Fin 6) := ∑ j, pderiv j (T j i k)
  have hS (i k : Fin 6) : (S i k).IsHomogeneous 2 :=
    IsHomogeneous.sum Finset.univ _ 2 fun j _ ↦ (hT j i k).pderiv
  have hskew (i k : Fin 6) : S i k = -S k i := by
    dsimp only [S]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    exact (congrArg (pderiv j) (h23 j i k)).trans (map_neg _ _)
  have hanti (i k : Fin 6) : (∑ j, pderiv j (T i j k)) = -S i k := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    exact (congrArg (pderiv j) (h12 i j k)).trans (map_neg _ _)
  have hc (i k l : Fin 6) :
      X i * S k l - X k * S i l + X l * S i k = (6 : R) • T i k l := by
    have hd : ∑ j, pderiv j
        (X i * T j k l - X j * T i k l + X k * T i j l - X l * T i j k) = 0 :=
      Finset.sum_eq_zero fun j _ ↦
        (congrArg (pderiv j) (hcycle i j k l)).trans (map_zero _)
    simp only [map_add, map_sub, pderiv_mul, pderiv_X, Pi.single_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum,
      nsmul_eq_mul, Nat.cast_ofNat] at hd
    rw [(hT i k l).sum_X_mul_pderiv, hanti i l, hanti i k, h23 i l k] at hd
    simp only [nsmul_eq_mul, Nat.cast_ofNat] at hd
    change X i * S k l - X k * S i l + X l * S i k = _
    simp only [smul_eq_C_mul, map_ofNat]
    linear_combination hd
  refine ⟨fun i k ↦ (↑h6.unit⁻¹ : R) • S i k, fun i k ↦ ?_, fun i k ↦ ?_, fun i k l ↦ ?_⟩
  · simpa only [smul_eq_C_mul] using (hS i k).C_mul (↑h6.unit⁻¹ : R)
  · change (↑h6.unit⁻¹ : R) • S i k = -((↑h6.unit⁻¹ : R) • S k i)
    rw [hskew i k, smul_neg]
  · rw [mul_smul_comm, mul_smul_comm, mul_smul_comm, ← smul_sub, ← smul_add,
      hc, smul_smul, h6.val_inv_mul, one_smul]

end EulerHomotopy

section TripleCalabiYau

universe u
variable {R : Type u} [CommRing R]

private def tripleChartRestriction (F : MvPolynomial (Fin 6) R) (ia jb kc : ChartIdx) :
    etaleChartRing F ia →ₐ[R] tripleOverlapRing F ia jb kc :=
  (overlapToTripleLeft F ia jb kc).comp (resLeft F ia jb)

private theorem tripleChartRestriction_apply (F : MvPolynomial (Fin 6) R)
    (ia jb kc : ChartIdx) (P : MvPolynomial (AffineCoord ia.1.2) R) :
    tripleChartRestriction F ia jb kc (etaleChartMap F ia P) =
      tripleBase F ia jb kc (chartMap F ia.1.2 P) := by
  rw [tripleChartRestriction, AlgHom.comp_apply, resLeft_apply, overlapToTripleLeft_base]

private def tripleSmoothPresentation (F : MvPolynomial (Fin 6) R) (ia jb kc : ChartIdx) :
    Algebra.SubmersivePresentation R (tripleOverlapRing F ia jb kc)
      (Unit ⊕ AffineCoord ia.1.2) (Unit ⊕ Unit) where
  toPreSubmersivePresentation :=
    (Algebra.PreSubmersivePresentation.localizationAway (tripleOverlapRing F ia jb kc)
      (overlapDenominator F ia jb * overlapDenominator F ia kc)).comp (chartPrePresentation F ia)
  jacobian_isUnit := by
    rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
      chartPrePresentation_jacobian,
      Algebra.PreSubmersivePresentation.localizationAway_jacobian, Algebra.smul_def]
    have hi : IsUnit (tripleBase F ia jb kc (dehomogPart ia.1.2 ia.1.1 F)) := by
      have h := (triple_units F ia jb kc).1
      rw [map_mul] at h
      exact (IsUnit.mul_iff.mp h).1
    exact hi.mul
      (IsLocalization.Away.algebraMap_isUnit (overlapDenominator F ia jb * overlapDenominator F ia kc))

private theorem tripleIndependentVar_complement (F : MvPolynomial (Fin 6) R) (ia jb kc : ChartIdx) :
    IsCompl (Set.range (chartIndependentVar ia)) (Set.range (tripleSmoothPresentation F ia jb kc).map) :=
  chartIndependentVar_complement F ia

private def tripleKaehlerBasis (F : MvPolynomial (Fin 6) R) (ia jb kc : ChartIdx) :
    Module.Basis (EtaleCoord ia) (tripleOverlapRing F ia jb kc)
      (KaehlerDifferential R (tripleOverlapRing F ia jb kc)) :=
  (tripleSmoothPresentation F ia jb kc).basisKaehlerOfIsCompl
    (chartIndependentVar_injective ia) (tripleIndependentVar_complement F ia jb kc)

private theorem tripleKaehlerBasis_apply (F : MvPolynomial (Fin 6) R) (ia jb kc : ChartIdx)
    (k : EtaleCoord ia) :
    tripleKaehlerBasis F ia jb kc k = KaehlerDifferential.D R (tripleOverlapRing F ia jb kc)
      (tripleCoord F ia jb kc k.1) := by
  rw [tripleKaehlerBasis, Algebra.SubmersivePresentation.basisKaehlerOfIsCompl_apply]
  congr 1
  simp only [ne_eq, tripleCoord, chartCoord, dehomog, aeval_eq_bind₁, bind₁_X_right, k.2.1,
    ↓reduceDIte]
  rfl

private def tripleTopBasis (F : MvPolynomial (Fin 6) R) (ia jb kc : ChartIdx) :=
  (tripleKaehlerBasis F ia jb kc).exteriorPower 4

private def tripleVolume (F : MvPolynomial (Fin 6) R) (ia jb kc : ChartIdx) :
    HodgeComputer.CechDeRham.deRhamModule R (tripleOverlapRing F ia jb kc) 4 :=
  tripleTopBasis F ia jb kc (chartTopIndex ia)

private theorem tripleChart_kaehlerBasis (F : MvPolynomial (Fin 6) R) (ia jb kc : ChartIdx)
    (k : EtaleCoord ia) :
    HodgeComputer.CechDeRham.kaehlerMap (tripleChartRestriction F ia jb kc) (chartKaehlerBasis F ia k) =
      tripleKaehlerBasis F ia jb kc k := by
  rw [chartKaehlerBasis_apply, HodgeComputer.CechDeRham.kaehlerMap_D, tripleChartRestriction_apply,
    tripleKaehlerBasis_apply]
  congr 1
  simp only [ne_eq, tripleCoord, chartCoord, dehomog, aeval_eq_bind₁, bind₁_X_right, k.2.1,
    ↓reduceDIte]

private theorem tripleChart_chartVolume (F : MvPolynomial (Fin 6) R) (ia jb kc : ChartIdx) :
    HodgeComputer.CechDeRham.deRhamMap (tripleChartRestriction F ia jb kc) 4 (chartVolume F ia) =
      tripleVolume F ia jb kc := by
  apply Subtype.ext
  have hv : (tripleVolume F ia jb kc).1 =
      ExteriorAlgebra.ιMulti (tripleOverlapRing F ia jb kc) 4
        (fun k ↦ tripleKaehlerBasis F ia jb kc (orderedEtaleCoord ia k)) :=
    congrArg Subtype.val (exteriorPower.basis_apply (tripleOverlapRing F ia jb kc) 4
      (tripleKaehlerBasis F ia jb kc) (chartTopIndex ia))
  calc
    _ = HodgeComputer.CechDeRham.deRhamAlgMap (tripleChartRestriction F ia jb kc) (chartVolume F ia).1 :=
      HodgeComputer.CechDeRham.deRhamMap_coe _ _ _
    _ = HodgeComputer.CechDeRham.deRhamAlgMap (tripleChartRestriction F ia jb kc)
        (ExteriorAlgebra.ιMulti (etaleChartRing F ia) 4
          (fun k ↦ chartKaehlerBasis F ia (orderedEtaleCoord ia k))) :=
      congrArg (HodgeComputer.CechDeRham.deRhamAlgMap (tripleChartRestriction F ia jb kc)) (chartVolume_coe F ia)
    _ = ExteriorAlgebra.ιMulti (tripleOverlapRing F ia jb kc) 4
        (fun k ↦ HodgeComputer.CechDeRham.kaehlerMap (tripleChartRestriction F ia jb kc)
          (chartKaehlerBasis F ia (orderedEtaleCoord ia k))) :=
      exteriorMap_ιMulti (HodgeComputer.CechDeRham.kaehlerMap (tripleChartRestriction F ia jb kc))
        (HodgeComputer.CechDeRham.deRhamAlgMap (tripleChartRestriction F ia jb kc)).toRingHom
        (HodgeComputer.CechDeRham.deRhamAlgMap_ι (tripleChartRestriction F ia jb kc)) 4 _
    _ = ExteriorAlgebra.ιMulti (tripleOverlapRing F ia jb kc) 4
        (fun k ↦ tripleKaehlerBasis F ia jb kc (orderedEtaleCoord ia k)) :=
      congrArg (ExteriorAlgebra.ιMulti (tripleOverlapRing F ia jb kc) 4)
        (funext (fun k ↦ tripleChart_kaehlerBasis F ia jb kc (orderedEtaleCoord ia k)))
    _ = _ := hv.symm

private theorem scalar_unique_of_basis {A M I : Type*}
    [CommRing A] [AddCommGroup M] [Module A M] (b : Module.Basis I A M)
    (i : I) (hi : ∀ j : I, j = i) (v : M) : ∃! c : A, v = c • b i := by
  refine ⟨b.repr v i, ?_, ?_⟩
  · apply b.repr.injective
    ext j
    rw [hi j]
    simp
  · intro c hc
    have h := congrArg (fun w ↦ b.repr w i) hc.symm
    simpa using h

/-- On every actual triple overlap the restricted Calabi–Yau form is still a free generator. -/
private theorem omegaCYTriple_unique (F : MvPolynomial (Fin 6) R) (ia jb kc : ChartIdx)
    (ω : HodgeComputer.CechDeRham.deRhamModule R (tripleOverlapRing F ia jb kc) 4) :
    ∃! c : tripleOverlapRing F ia jb kc,
      ω = c • HodgeComputer.CechDeRham.deRhamMap (tripleChartRestriction F ia jb kc) 4 (omegaCYChart F ia) := by
  let u := Units.map (tripleChartRestriction F ia jb kc).toMonoidHom (chartResidueUnit F ia)
  let b := (tripleTopBasis F ia jb kc).unitsSMul (fun _ ↦ u)
  have hb : b (chartTopIndex ia) =
      HodgeComputer.CechDeRham.deRhamMap (tripleChartRestriction F ia jb kc) 4 (omegaCYChart F ia) := by
    calc
      b (chartTopIndex ia) = u • tripleVolume F ia jb kc :=
        Module.Basis.unitsSMul_apply (v := tripleTopBasis F ia jb kc) (w := fun _ ↦ u)
          (chartTopIndex ia)
      _ = (u : tripleOverlapRing F ia jb kc) • tripleVolume F ia jb kc := Units.smul_def _ _
      _ = tripleChartRestriction F ia jb kc (chartResidueUnit F ia : etaleChartRing F ia) •
          HodgeComputer.CechDeRham.deRhamMap (tripleChartRestriction F ia jb kc) 4 (chartVolume F ia) :=
        congrArg (fun ω : HodgeComputer.CechDeRham.deRhamModule R (tripleOverlapRing F ia jb kc) 4 ↦
          (u : tripleOverlapRing F ia jb kc) • ω) (tripleChart_chartVolume F ia jb kc).symm
      _ = HodgeComputer.CechDeRham.deRhamMap (tripleChartRestriction F ia jb kc) 4
          ((chartResidueUnit F ia : etaleChartRing F ia) • chartVolume F ia) :=
        (HodgeComputer.CechDeRham.deRhamMap_smul _ 4 _ _).symm
      _ = _ := congrArg (HodgeComputer.CechDeRham.deRhamMap (tripleChartRestriction F ia jb kc) 4)
        (omegaCYChart_eq_scalar F ia).symm
  simpa only [hb] using scalar_unique_of_basis b (chartTopIndex ia) (chartTopIndex_unique ia) ω

private def scalarEquivOfUnique {A M : Type u} [CommRing A]
    [AddCommGroup M] [Module A M] (ω : M)
    (hω : ∀ η : M, ∃! c : A, η = c • ω) : M ≃ₗ[A] A :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton A M ω) ⟨by
    intro x y hxy
    exact (hω (x • ω)).unique rfl hxy,
    fun η ↦ let ⟨c, hc, _⟩ := hω η; ⟨c, hc.symm⟩⟩).symm

/-- Scalar coefficients against the Calabi–Yau volume on triple overlaps. -/
private def tripleCYScalarEquiv (F : MvPolynomial (Fin 6) R) (ia jb kc : ChartIdx) :
    deRhamModule R (tripleOverlapRing F ia jb kc) 4 ≃ₗ[tripleOverlapRing F ia jb kc]
      tripleOverlapRing F ia jb kc :=
  scalarEquivOfUnique (deRhamMap (tripleChartRestriction F ia jb kc) 4 (omegaCYChart F ia))
    (omegaCYTriple_unique F ia jb kc)

private theorem tripleCYScalarEquiv_spec (F : MvPolynomial (Fin 6) R) (ia jb kc : ChartIdx)
    (ω : deRhamModule R (tripleOverlapRing F ia jb kc) 4) :
    ω = tripleCYScalarEquiv F ia jb kc ω •
      deRhamMap (tripleChartRestriction F ia jb kc) 4 (omegaCYChart F ia) :=
  ((tripleCYScalarEquiv F ia jb kc).symm_apply_apply ω).symm

private theorem tripleCYScalarEquiv_natural (F : MvPolynomial (Fin 6) R)
    (ia jb kc ab bc : ChartIdx)
    (f : overlapRing F ab bc →ₐ[R] tripleOverlapRing F ia jb kc)
    (hf : deRhamMap f 4 (deRhamMap (resLeft F ab bc) 4 (omegaCYChart F ab)) =
      deRhamMap (tripleChartRestriction F ia jb kc) 4 (omegaCYChart F ia))
    (ω : deRhamModule R (overlapRing F ab bc) 4) :
    tripleCYScalarEquiv F ia jb kc (deRhamMap f 4 ω) = f (overlapCYScalarEquiv F ab bc ω) := by
  apply (omegaCYTriple_unique F ia jb kc (deRhamMap f 4 ω)).unique
  · exact tripleCYScalarEquiv_spec F ia jb kc _
  · have h := (congrArg (deRhamMap f 4) (overlapCYScalarEquiv_spec F ab bc ω)).trans
      (deRhamMap_smul f 4 _ _)
    exact h.trans (congrArg (fun η : deRhamModule R (tripleOverlapRing F ia jb kc) 4 ↦
      f (overlapCYScalarEquiv F ab bc ω) • η) hf)

private theorem deRhamMap_comp_value {A B C : Type u}
    [CommRing A] [CommRing B] [CommRing C] [Algebra R A] [Algebra R B] [Algebra R C]
    (g : B →ₐ[R] C) (f : A →ₐ[R] B) (n : ℕ) (ω : deRhamModule R A n) :
    deRhamMap (g.comp f) n ω = deRhamMap g n (deRhamMap f n ω) :=
  LinearMap.congr_fun (deRhamMap_comp g f n) ω

private theorem triple_volume_left (F : MvPolynomial (Fin 6) R) (ia jb kc : ChartIdx) :
    deRhamMap (overlapToTripleLeft F ia jb kc) 4
        (deRhamMap (resLeft F ia jb) 4 (omegaCYChart F ia)) =
      deRhamMap (tripleChartRestriction F ia jb kc) 4 (omegaCYChart F ia) :=
  (deRhamMap_comp_value _ _ _ _).symm

private theorem triple_volume_outer (F : MvPolynomial (Fin 6) R) (ia jb kc : ChartIdx) :
    deRhamMap (overlapToTripleOuter F ia jb kc) 4
        (deRhamMap (resLeft F ia kc) 4 (omegaCYChart F ia)) =
      deRhamMap (tripleChartRestriction F ia jb kc) 4 (omegaCYChart F ia) := by
  have h := congrArg (fun f : etaleChartRing F ia →ₐ[R] tripleOverlapRing F ia jb kc ↦
    deRhamMap f 4 (omegaCYChart F ia)) (triple_resLeft_cocycle F ia jb kc)
  exact (deRhamMap_comp_value (overlapToTripleOuter F ia jb kc)
    (resLeft F ia kc) 4 (omegaCYChart F ia)).symm.trans h.symm

private theorem triple_volume_middle (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (ia jb kc : ChartIdx) :
    deRhamMap (overlapToTripleMiddle F hF ia jb kc) 4
        (deRhamMap (resLeft F jb kc) 4 (omegaCYChart F jb)) =
      deRhamMap (tripleChartRestriction F ia jb kc) 4 (omegaCYChart F ia) := by
  have hcomp := congrArg (fun f : etaleChartRing F jb →ₐ[R] tripleOverlapRing F ia jb kc ↦
    deRhamMap f 4 (omegaCYChart F jb)) (triple_resMiddle_cocycle F hF ia jb kc)
  have hvol := congrArg (deRhamMap (overlapToTripleLeft F ia jb kc) 4)
    (omegaCYChart_glue F hF ia jb)
  exact (deRhamMap_comp_value (overlapToTripleMiddle F hF ia jb kc)
    (resLeft F jb kc) 4 (omegaCYChart F jb)).symm.trans
    (hcomp.symm.trans ((deRhamMap_comp_value (overlapToTripleLeft F ia jb kc)
      (resRight F hF ia jb) 4 (omegaCYChart F jb)).trans
        (hvol.symm.trans (triple_volume_left F ia jb kc))))

private def coordinateOneForm {A : Type u} [CommRing A] [Algebra R A] (x : A) :
    deRhamModule R A 1 :=
  (exteriorPower.oneEquiv A (KaehlerDifferential R A)).symm
    (KaehlerDifferential.D R A x)

private theorem coordinateOneForm_mul {A : Type u} [CommRing A] [Algebra R A] (x y : A) :
    coordinateOneForm (R := R) (x * y) =
      x • coordinateOneForm (R := R) y + y • coordinateOneForm (R := R) x := by
  simp only [coordinateOneForm, Derivation.leibniz, map_add, map_smul]

private theorem coordinateOneForm_natural {A B : Type u} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : A) :
    deRhamMap f 1 (coordinateOneForm (R := R) x) = coordinateOneForm (R := R) (f x) := by
  apply Subtype.ext
  simp only [coordinateOneForm, deRhamMap_coe, exteriorPower.oneEquiv_symm_apply,
    exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.ιMulti_zero_apply, mul_one, deRhamAlgMap_ι, kaehlerMap_D]

private def projectiveOneForm {A : Type u} [CommRing A] [Algebra R A] (x y : A) :
    deRhamModule R A 1 :=
  x • coordinateOneForm (R := R) y - y • coordinateOneForm (R := R) x

private theorem projectiveOneForm_scale {A : Type u} [CommRing A] [Algebra R A] (t x y : A) :
    projectiveOneForm (R := R) (t * x) (t * y) =
      t ^ 2 • projectiveOneForm (R := R) x y := by
  simp only [projectiveOneForm, coordinateOneForm_mul]
  module

private theorem projectiveOneForm_natural {A B : Type u} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x y : A) :
    deRhamMap f 1 (projectiveOneForm (R := R) x y) =
      projectiveOneForm (R := R) (f x) (f y) := by
  simp only [projectiveOneForm, map_sub, deRhamMap_smul, coordinateOneForm_natural]

/-- Antisymmetric projective components of the tangent vector represented by a three-form. -/
private def overlapCYBivector (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx)
    (η : deRhamModule R (overlapRing F ia jb) 3) (i k : Fin 6) : overlapRing F ia jb :=
  overlapCYScalarEquiv F ia jb (deRhamWedge R (overlapRing F ia jb) 3 1 η
    (projectiveOneForm (R := R) (overlapCoord F ia jb i) (overlapCoord F ia jb k)))

private theorem linearEquiv_projective_pair {A M N : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (e : N ≃ₗ[A] A) (W : M →ₗ[A] N) (x y : A) (a b : M) :
    e (W (x • b - y • a)) = x * e (W b) - y * e (W a) := by
  rw [map_sub, map_sub, map_smul, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private theorem overlapCYBivector_eq (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx)
    (η : deRhamModule R (overlapRing F ia jb) 3) (i k : Fin 6) :
    overlapCYBivector F ia jb η i k =
      overlapCoord F ia jb i * overlapCYTangentEquiv F ia jb η (overlapCoord F ia jb k) -
      overlapCoord F ia jb k * overlapCYTangentEquiv F ia jb η (overlapCoord F ia jb i) :=
  (linearEquiv_projective_pair (overlapCYScalarEquiv F ia jb)
      (deRhamWedge R (overlapRing F ia jb) 3 1 η)
      (overlapCoord F ia jb i) (overlapCoord F ia jb k)
      (coordinateOneForm (R := R) (overlapCoord F ia jb i))
      (coordinateOneForm (R := R) (overlapCoord F ia jb k))).trans
    (congrArg₂ (fun p q ↦ overlapCoord F ia jb i * p - overlapCoord F ia jb k * q)
      (overlapCYTangentEquiv_apply F ia jb η (overlapCoord F ia jb k)).symm
      (overlapCYTangentEquiv_apply F ia jb η (overlapCoord F ia jb i)).symm)

private def tripleCYBivector (F : MvPolynomial (Fin 6) R) (ia jb kc : ChartIdx) (i k : Fin 6) :
    deRhamModule R (tripleOverlapRing F ia jb kc) 3 →ₗ[tripleOverlapRing F ia jb kc]
      tripleOverlapRing F ia jb kc :=
  (tripleCYScalarEquiv F ia jb kc).toLinearMap.comp
    ((deRhamWedge R (tripleOverlapRing F ia jb kc) 3 1).flip
      (projectiveOneForm (R := R) (tripleCoord F ia jb kc i) (tripleCoord F ia jb kc k)))

private theorem cyBivector_natural {A B : Type u} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B)
    (α : deRhamModule R A 4 →ₗ[A] A) (β : deRhamModule R B 4 →ₗ[B] B)
    (hf : ∀ ω, β (deRhamMap f 4 ω) = f (α ω))
    (u : Bˣ) (x y : A) (z w : B) (hx : f x = ↑u⁻¹ * z) (hy : f y = ↑u⁻¹ * w)
    (η : deRhamModule R A 3) :
    (u : B) ^ 2 * f (α (deRhamWedge R A 3 1 η (projectiveOneForm (R := R) x y))) =
      β (deRhamWedge R B 3 1 (deRhamMap f 3 η) (projectiveOneForm (R := R) z w)) := by
  have he := hf (deRhamWedge R A 3 1 η (projectiveOneForm (R := R) x y))
  rw [deRhamMap_wedge f 3 1, projectiveOneForm_natural, hx, hy,
    projectiveOneForm_scale, map_smul, map_smul] at he
  rw [← he]
  change (u : B) ^ 2 * ((↑u⁻¹ : B) ^ 2 * _) = _
  rw [← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]

private theorem overlapCYBivector_natural (F : MvPolynomial (Fin 6) R)
    (ia jb kc ab bc : ChartIdx)
    (f : overlapRing F ab bc →ₐ[R] tripleOverlapRing F ia jb kc)
    (hf : deRhamMap f 4 (deRhamMap (resLeft F ab bc) 4 (omegaCYChart F ab)) =
      deRhamMap (tripleChartRestriction F ia jb kc) 4 (omegaCYChart F ia))
    (u : (tripleOverlapRing F ia jb kc)ˣ)
    (hz : ∀ k, f (overlapCoord F ab bc k) = ↑u⁻¹ * tripleCoord F ia jb kc k)
    (η : deRhamModule R (overlapRing F ab bc) 3) (i k : Fin 6) :
    (u : tripleOverlapRing F ia jb kc) ^ 2 * f (overlapCYBivector F ab bc η i k) =
      tripleCYBivector F ia jb kc i k (deRhamMap f 3 η) := by
  exact cyBivector_natural f (overlapCYScalarEquiv F ab bc).toLinearMap
    (tripleCYScalarEquiv F ia jb kc).toLinearMap
    (tripleCYScalarEquiv_natural F ia jb kc ab bc f hf) u
    (overlapCoord F ab bc i) (overlapCoord F ab bc k)
    (tripleCoord F ia jb kc i) (tripleCoord F ia jb kc k) (hz i) (hz k) η

private theorem linearMap_three_term_relation {A M : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] (f : M →ₗ[A] A) (x y z : M)
    (a b c : A) (ha : a = f x) (hb : b = f y) (hc : c = f z)
    (h : x - y + z = 0) : a - b + c = 0 := by
  rw [ha, hb, hc, ← map_sub, ← map_add, h, map_zero]

attribute [local irreducible] tripleCYScalarEquiv tripleTopBasis tripleKaehlerBasis
  tripleSmoothPresentation tripleCYBivector

/-- Projective tangent components are twisted scalar cocycles of degree two. -/
private theorem overlapCYBivector_cocycle (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (c : Z1Omega3 R F hF) (i k : Fin 6) :
    IsTwistedCocycle F hF 2 (fun ia jb ↦ overlapCYBivector F ia jb (c.1 ia jb) i k) := by
  intro ia jb kc
  have hleft := overlapCYBivector_natural F ia jb kc ia jb
    (overlapToTripleLeft F ia jb kc) (triple_volume_left F ia jb kc) 1
    (fun t ↦ by simp only [overlapCoord, overlapToTripleLeft_base,
      tripleCoord, inv_one, Units.val_one, one_mul]) (c.1 ia jb) i k
  have houter := overlapCYBivector_natural F ia jb kc ia kc
    (overlapToTripleOuter F ia jb kc) (triple_volume_outer F ia jb kc) 1
    (fun t ↦ by simp only [overlapCoord, overlapToTripleOuter_base,
      tripleCoord, inv_one, Units.val_one, one_mul]) (c.1 ia kc) i k
  have hmiddle := overlapCYBivector_natural F ia jb kc jb kc
    (overlapToTripleMiddle F hF ia jb kc) (triple_volume_middle F hF ia jb kc)
    (tripleScale F ia jb kc) (triple_middle_coord F hF ia jb kc) (c.1 jb kc) i k
  simp only [Units.val_one, one_pow, one_mul] at hleft houter
  have hc0 : cechDelta1 R F hF 3 c.1 = 0 := c.2
  have hc : deRhamMap (overlapToTripleMiddle F hF ia jb kc) 3 (c.1 jb kc) -
      deRhamMap (overlapToTripleOuter F ia jb kc) 3 (c.1 ia kc) +
      deRhamMap (overlapToTripleLeft F ia jb kc) 3 (c.1 ia jb) = 0 :=
    congrFun (congrFun (congrFun hc0 ia) jb) kc
  exact linearMap_three_term_relation (tripleCYBivector F ia jb kc i k)
    _ _ _ _ _ _ hmiddle houter hleft hc

/-- Choose alternating scalar primitives for the projective tangent components. -/
private theorem overlapCYBivector_primitive (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F) (c : Z1Omega3 R F hF) :
    ∃ B : (ia : ChartIdx) → Fin 6 → Fin 6 → etaleChartRing F ia,
      (∀ ia i k, B ia i k = -B ia k i) ∧
      (∀ ia i, B ia i i = 0) ∧
      ∀ ia jb i k, overlapCYBivector F ia jb (c.1 ia jb) i k =
        (overlapScale F ia jb : overlapRing F ia jb) ^ 2 *
          resRight F hF ia jb (B jb i k) - resLeft F ia jb (B ia i k) := by
  classical
  choose v hv using fun i k ↦ twistedCocycle_H1_vanish F hF hs 2
    (fun ia jb ↦ overlapCYBivector F ia jb (c.1 ia jb) i k)
    (overlapCYBivector_cocycle F hF c i k)
  let B (ia : ChartIdx) (i k : Fin 6) : etaleChartRing F ia :=
    if i < k then v i k ia else if k < i then -v k i ia else 0
  have hskew (ia : ChartIdx) (i k : Fin 6) : B ia i k = -B ia k i := by
    rcases lt_trichotomy i k with h | rfl | h
    · simp only [B, h, not_lt_of_gt h, ite_true, ite_false, neg_neg]
    · simp only [B, lt_self_iff_false, ite_false, neg_zero]
    · simp only [B, h, not_lt_of_gt h, ite_true, ite_false]
  refine ⟨B, hskew, fun ia i ↦ by simp only [B, lt_self_iff_false, ite_false], ?_⟩
  intro ia jb i k
  rcases lt_trichotomy i k with h | rfl | h
  · simpa only [B, h, ite_true, twistedDelta0] using hv i k ia jb
  · simp only [B, lt_self_iff_false, ite_false, map_zero, mul_zero, sub_self,
      overlapCYBivector_eq]
  · simp only [B, h, not_lt_of_gt h, ite_true, ite_false, map_neg]
    have he := hv k i ia jb
    change overlapCYBivector F ia jb (c.1 ia jb) k i =
      (overlapScale F ia jb : overlapRing F ia jb) ^ 2 *
        resRight F hF ia jb (v k i jb) - resLeft F ia jb (v k i ia) at he
    rw [overlapCYBivector_eq] at he ⊢
    linear_combination -he

/-- Correct the alternating scalar primitives to satisfy the Euler Koszul relation. -/
private theorem overlapCYBivector_corrected_primitive (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F) (h6 : IsUnit (6 : R))
    (c : Z1Omega3 R F hF) :
    ∃ B : (ia : ChartIdx) → Fin 6 → Fin 6 → etaleChartRing F ia,
      (∀ ia i j k, etaleCoord F ia i * B ia j k - etaleCoord F ia j * B ia i k +
        etaleCoord F ia k * B ia i j = 0) ∧
      ∀ ia jb i k, overlapCYBivector F ia jb (c.1 ia jb) i k =
        (overlapScale F ia jb : overlapRing F ia jb) ^ 2 *
          resRight F hF ia jb (B jb i k) - resLeft F ia jb (B ia i k) := by
  obtain ⟨B, hskew, _, hB⟩ := overlapCYBivector_primitive F hF hs c
  let t (i j k : Fin 6) (ia : ChartIdx) :=
    etaleCoord F ia i * B ia j k - etaleCoord F ia j * B ia i k + etaleCoord F ia k * B ia i j
  have ht (i j k : Fin 6) (ia jb : ChartIdx) : resLeft F ia jb (t i j k ia) =
      (overlapScale F ia jb : overlapRing F ia jb) ^ 3 * resRight F hF ia jb (t i j k jb) := by
    have hb (a b : Fin 6) : resLeft F ia jb (B ia a b) =
        (overlapScale F ia jb : overlapRing F ia jb) ^ 2 * resRight F hF ia jb (B jb a b) -
          overlapCYBivector F ia jb (c.1 ia jb) a b := by
      exact eq_sub_iff_add_eq.mpr
        ((add_comm _ _).trans (eq_sub_iff_add_eq.mp (hB ia jb a b)))
    calc
      _ = (overlapScale F ia jb : overlapRing F ia jb) ^ 2 *
          (overlapCoord F ia jb i * resRight F hF ia jb (B jb j k) -
            overlapCoord F ia jb j * resRight F hF ia jb (B jb i k) +
            overlapCoord F ia jb k * resRight F hF ia jb (B jb i j)) := by
        simp only [t, map_add, map_sub, map_mul, resLeft_coord, hb, overlapCYBivector_eq]
        exact koszul_sub _ _ _ _ _ _ _ _ _ _
      _ = _ := by
        simp only [t, map_add, map_sub, map_mul, resRight_coord]
        exact koszul_scale _ _ _ _ _ _ _
  choose T hT hTeq using fun i j k ↦
    hypersurface_twisted_global_sections_polynomial F hF hs 3 (t i j k) (ht i j k)
  have hsadd (ia : ChartIdx) (i j : Fin 6) : B ia i j + B ia j i = 0 :=
    eq_neg_iff_add_eq_zero.mp (hskew ia i j)
  have h12 (i j k : Fin 6) : T i j k = -T j i k := by
    apply eq_neg_iff_add_eq_zero.mpr
    apply hypersurface_polynomial_eq_zero_of_degree_lt_six F _ hF hs
      ((hT i j k).add (hT j i k)) (by decide)
    intro ia
    rw [map_add, ← hTeq, ← hTeq]
    dsimp only [t]
    exact koszul_swap_first _ _ _ _ _ _ _ (hsadd ia i j)
  have h23 (i j k : Fin 6) : T i j k = -T i k j := by
    apply eq_neg_iff_add_eq_zero.mpr
    apply hypersurface_polynomial_eq_zero_of_degree_lt_six F _ hF hs
      ((hT i j k).add (hT i k j)) (by decide)
    intro ia
    rw [map_add, ← hTeq, ← hTeq]
    dsimp only [t]
    exact koszul_swap_last _ _ _ _ _ _ _ (hsadd ia j k)
  have hcycle (i j k l : Fin 6) :
      X i * T j k l - X j * T i k l + X k * T i j l - X l * T i j k = 0 := by
    apply hypersurface_polynomial_eq_zero_of_degree_lt_six F _ hF hs
      (((((isHomogeneous_X R i).mul (hT j k l)).sub
        ((isHomogeneous_X R j).mul (hT i k l))).add
        ((isHomogeneous_X R k).mul (hT i j l))).sub
        ((isHomogeneous_X R l).mul (hT i j k))) (by decide)
    intro ia
    simp only [map_add, map_sub, map_mul, aeval_X, ← hTeq]
    dsimp only [t]
    exact koszul_square _ _ _ _ _ _ _ _ _ _
  obtain ⟨Q, hQ, _, hTQ⟩ := homogeneous_trivector_euler_lift h6 T hT h12 h23 hcycle
  refine ⟨fun ia i k ↦ B ia i k - aeval (etaleCoord F ia) (Q i k), ?_, ?_⟩
  · intro ia i j k
    have he := congrArg (aeval (etaleCoord F ia)) (hTQ i j k)
    rw [← hTeq] at he
    simp only [map_add, map_sub, map_mul, aeval_X] at he
    dsimp only [t] at he
    exact koszul_correct _ _ _ _ _ _ _ _ _ he
  · intro ia jb i k
    have he := hB ia jb i k
    simp only [map_sub, resLeft_eval, resRight_eval F (Q i k) hF ia jb (hQ i k)]
    have hu : (overlapScale F ia jb : overlapRing F ia jb) ^ 2 *
        (↑(overlapScale F ia jb)⁻¹ : overlapRing F ia jb) ^ 2 = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    calc
      _ = (overlapScale F ia jb : overlapRing F ia jb) ^ 2 *
          resRight F hF ia jb (B jb i k) - resLeft F ia jb (B ia i k) := he
      _ = _ := correct_sub _ _ _ _ _ hu

end TripleCalabiYau

section GlobalNormalSequence

universe u
variable {R : Type u} [CommRing R]

/-- Equality of tangent derivations on the six coordinates detects equality of
three-forms on an actual overlap. -/
private theorem overlapCYTangentEquiv_ext (F : MvPolynomial (Fin 6) R) (ia jb : ChartIdx)
    {η ξ : deRhamModule R (overlapRing F ia jb) 3}
    (h : ∀ k, overlapCYTangentEquiv F ia jb η (overlapCoord F ia jb k) =
      overlapCYTangentEquiv F ia jb ξ (overlapCoord F ia jb k)) : η = ξ := by
  apply (overlapCYTangentEquiv F ia jb).injective
  apply (KaehlerDifferential.linearMapEquivDerivation R (overlapRing F ia jb)).symm.injective
  apply (overlapKaehlerBasis F ia jb).ext
  intro k
  change (overlapCYTangentEquiv F ia jb η).liftKaehlerDifferential _ =
    (overlapCYTangentEquiv F ia jb ξ).liftKaehlerDifferential _
  let D := overlapCYTangentEquiv F ia jb η
  let E := overlapCYTangentEquiv F ia jb ξ
  exact (congrArg D.liftKaehlerDifferential (overlapKaehlerBasis_apply F ia jb k)).trans
    ((D.liftKaehlerDifferential_comp_D _).trans
      ((h k.1).trans ((E.liftKaehlerDifferential_comp_D _).symm.trans
        (congrArg E.liftKaehlerDifferential (overlapKaehlerBasis_apply F ia jb k)).symm)))

private theorem derivation_coordinate_rescale {A : Type u} [CommRing A] [Algebra R A]
    (D : Derivation R A A) (s : Aˣ) (x : A) :
    D x = (s : A) * (D ((↑s⁻¹ : A) * x) - x * D (↑s⁻¹ : A)) := by
  rw [D.leibniz, smul_eq_mul, smul_eq_mul, add_sub_cancel_right, ← mul_assoc,
    Units.mul_inv, one_mul]

/-- The right tangent restriction includes the Euler correction from changing
the normalized coordinate. -/
private theorem chartCYTangentEquiv_resRight_coord (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (ia jb : ChartIdx)
    (η : deRhamModule R (etaleChartRing F jb) 3) (k : Fin 6) :
    overlapCYTangentEquiv F ia jb (deRhamMap (resRight F hF ia jb) 3 η)
        (overlapCoord F ia jb k) =
      (overlapScale F ia jb : overlapRing F ia jb) *
        (resRight F hF ia jb (chartCYTangentEquiv F jb η (etaleCoord F jb k)) -
          overlapCoord F ia jb k * resRight F hF ia jb
            (chartCYTangentEquiv F jb η (etaleCoord F jb ia.1.2))) := by
  let D := overlapCYTangentEquiv F ia jb (deRhamMap (resRight F hF ia jb) 3 η)
  let s := overlapScale F ia jb
  let z := overlapCoord F ia jb
  have hD (l : Fin 6) : D ((↑s⁻¹ : overlapRing F ia jb) * z l) =
      resRight F hF ia jb (chartCYTangentEquiv F jb η (etaleCoord F jb l)) := by
    simpa only [resRight_coord] using chartCYTangentEquiv_resRight F hF ia jb η
      (etaleCoord F jb l)
  have hDa : D (↑s⁻¹ : overlapRing F ia jb) =
      resRight F hF ia jb (chartCYTangentEquiv F jb η (etaleCoord F jb ia.1.2)) := by
    have ha : z ia.1.2 = 1 := by
      rw [show z ia.1.2 = resLeft F ia jb (etaleCoord F ia ia.1.2) from
        (resLeft_coord F ia jb ia.1.2).symm, etaleCoord_normalized, map_one]
    simpa only [ha, mul_one] using hD ia.1.2
  exact (derivation_coordinate_rescale D s (z k)).trans
    (congrArg₂ (fun x y ↦ (s : overlapRing F ia jb) * (x - z k * y)) (hD k) hDa)

/-- Every overlap derivation annihilates the hypersurface equation. -/
private theorem overlap_derivation_gradient_zero (F : MvPolynomial (Fin 6) R)
    (ia jb : ChartIdx) (D : Derivation R (overlapRing F ia jb) (overlapRing F ia jb)) :
    ∑ k, aeval (overlapCoord F ia jb) (pderiv k F) *
      D (overlapCoord F ia jb k) = 0 := by
  have hg : ∑ k, aeval (overlapCoord F ia jb) (pderiv k F) •
      KaehlerDifferential.D R (overlapRing F ia jb) (overlapCoord F ia jb k) = 0 :=
    (coordinateDifferentialMap_apply _ _).symm.trans (overlap_gradient_differential F ia jb)
  have h := congrArg D.liftKaehlerDifferential hg
  simpa only [map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D,
    smul_eq_mul, map_zero] using h

/-- A projective tangent primitive of a three-form cochain, with the sign used
by the Griffiths normal lifts. -/
private def IsProjectiveTangentPrimitive (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (c : Cech1 R F 3)
    (w : (ia : ChartIdx) → chartProjectiveTangent F ia) : Prop :=
  ∀ ia jb k, overlapCYTangentEquiv F ia jb (c ia jb) (overlapCoord F ia jb k) =
    resLeft F ia jb ((w ia).1 k) -
      (overlapScale F ia jb : overlapRing F ia jb) *
        (resRight F hF ia jb ((w jb).1 k) -
          overlapCoord F ia jb k * resRight F hF ia jb ((w jb).1 ia.1.2))

private theorem normalized_bivector_primitive {A B C : Type u}
    [CommRing A] [CommRing B] [CommRing C] [Algebra R A] [Algebra R B] [Algebra R C]
    (L : A →ₐ[R] C) (T : B →ₐ[R] C) (s : Cˣ)
    (z v : Fin 6 → C) (y : Fin 6 → B) (a b : Fin 6)
    (U : Fin 6 → Fin 6 → A) (V : Fin 6 → Fin 6 → B)
    (ha : z a = 1) (hv : v a = 0)
    (hy : ∀ k, T (y k) = ↑s⁻¹ * z k)
    (hV : ∀ i k, V i k = y i * V b k - y k * V b i)
    (h : ∀ i k, z i * v k - z k * v i = (s : C) ^ 2 * T (V i k) - L (U i k))
    (k : Fin 6) :
    v k = L (-U a k) - (s : C) * (T (-V b k) - z k * T (-V b a)) := by
  have he := h a k
  rw [ha, hv, one_mul, mul_zero, sub_zero, hV a k, map_sub, map_mul, map_mul,
    hy a, hy k, ha, mul_one] at he
  have hu : (s : C) ^ 2 * (↑s⁻¹ : C) = s := by
    rw [pow_two, mul_assoc, Units.mul_inv, mul_one]
  rw [map_neg, map_neg, map_neg, he]
  calc
    _ = (s : C) ^ 2 * (↑s⁻¹ : C) * (T (V b k) - z k * T (V b a)) - L (U a k) := by ring
    _ = _ := by rw [hu]; ring

/-- Every actual three-form cocycle has a primitive in the restricted projective tangent bundle. -/
private theorem exists_projectiveTangentPrimitive (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F) (h6 : IsUnit (6 : R))
    (c : Z1Omega3 R F hF) :
    ∃ w : (ia : ChartIdx) → chartProjectiveTangent F ia,
      IsProjectiveTangentPrimitive F hF c.1 w := by
  obtain ⟨B, hcycle, hB⟩ := overlapCYBivector_corrected_primitive F hF hs h6 c
  have hdiag (ia : ChartIdx) : B ia ia.1.2 ia.1.2 = 0 := by
    simpa only [etaleCoord_normalized, one_mul, sub_self, zero_add] using
      hcycle ia ia.1.2 ia.1.2 ia.1.2
  have heuler (ia : ChartIdx) (i k : Fin 6) :
      B ia i k = etaleCoord F ia i * B ia ia.1.2 k -
        etaleCoord F ia k * B ia ia.1.2 i := by
    have h := hcycle ia ia.1.2 i k
    rw [etaleCoord_normalized, one_mul] at h
    linear_combination h
  let w (ia : ChartIdx) : chartProjectiveTangent F ia :=
    ⟨fun k ↦ -B ia ia.1.2 k, by change -B ia ia.1.2 ia.1.2 = 0; rw [hdiag, neg_zero]⟩
  refine ⟨w, fun ia jb k ↦ ?_⟩
  have ha : overlapCoord F ia jb ia.1.2 = 1 := by
    simp only [overlapCoord, chartCoord_self, map_one]
  let D := overlapCYTangentEquiv F ia jb (c.1 ia jb)
  have hv : D (overlapCoord F ia jb ia.1.2) = 0 :=
    (congrArg D ha).trans D.map_one_eq_zero
  exact normalized_bivector_primitive (resLeft F ia jb) (resRight F hF ia jb)
    (overlapScale F ia jb) (overlapCoord F ia jb) (fun t ↦ D (overlapCoord F ia jb t))
    (etaleCoord F jb) ia.1.2 jb.1.2 (B ia) (B jb) ha hv
    (resRight_coord F hF ia jb) (heuler jb)
    (fun i t ↦ (overlapCYBivector_eq F ia jb (c.1 ia jb) i t).symm.trans (hB ia jb i t)) k

/-- The normal components of a projective tangent primitive glue as a section
of the degree-six normal bundle. -/
private theorem projectiveTangentPrimitive_normal_glue (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (c : Cech1 R F 3)
    (w : (ia : ChartIdx) → chartProjectiveTangent F ia)
    (hw : IsProjectiveTangentPrimitive F hF c w) (ia jb : ChartIdx) :
    resLeft F ia jb (chartNormalMap F ia (w ia)) =
      (overlapScale F ia jb : overlapRing F ia jb) ^ 6 *
        resRight F hF ia jb (chartNormalMap F jb (w jb)) := by
  let s := overlapScale F ia jb
  let z := overlapCoord F ia jb
  let g (k : Fin 6) := aeval z (pderiv k F)
  let L := resLeft F ia jb
  let T := resRight F hF ia jb
  have hgrad (k : Fin 6) : (s : overlapRing F ia jb) ^ 5 *
      T (aeval (etaleCoord F jb) (pderiv k F)) = g k := by
    rw [resRight_eval F _ hF ia jb hF.pderiv]
    change (s : overlapRing F ia jb) ^ 5 *
      ((↑s⁻¹ : overlapRing F ia jb) ^ 5 * g k) = g k
    rw [← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  have hr : (∑ k, g k * ((s : overlapRing F ia jb) *
      (T ((w jb).1 k) - z k * T ((w jb).1 ia.1.2)))) =
      (s : overlapRing F ia jb) ^ 6 * T (chartNormalMap F jb (w jb)) := by
    have he := overlap_gradient_euler F hF ia jb
    change (∑ k, z k * g k) = 0 at he
    calc
      _ = (s : overlapRing F ia jb) * (∑ k, g k * T ((w jb).1 k)) -
          ((s : overlapRing F ia jb) * T ((w jb).1 ia.1.2)) * ∑ k, z k * g k := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = (s : overlapRing F ia jb) * ∑ k, g k * T ((w jb).1 k) := by
        rw [he, mul_zero, sub_zero]
      _ = (s : overlapRing F ia jb) ^ 6 * T (chartNormalMap F jb (w jb)) := by
        change _ = (s : overlapRing F ia jb) ^ 6 *
          T (∑ k, aeval (etaleCoord F jb) (pderiv k F) * (w jb).1 k)
        simp only [map_sum, map_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [← hgrad k]
        ring
  have hl : (∑ k, g k * L ((w ia).1 k)) = L (chartNormalMap F ia (w ia)) := by
    change _ = L (∑ k, aeval (etaleCoord F ia) (pderiv k F) * (w ia).1 k)
    simp only [map_sum, map_mul, L, resLeft_eval, g, z]
  have hz := overlap_derivation_gradient_zero F ia jb (overlapCYTangentEquiv F ia jb (c ia jb))
  have he : (∑ k, g k * overlapCYTangentEquiv F ia jb (c ia jb) (z k)) =
      ∑ k, g k * (L ((w ia).1 k) - (s : overlapRing F ia jb) *
        (T ((w jb).1 k) - z k * T ((w jb).1 ia.1.2))) :=
    Finset.sum_congr rfl (fun k _ ↦ congrArg (g k * ·) (hw ia jb k))
  exact sub_eq_zero.mp (((congrArg₂ (· - ·) hl hr).symm.trans
    (Finset.sum_sub_distrib (fun k ↦ g k * L ((w ia).1 k))
      (fun k ↦ g k * ((s : overlapRing F ia jb) *
        (T ((w jb).1 k) - z k * T ((w jb).1 ia.1.2))))).symm).trans
    ((Finset.sum_congr rfl fun k _ ↦ (mul_sub (g k) _ _).symm).trans (he.symm.trans hz)))

/-- The difference between a chosen normal lift and any other lift of the same
normal section is represented by a three-form. -/
private theorem normalLift_difference_threeForm (F P : MvPolynomial (Fin 6) R) (ia : ChartIdx)
    (w : chartProjectiveTangent F ia)
    (hw : chartNormalMap F ia w = aeval (etaleCoord F ia) P) :
    ∃ η : deRhamModule R (etaleChartRing F ia) 3, ∀ k,
      chartCYTangentEquiv F ia η (etaleCoord F ia k) = normalLift F P ia k - w.1 k := by
  let v : chartProjectiveTangent F ia := ⟨fun k ↦ normalLift F P ia k - w.1 k, by
    change normalLift F P ia ia.1.2 - w.1 ia.1.2 = 0
    rw [normalLift_normalized, show w.1 ia.1.2 = 0 from w.2, sub_self]⟩
  have hv : v ∈ LinearMap.ker (chartNormalMap F ia) := by
    change (∑ k, aeval (etaleCoord F ia) (pderiv k F) *
      (normalLift F P ia k - w.1 k)) = 0
    rw [Finset.sum_congr rfl (fun k _ ↦ mul_sub _ _ _), Finset.sum_sub_distrib,
      normalLift_normal]
    exact sub_eq_zero.mpr hw.symm
  rw [chartCYNormal_exact] at hv
  obtain ⟨η, hη⟩ := hv
  refine ⟨η, fun k ↦ ?_⟩
  exact congrArg (fun v : chartProjectiveTangent F ia ↦ v.1 k) hη

/-- The global normal-sequence diagram chase on the actual thirty-open cover.
A projective tangent primitive produces a homogeneous sextic numerator for the
original cohomology class. -/
private theorem gammaH1_eq_of_projectiveTangentPrimitive (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F)
    (c : Cech1 R F 3) (hc : cechDelta1 R F hF 3 c = 0)
    (w : (ia : ChartIdx) → chartProjectiveTangent F ia)
    (hw : IsProjectiveTangentPrimitive F hF c w) :
    ∃ P : MvPolynomial (Fin 6) R, ∃ hP : P.IsHomogeneous 6,
      mkH1Omega3 (F := F) (hF := hF) c hc = gammaH1 F hF P hP := by
  obtain ⟨P, hP, he⟩ := hypersurface_twisted_global_sections_polynomial F hF hs 6
    (fun ia ↦ chartNormalMap F ia (w ia))
    (projectiveTangentPrimitive_normal_glue F hF c w hw)
  choose η hη using fun ia ↦ normalLift_difference_threeForm F P ia (w ia) (he ia)
  refine ⟨P, hP, (mkH1Omega3_eq_iff (F := F) (hF := hF) c (gamma F P) hc
    (by funext ia jb kc; exact gamma_cech_closed F P hF hP ia jb kc)).mpr ⟨η, ?_⟩⟩
  funext ia jb
  apply overlapCYTangentEquiv_ext F ia jb
  intro k
  have hl := (congrArg
    (overlapCYTangentEquiv F ia jb (deRhamMap (resLeft F ia jb) 3 (η ia)))
    (resLeft_coord F ia jb k).symm).trans
      (chartCYTangentEquiv_resLeft F ia jb (η ia) (etaleCoord F ia k))
  let f (x : deRhamModule R (overlapRing F ia jb) 3) :=
    overlapCYTangentEquiv F ia jb x (overlapCoord F ia jb k)
  let L := resLeft F ia jb
  let T := resRight F hF ia jb
  let s : overlapRing F ia jb := overlapScale F ia jb
  let z := overlapCoord F ia jb k
  have hsub (x y : deRhamModule R (overlapRing F ia jb) 3) :
      f (x - y) = f x - f y :=
    congrArg (fun D : Derivation R (overlapRing F ia jb) (overlapRing F ia jb) ↦
      D (overlapCoord F ia jb k)) ((overlapCYTangentEquiv F ia jb).map_sub x y)
  have hl' : f (deRhamMap L 3 (η ia)) = L (normalLift F P ia k - (w ia).1 k) :=
    hl.trans (congrArg L (hη ia k))
  have hr' : f (deRhamMap T 3 (η jb)) =
      s * (T (normalLift F P jb k - (w jb).1 k) -
        z * T (normalLift F P jb ia.1.2 - (w jb).1 ia.1.2)) := by
    simpa only [hη] using chartCYTangentEquiv_resRight_coord F hF ia jb (η jb) k
  change f (deRhamMap T 3 (η jb) - deRhamMap L 3 (η ia)) = f (c ia jb - gamma F P ia jb)
  calc
    _ = f (deRhamMap T 3 (η jb)) - f (deRhamMap L 3 (η ia)) := hsub _ _
    _ = s * (T (normalLift F P jb k - (w jb).1 k) -
          z * T (normalLift F P jb ia.1.2 - (w jb).1 ia.1.2)) -
        L (normalLift F P ia k - (w ia).1 k) := congrArg₂ (· - ·) hr' hl'
    _ = (L ((w ia).1 k) - s * (T ((w jb).1 k) - z * T ((w jb).1 ia.1.2))) -
        (L (normalLift F P ia k) - s *
          (T (normalLift F P jb k) - z * T (normalLift F P jb ia.1.2))) := by
      simp only [map_sub]
      exact normal_difference _ _ _ _ _ _ _ _
    _ = f (c ia jb) - f (gamma F P ia jb) :=
      congrArg₂ (· - ·) (hw ia jb k).symm (gamma_tangent_normal_lifts F P hF hP ia jb k).symm
    _ = _ := (hsub _ _).symm

/-- Every actual first cohomology class of three-forms has a homogeneous sextic numerator. -/
theorem gammaH1_surjective (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F) (h6 : IsUnit (6 : R))
    (z : H1Omega3 R F hF) :
    ∃ P : MvPolynomial (Fin 6) R, ∃ hP : P.IsHomogeneous 6,
      z = gammaH1 F hF P hP := by
  obtain ⟨c, rfl⟩ := (Submodule.Quotient.mk_surjective (p := B1Omega3 R F hF)) z
  obtain ⟨w, hw⟩ := exists_projectiveTangentPrimitive F hF hs h6 c
  exact gammaH1_eq_of_projectiveTangentPrimitive F hF hs c.1 c.2 w hw

end GlobalNormalSequence

section CharacterAction

universe u
variable {R : Type u} [CommRing R]

private theorem pairImage_homogeneous (g : PairSym) (x y : MvPolynomial (Fin 6) R)
    {n : ℕ} (hx : x.IsHomogeneous n) (hy : y.IsHomogeneous n) (k : Fin 2) :
    (pairImage g x y k).IsHomogeneous n := by
  have hnx := hx.neg
  have hny := hy.neg
  revert k
  rcases g with ⟨_ | _ | _ | _ | i, hi⟩ | ⟨_ | _ | _ | _ | i, hi⟩ <;>
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
    first | exact hx | exact hy | exact hnx | exact hny

private theorem coordinateImage_homogeneous (g : H) (k : Fin 6) :
    (coordinateImage R g k).IsHomogeneous 1 := by
  have hp (s : PairSym) (i j : Fin 6) (k : Fin 2) :=
    pairImage_homogeneous s (X i : MvPolynomial (Fin 6) R) (X j)
      (isHomogeneous_X R i) (isHomogeneous_X R j) k
  fin_cases k
  · exact hp g.1.1.1 0 3 0
  · exact hp g.1.1.2 1 4 0
  · change ((((thirdSign g.2 : ℤ) : MvPolynomial (Fin 6) R) * X 2)).IsHomogeneous 1
    simpa only [map_intCast] using (isHomogeneous_X R 2).C_mul ((thirdSign g.2 : ℤ) : R)
  · exact hp g.1.1.1 0 3 1
  · exact hp g.1.1.2 1 4 1
  · change ((((thirdSign g.2 : ℤ) : MvPolynomial (Fin 6) R) *
      ((pairParity g.1.1.1 : ℤ) : MvPolynomial (Fin 6) R) * X 5)).IsHomogeneous 1
    simpa only [map_mul, map_intCast] using (isHomogeneous_X R 5).C_mul
      (((thirdSign g.2 : ℤ) : R) * ((pairParity g.1.1.1 : ℤ) : R))

private theorem polynomialAction_homogeneous (g : H) {P : MvPolynomial (Fin 6) R}
    {n : ℕ} (hP : P.IsHomogeneous n) : (polynomialAction R g P).IsHomogeneous n := by
  change (aeval (coordinateImage R g) P).IsHomogeneous n
  simpa only [one_mul] using hP.aeval (coordinateImage R g) (coordinateImage_homogeneous g)

/-- The Griffiths map on the module of all homogeneous sextic polynomials. -/
private def homogeneousGammaH1 (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6) :
    homogeneousSubmodule (Fin 6) R 6 →ₗ[R] H1Omega3 R F hF where
  toFun P := gammaH1 F hF P.1 P.2
  map_add' P Q := gammaH1_add F hF P.1 Q.1 P.2 Q.2
  map_smul' r P := gammaH1_smul F hF r P.1 P.2

private theorem homogeneousGammaH1_surjective (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F) (h6 : IsUnit (6 : R)) :
    Function.Surjective (homogeneousGammaH1 F hF) := by
  intro z
  obtain ⟨P, hP, hz⟩ := gammaH1_surjective F hF hs h6 z
  exact ⟨⟨P, hP⟩, hz.symm⟩

private def conjugateDerivation {A : Type u} [CommRing A] [Algebra R A]
    (e : A ≃ₐ[R] A) (D : Derivation R A A) : Derivation R A A where
  toLinearMap := e.toLinearMap.comp (D.toLinearMap.comp e.symm.toLinearMap)
  map_one_eq_zero' := by
    change e (D (e.symm 1)) = 0
    rw [map_one, D.map_one_eq_zero, map_zero]
  leibniz' a b := by
    change e (D (e.symm (a * b))) = a * e (D (e.symm b)) + b * e (D (e.symm a))
    rw [map_mul, D.leibniz, map_add]
    simp only [smul_eq_mul, map_mul, e.apply_symm_apply]

private theorem derivation_mem_jacobian (F : MvPolynomial (Fin 6) R)
    (D : Derivation R (MvPolynomial (Fin 6) R) (MvPolynomial (Fin 6) R)) :
    D F ∈ jacobianIdeal F := by
  classical
  have h := congrArg D.liftKaehlerDifferential
    ((KaehlerDifferential.mvPolynomialBasis R (Fin 6)).sum_repr
      (KaehlerDifferential.D R (MvPolynomial (Fin 6) R) F))
  simp only [map_sum, map_smul, KaehlerDifferential.mvPolynomialBasis_repr_apply,
    KaehlerDifferential.mvPolynomialBasis_apply,
    Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul] at h
  rw [← h]
  exact Ideal.sum_mem _ fun k _ ↦ Ideal.mul_mem_right (D (X k)) (jacobianIdeal F)
    (Ideal.subset_span ⟨k, rfl⟩)

private theorem polynomialEquiv_mem_jacobian (F P : MvPolynomial (Fin 6) R)
    (e : MvPolynomial (Fin 6) R ≃ₐ[R] MvPolynomial (Fin 6) R)
    (hF : e F = F) (hP : P ∈ jacobianIdeal F) : e P ∈ jacobianIdeal F := by
  have hinv : e.symm F = F := by
    apply e.injective
    rw [e.apply_symm_apply, hF]
  have hle : jacobianIdeal F ≤ Ideal.comap e.toRingHom (jacobianIdeal F) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨k, rfl⟩
    have h := derivation_mem_jacobian F (conjugateDerivation e (pderiv k))
    change e (pderiv k (e.symm F)) ∈ jacobianIdeal F at h
    rw [hinv] at h
    exact h
  exact hle hP

private def homogeneousPolynomialAction (g : H) :
    homogeneousSubmodule (Fin 6) R 6 →ₗ[R] homogeneousSubmodule (Fin 6) R 6 where
  toFun P := ⟨polynomialAction R g P.1, polynomialAction_homogeneous g P.2⟩
  map_add' P Q := Subtype.ext (map_add (polynomialAction R g) P.1 Q.1)
  map_smul' r P := Subtype.ext (map_smul (polynomialAction R g) r P.1)

private def gammaPolynomialAction (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6) (g : H) :
    homogeneousSubmodule (Fin 6) R 6 →ₗ[R] H1Omega3 R F hF :=
  ((ambientDet g : ℤ) : R) • (homogeneousGammaH1 F hF).comp (homogeneousPolynomialAction g)

private theorem gammaPolynomialAction_ker (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hs : SmoothWitness F) (h6 : IsUnit (6 : R))
    (hfix : ∀ g : H, polynomialAction R g F = F) (g : H) :
    LinearMap.ker (homogeneousGammaH1 F hF) ≤ LinearMap.ker (gammaPolynomialAction F hF g) := by
  intro P hP
  change gammaH1 F hF P.1 P.2 = 0 at hP
  change ((ambientDet g : ℤ) : R) •
    gammaH1 F hF (polynomialAction R g P.1) (polynomialAction_homogeneous g P.2) = 0
  apply smul_eq_zero_of_right
  apply gammaH1_eq_zero_of_mem_jacobian F _ hF _
  exact polynomialEquiv_mem_jacobian F P.1 (polynomialEquiv R g) (hfix g)
    ((gammaH1_eq_zero_iff_mem_jacobian F P.1 hF hs h6 P.2).mp hP)

/-- The full signed coordinate group acts on actual cohomology via its
determinant-twisted action on homogeneous Griffiths numerators. -/
def HActionH1 (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hs : SmoothWitness F) (h6 : IsUnit (6 : R))
    (hfix : ∀ g : H, polynomialAction R g F = F) (g : H) :
    H1Omega3 R F hF →ₗ[R] H1Omega3 R F hF :=
  (homogeneousGammaH1 F hF).liftOfSurjective (homogeneousGammaH1_surjective F hF hs h6)
    ⟨gammaPolynomialAction F hF g, gammaPolynomialAction_ker F hF hs h6 hfix g⟩

theorem HActionH1_gamma (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hs : SmoothWitness F) (h6 : IsUnit (6 : R))
    (hfix : ∀ g : H, polynomialAction R g F = F) (g : H)
    (P : MvPolynomial (Fin 6) R) (hP : P.IsHomogeneous 6) :
    HActionH1 F hF hs h6 hfix g (gammaH1 F hF P hP) =
      ((ambientDet g : ℤ) : R) • gammaH1 F hF (polynomialAction R g P)
        (polynomialAction_homogeneous g hP) :=
  LinearMap.equivOfSurjective_apply (f := homogeneousGammaH1 F hF) (m := ⟨P, hP⟩)
    (homogeneousGammaH1_surjective F hF hs h6) (gammaPolynomialAction_ker F hF hs h6 hfix g)

theorem HActionH1_one (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hs : SmoothWitness F) (h6 : IsUnit (6 : R))
    (hfix : ∀ g : H, polynomialAction R g F = F) (z : H1Omega3 R F hF) :
    HActionH1 F hF hs h6 hfix 1 z = z := by
  obtain ⟨P, hP, rfl⟩ := gammaH1_surjective F hF hs h6 z
  rw [HActionH1_gamma]
  simp only [map_one, Units.val_one, Int.cast_one, one_smul]
  exact gammaH1_congr F hF (AlgHom.congr_fun (polynomialAction_one (R := R)) P) _ _

theorem HActionH1_mul (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hs : SmoothWitness F) (h6 : IsUnit (6 : R))
    (hfix : ∀ g : H, polynomialAction R g F = F) (g h : H) (z : H1Omega3 R F hF) :
    HActionH1 F hF hs h6 hfix (g * h) z =
      HActionH1 F hF hs h6 hfix g (HActionH1 F hF hs h6 hfix h z) := by
  obtain ⟨P, hP, rfl⟩ := gammaH1_surjective F hF hs h6 z
  rw [HActionH1_gamma, HActionH1_gamma, map_smul, HActionH1_gamma, smul_smul]
  have hp := gammaH1_congr F hF (AlgHom.congr_fun (polynomialAction_mul (R := R) g h) P)
    (polynomialAction_homogeneous (g * h) hP)
    (polynomialAction_homogeneous g (polynomialAction_homogeneous h hP))
  rw [hp, map_mul, Units.val_mul, Int.cast_mul, mul_comm]
  rfl

/-- The character sector for the full order-64 group, including its odd-parity coset. -/
def IsChiEigen (F : MvPolynomial (Fin 6) R) (hF : F.IsHomogeneous 6)
    (hs : SmoothWitness F) (h6 : IsUnit (6 : R))
    (hfix : ∀ g : H, polynomialAction R g F = F) (z : H1Omega3 R F hF) : Prop :=
  ∀ g : H, HActionH1 F hF hs h6 hfix g z = ((chi g : ℤ) : R) • z

private theorem integerUnit_cast_mul_self (u : ℤˣ) :
    ((u : ℤ) : R) * ((u : ℤ) : R) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

private theorem character_average_eigen {G M : Type*} [Group G] [Fintype G]
    [AddCommGroup M] [Module R M] (χ : G →* ℤˣ) (A : G → M →ₗ[R] M)
    (hmul : ∀ g h v, A (g * h) v = A g (A h v)) (v : M) (g : G) :
    A g (∑ h, ((χ h : ℤ) : R) • A h v) =
      ((χ g : ℤ) : R) • ∑ h, ((χ h : ℤ) : R) • A h v := by
  classical
  have hs (h : G) : ((χ h : ℤ) : R) = ((χ g : ℤ) : R) * ((χ (g * h) : ℤ) : R) := by
    rw [map_mul, Units.val_mul, Int.cast_mul, ← mul_assoc, integerUnit_cast_mul_self, one_mul]
  calc
    _ = ∑ h, ((χ h : ℤ) : R) • A (g * h) v := by
      simp only [map_sum, map_smul, hmul]
    _ = ∑ h, ((χ g : ℤ) : R) • (((χ (g * h) : ℤ) : R) • A (g * h) v) := by
      apply Finset.sum_congr rfl
      intro h _
      rw [smul_smul, ← hs]
    _ = ((χ g : ℤ) : R) • ∑ h, ((χ (g * h) : ℤ) : R) • A (g * h) v :=
      by rw [Finset.smul_sum]
    _ = _ := congrArg (fun z : M ↦ ((χ g : ℤ) : R) • z)
      (Equiv.sum_comp (Equiv.mulLeft g) (fun h ↦ ((χ h : ℤ) : R) • A h v))

/-- The numerator character projector averages over the full group. -/
def chiNumeratorAverage (h64 : IsUnit (64 : R)) (P : MvPolynomial (Fin 6) R) :
    MvPolynomial (Fin 6) R :=
  (↑h64.unit⁻¹ : R) • ∑ g : H, ((numeratorCharacter g : ℤ) : R) • polynomialAction R g P

theorem chiNumeratorAverage_homogeneous (h64 : IsUnit (64 : R))
    {P : MvPolynomial (Fin 6) R} (hP : P.IsHomogeneous 6) :
    (chiNumeratorAverage h64 P).IsHomogeneous 6 := by
  have hs : (∑ g : H, ((numeratorCharacter g : ℤ) : R) • polynomialAction R g P).IsHomogeneous 6 :=
    IsHomogeneous.sum Finset.univ _ 6 fun g _ ↦ by
      simpa only [smul_eq_C_mul] using (polynomialAction_homogeneous g hP).C_mul
        ((numeratorCharacter g : ℤ) : R)
  simpa only [chiNumeratorAverage, smul_eq_C_mul] using hs.C_mul (↑h64.unit⁻¹ : R)

theorem chiNumeratorAverage_eigen (h64 : IsUnit (64 : R))
    (P : MvPolynomial (Fin 6) R) (g : H) :
    polynomialAction R g (chiNumeratorAverage h64 P) =
      ((numeratorCharacter g : ℤ) : R) • chiNumeratorAverage h64 P := by
  have he := character_average_eigen numeratorCharacter
    (fun h ↦ (polynomialAction R h).toLinearMap)
    (fun h k Q ↦ AlgHom.congr_fun (polynomialAction_mul (R := R) h k) Q) P g
  simp only [AlgHom.toLinearMap_apply] at he
  rw [chiNumeratorAverage, map_smul, he, smul_comm]

/-- Averaging a Griffiths numerator realizes every character class by a
homogeneous polynomial with the full numerator character. -/
theorem gammaH1_surjective_character_polynomial (F : MvPolynomial (Fin 6) R)
    (hF : F.IsHomogeneous 6) (hs : SmoothWitness F) (h6 : IsUnit (6 : R))
    (h64 : IsUnit (64 : R)) (hfix : ∀ g : H, polynomialAction R g F = F)
    (z : H1Omega3 R F hF) (hz : IsChiEigen F hF hs h6 hfix z) :
    ∃ P : MvPolynomial (Fin 6) R, ∃ hP : P.IsHomogeneous 6,
      z = gammaH1 F hF P hP ∧
      ∀ g : H, polynomialAction R g P = ((numeratorCharacter g : ℤ) : R) • P := by
  obtain ⟨P, hP, hzP⟩ := gammaH1_surjective F hF hs h6 z
  have hγ (g : H) : gammaH1 F hF (polynomialAction R g P)
      (polynomialAction_homogeneous g hP) = ((numeratorCharacter g : ℤ) : R) • z := by
    have he := (HActionH1_gamma F hF hs h6 hfix g P hP).symm.trans
      ((congrArg (HActionH1 F hF hs h6 hfix g) hzP.symm).trans (hz g))
    calc
      _ = ((ambientDet g : ℤ) : R) • (((ambientDet g : ℤ) : R) •
          gammaH1 F hF (polynomialAction R g P) (polynomialAction_homogeneous g hP)) := by
        rw [smul_smul, integerUnit_cast_mul_self, one_smul]
      _ = ((ambientDet g : ℤ) : R) • (((chi g : ℤ) : R) • z) := congrArg _ he
      _ = _ := by
        rw [smul_smul, numeratorCharacter_eq_ambientDet_mul_chi, Units.val_mul, Int.cast_mul]
  let U (g : H) := ((numeratorCharacter g : ℤ) : R) • polynomialAction R g P
  have hU (g : H) : (U g).IsHomogeneous 6 := by
    simpa only [U, smul_eq_C_mul] using (polynomialAction_homogeneous g hP).C_mul
      ((numeratorCharacter g : ℤ) : R)
  have hUγ (g : H) : gammaH1 F hF (U g) (hU g) = z := by
    change gammaH1 F hF (((numeratorCharacter g : ℤ) : R) • polynomialAction R g P) _ = z
    rw [gammaH1_smul F hF ((numeratorCharacter g : ℤ) : R) (polynomialAction R g P)
      (polynomialAction_homogeneous g hP), hγ, smul_smul, integerUnit_cast_mul_self, one_smul]
  have hS : (∑ g : H, U g).IsHomogeneous 6 :=
    IsHomogeneous.sum Finset.univ U 6 (fun g _ ↦ hU g)
  have hsum : gammaH1 F hF (∑ g : H, U g) hS = (64 : R) • z := by
    rw [gammaH1_sum F hF Finset.univ U hU]
    simp only [hUγ, Finset.sum_const, Finset.card_univ, card_H]
    exact (Nat.cast_smul_eq_nsmul R 64 z).symm
  refine ⟨chiNumeratorAverage h64 P, chiNumeratorAverage_homogeneous h64 hP,
    ?_, chiNumeratorAverage_eigen h64 P⟩
  symm
  calc
    _ = (↑h64.unit⁻¹ : R) • gammaH1 F hF (∑ g : H, U g) hS :=
      gammaH1_smul F hF (↑h64.unit⁻¹ : R) (∑ g : H, U g) hS
    _ = (↑h64.unit⁻¹ : R) • ((64 : R) • z) := congrArg _ hsum
    _ = z := by rw [smul_smul, h64.val_inv_mul, one_smul]

end CharacterAction

section MatrixBaseChange

universe u
variable {R K : Type u} [CommRing R] [Field K]
variable {p : ℕ} [Fact p.Prime] [CharP R p] [CharP K p]

/-- An existing Cartier matrix becomes invertible under every field
specialization at which its determinant is nonzero. -/
private theorem cartierMatrix_baseChange_isUnit_det (φ : R →+* K)
    {F : MvPolynomial (Fin 6) R} {hF : F.IsHomogeneous 6}
    {hs : SmoothWitness F} {hτ : tauPolynomial R F = F} {h2 : IsUnit (2 : R)}
    {M : Matrix (Fin 33) (Fin 33) R}
    (hM : HasCartierMatrix p F hF hs hτ h2 M) (hdet : φ M.det ≠ 0) :
    HasCartierMatrix p (MvPolynomial.map φ F) (hF.map φ)
        (smoothWitness_map φ hs) (by rw [tauPolynomial_map, hτ])
        (by simpa only [map_ofNat] using h2.map φ) (M.map φ) ∧
      IsUnit (M.map φ).det := by
  refine ⟨hM.baseChange φ _ rfl _ _ _ _, isUnit_iff_ne_zero.mpr ?_⟩
  change (φ.mapMatrix M).det ≠ 0
  rw [← φ.map_det M]
  exact hdet

end MatrixBaseChange

/-- Every existing Cartier matrix of the localized family is invertible over
any field receiving an injective map from its coefficient ring. -/
theorem localizedF_cartierMatrix_baseChange_isUnit_det {p q : ℕ} [Fact p.Prime]
    [CharP (Rloc (ZMod p)) p] (hq : p = 6 * q + 1)
    {K : Type} [Field K] [CharP K p]
    (φ : Rloc (ZMod p) →+* K) (hφ : Function.Injective φ)
    (h2 : IsUnit (2 : Rloc (ZMod p)))
    {M : Matrix (Fin 33) (Fin 33) (Rloc (ZMod p))}
    (hM : HasCartierMatrix p (localizedF (ZMod p)) localizedF_homogeneous
      localizedF_smooth tauPolynomial_localizedF h2 M) :
    HasCartierMatrix p (MvPolynomial.map φ (localizedF (ZMod p)))
        (localizedF_homogeneous.map φ) (smoothWitness_map φ localizedF_smooth)
        (by rw [tauPolynomial_map, tauPolynomial_localizedF])
        (by simpa only [map_ofNat] using h2.map φ) (M.map φ) ∧
      IsUnit (M.map φ).det := by
  apply cartierMatrix_baseChange_isUnit_det φ hM
  intro hzero
  exact localizedF_cartierMatrix_det_ne_zero hq M h2 hM
    (hφ (hzero.trans (map_zero φ).symm))

end QcrGenericCartier

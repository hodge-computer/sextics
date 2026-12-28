import HodgeComputer.Constructions.DoubleOctic.Legal
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# From unrestricted rational divergence to a legal sextic certificate

Only a single normal coordinate is needed at the generic point of the
hypersurface. Contract with its dual field to lower all higher poles by
divergence-free corrections. This implements the local pole-lowering
argument used by the quadric-contact solution directly in the local ring.
Prepared with OpenAI Codex.
-/

namespace DoubleOctic.PoleReduction

open DoubleOctic.Legal ResidueCalculus MvPolynomial
noncomputable section

abbrev I := Fin 6

variable {K : Type*} [Field K]

def normal (D : I → Derivation ℤ K K) (w : I → K) (x : K) :=
  ∑ i, w i * D i x

def curl (D : I → Derivation ℤ K K) (B : I → I → K) (i : I) := ∑ j, D j (B i j)

theorem div_curl [CharZero K] (D : I → Derivation ℤ K K)
    (hD : ∀ i j, Function.Commute (D i) (D j)) (B : I → I → K)
    (hB : ∀ i j, B i j = - B j i) : fieldDivergence D (curl D B) = 0 := by
  suffices h : fieldDivergence D (curl D B) = -fieldDivergence D (curl D B) by
    have h₂ : 2 * fieldDivergence D (curl D B) = 0 := by
      rw [two_mul, ← sub_neg_eq_add, ← h, sub_self]
    exact (mul_eq_zero.mp h₂).resolve_left (by norm_num)
  simp only [fieldDivergence, curl, map_sum]
  conv_lhs => rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hB j i, map_neg, map_neg, hD j i]

theorem product_rule (D : I → Derivation ℤ K K) (w : I → K) (a : K) :
    fieldDivergence D (fun i => a * w i) =
      a * fieldDivergence D w + normal D w a := by
  simp only [fieldDivergence, normal, Derivation.leibniz, smul_eq_mul,
    Finset.sum_add_distrib, Finset.mul_sum]

theorem power_rule (D : I → Derivation ℤ K K) (w : I → K) (a : K) (m : ℕ) :
    fieldDivergence D (fun i => a^(m+1) * w i) =
      a^(m+1) * fieldDivergence D w + ((m+1 : ℕ) : K) * a^m * normal D w a := by
  rw [product_rule]
  congr 1
  simp only [normal, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
    Nat.add_sub_cancel, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

def skew (v u : I → K) (i j : I) := v i * u j - u i * v j

theorem contraction (D : I → Derivation ℤ K K) (v u : I → K) (f : K)
    (hu : normal D u f = 1) (i : I) :
    normal D (skew v u i) f = v i - u i * normal D v f := by
  simp only [normal, skew, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change v i * normal D u f - _ = _
  rw [hu, mul_one]

variable [CharZero K]

omit [CharZero K] in
theorem div_pole (D : I → Derivation ℤ K K) (w : I → K) (a : K) (m : ℕ) :
    a^(m+2) * fieldDivergence D (fun i => w i / a^(m+1)) =
      a * fieldDivergence D w - ((m+1 : ℕ) : K) * normal D w a := by
  by_cases ha : a = 0
  · subst a
    simp [normal]
  have eq := power_rule D (fun i => w i / a^(m+1)) a m
  have hv : normal D (fun i => w i / a^(m+1)) a = normal D w a / a^(m+1) := by
    simp only [normal, div_mul_eq_mul_div, Finset.sum_div]
  rw [hv] at eq
  simp only [mul_div_cancel₀ _ (pow_ne_zero _ ha)] at eq
  rw [eq, pow_succ a (m+1)]
  field_simp
  ring

def lower (D : I → Derivation ℤ K K) (w u : I → K) (f : K) (m : ℕ) (i : I) :=
  w i + curl D (fun i j => skew (fun a => f^(m+2) * w a) u i j / f^(m+1)) i /
    ((m+1 : ℕ) : K)

theorem lower_div (D : I → Derivation ℤ K K) (hD : ∀ i j, Function.Commute (D i) (D j))
    (w u : I → K) (f : K) (m : ℕ) :
    fieldDivergence D (lower D w u f m) = fieldDivergence D w := by
  let B := fun i j => skew (fun a => f^(m+2) * w a) u i j / f^(m+1)
  have hB (i j) : B i j = -B j i := by unfold B skew; ring
  have hd (i : I) : D i (lower D w u f m i) = D i (w i) + D i (curl D B i) / (↑(m+1 : ℕ) : K) := by
    change D i (w i + curl D B i / _) = _
    rw [map_add, div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv,
      (D i).map_natCast, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  unfold fieldDivergence
  simp only [hd, Finset.sum_add_distrib, ← Finset.sum_div]
  change _ + fieldDivergence D (curl D B) / _ = _
  rw [div_curl D hD B hB, zero_div, add_zero]

theorem lower_value (D : I → Derivation ℤ K K) (w u : I → K) (f : K) (m : ℕ)
    (hu : normal D u f = 1) (hf : f ≠ 0)
    (r : K) (hr : normal D (fun i => f^(m+2)*w i) f = f * r) (i : I) :
    f^(m+1) * lower D w u f m i =
      u i * r + fieldDivergence D (skew (fun j => f^(m+2)*w j) u i) / (↑(m+1 : ℕ) : K) := by
  have hc := div_pole D (skew (fun j => f^(m+2)*w j) u i) f m
  rw [contraction D _ u f hu, hr] at hc
  have hm : (↑(m+1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  let B := skew (fun j => f^(m+2)*w j) u
  change f^(m+1) * (w i + fieldDivergence D (fun j => B i j / f^(m+1)) / _) = _
  apply mul_left_cancel₀ (mul_ne_zero hf hm)
  change f^(m+2) * fieldDivergence D (fun j => B i j / f^(m+1)) =
    f * fieldDivergence D (B i) - _ at hc
  rw [pow_succ f (m+1)] at hc
  linear_combination (norm := (field_simp; ring)) hc

variable [Algebra R K] [IsFractionRing R K] {F : R}

omit [CharZero K] in
theorem regular_inverse (hf : Prime F) (n : ℕ) :
    (n : K)⁻¹ ∈ localRing K hf := by
  let φ : ℂ →+* K := (algebraMap R K).comp C
  have h : φ ((n : ℂ)⁻¹) ∈ localRing K hf := (localRing K hf).algebraMap_mem _
  rwa [map_inv₀, map_natCast] at h

omit [CharZero K] in
theorem div_regular (hf : Prime F) (w : I → K) (hw : ∀ i, w i ∈ localRing K hf) :
    fieldDivergence (dz K) w ∈ localRing K hf :=
  (localRing K hf).sum_mem fun j _ => regular K hf (hw j) j

omit [CharZero K] in
theorem bounded (hf : Prime F) (w : I → K) :
    ∃ m : ℕ, ∀ i, (algebraMap R K F)^(m+1) * w i ∈ localRing K hf := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) w
  choose N hN using hb
  have hb0 : (b : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.property
  obtain ⟨c, hbc, hc⟩ := (FiniteMultiplicity.of_prime_left hf hb0).exists_eq_pow_mul_and_not_dvd
  have hc0 : algebraMap R K c ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective R K)]
    rintro rfl
    exact hb0 (hbc.trans (mul_zero _))
  refine ⟨multiplicity F (b : R), fun i => ?_⟩
  rw [pow_succ', mul_assoc]
  apply (localRing K hf).mul_mem ((localRing K hf).algebraMap_mem _)
  refine ⟨N i, c, (away_iff hf c).mpr hc, ?_⟩
  have he : algebraMap R K (N i) = algebraMap R K (b : R) * w i := by
    simpa only [Algebra.smul_def] using hN i
  rw [hbc, map_mul, map_pow] at he
  rw [he]
  field_simp

theorem simple_pole (hf : Prime F) (u : I → K)
    (hu : normal (dz K) u (algebraMap R K F) = 1)
    (hreg : ∀ i, u i ∈ localRing K hf) (a : K) (ha : a ∈ localRing K hf)
    (m : ℕ) (w : I → K) (hw : ∀ i, (algebraMap R K F)^(m+1) * w i ∈ localRing K hf)
    (he : fieldDivergence (dz K) w = a / (algebraMap R K F)^2) :
    ∃ v : I → K, (∀ i, algebraMap R K F * v i ∈ localRing K hf) ∧
      fieldDivergence (dz K) v = a / (algebraMap R K F)^2 := by
  let S := localRing K hf
  let f := algebraMap R K F
  have h0 : f ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hf.ne_zero
  induction m generalizing w with
  | zero => exact ⟨w, by simpa using hw, he⟩
  | succ m ih =>
    let v := fun i => f^(m+2)*w i
    let r := (fieldDivergence (dz K) v - f^m*a) / (↑(m+2 : ℕ) : K)
    have hr : r ∈ S := by
      rw [show r = _ from div_eq_mul_inv _ _]
      exact S.mul_mem (S.sub_mem (div_regular hf v hw)
        (S.mul_mem (S.pow_mem (S.algebraMap_mem _) _) ha)) (regular_inverse hf _)
    have hv : normal (dz K) v f = f * r := by
      have hm : (↑(m+2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h₁ : fieldDivergence (dz K) v =
          f^m * a + (↑(m+2 : ℕ) : K) * f^(m+1) * normal (dz K) w f := by
        rw [power_rule (dz K) w f (m+1), he]
        change f^(m+2) * (a / f^2) + _ = _
        rw [pow_add, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ h0)]
      unfold r
      rw [h₁, add_sub_cancel_left, mul_assoc (↑(m+2 : ℕ) : K), mul_div_cancel_left₀ _ hm]
      unfold v normal
      simp only [mul_assoc, ← Finset.mul_sum, pow_succ' f (m+1)]
    refine ih (lower (dz K) w u f m) (fun i => ?_) ((lower_div _ (mixed K) _ _ _ _).trans he)
    rw [lower_value (dz K) w u f m hu h0 r hv, div_eq_mul_inv]
    exact S.add_mem (S.mul_mem (hreg i) hr) (S.mul_mem
      (div_regular hf _ fun j => S.sub_mem (S.mul_mem (hw i) (hreg j))
        (S.mul_mem (hreg i) (hw j))) (regular_inverse hf _))

omit [CharZero K] in
theorem normalize (hf : Prime F) (u : I → K)
    (hu : normal (dz K) u (algebraMap R K F) = 1)
    (hreg : ∀ i, u i ∈ localRing K hf)
    (w : I → K) (hw : ∀ i, algebraMap R K F * w i ∈ localRing K hf)
    (a : K) (he : fieldDivergence (dz K) w = a / (algebraMap R K F)^2) :
    ∃ v t, (∀ i, v i ∈ localRing K hf) ∧ t ∈ localRing K hf ∧
      normal (dz K) v (algebraMap R K F) = a ∧
      fieldDivergence (dz K) v = algebraMap R K F * t := by
  let S := localRing K hf
  let f := algebraMap R K F
  have h0 : f ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hf.ne_zero
  let e := fieldDivergence (dz K) (fun i => f * w i)
  have her : e ∈ S := div_regular hf _ hw
  have heq : f * e - f * normal (dz K) w f = a := by
    change f * fieldDivergence (dz K) (fun i => f*w i) - _ = _
    rw [product_rule, he]
    change f * (f * (a / f^2) + _) - _ = _
    field_simp
    ring
  let z := fun i => e * u i
  have hz (i : I) : z i ∈ S := S.mul_mem her (hreg i)
  refine ⟨fun i => f * z i - f * w i, fieldDivergence (dz K) z,
    fun i => S.sub_mem (S.mul_mem (S.algebraMap_mem F) (hz i)) (hw i),
    div_regular hf z hz, ?_, ?_⟩
  · simp only [normal, z, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change f * (e * normal (dz K) u f) - f * normal (dz K) w f = a
    rw [hu, mul_one, heq]
  · have hn : normal (dz K) z f = e := by
      simp only [normal, z, mul_assoc, ← Finset.mul_sum]
      change e * normal (dz K) u f = e
      rw [hu, mul_one]
    simp only [fieldDivergence, map_sub, Finset.sum_sub_distrib]
    change fieldDivergence (dz K) (fun i => f * z i) - e = f * fieldDivergence (dz K) z
    rw [product_rule, hn, add_sub_cancel_right]

/-- A nonzero sextic has a transverse coordinate. -/
theorem transverse (hF : F.IsHomogeneous 6) (hf : F ≠ 0) :
    ∃ i : I, ¬ F ∣ pderiv i F := by
  by_contra! h
  have hzero (i : I) : pderiv i F = 0 := by
    by_contra hn
    have hle := totalDegree_le_of_dvd_of_isDomain (h i) hn
    rw [hF.totalDegree hf, (pderiv_isHomogeneous (n := 5) hF i).totalDegree hn] at hle
    omega
  have he := hF.sum_X_mul_pderiv
  simp only [hzero, mul_zero, Finset.sum_const_zero, nsmul_eq_mul] at he
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr (by decide : 6 ≠ 0)) hf) he.symm

/-- An arbitrary rational primitive of the pole-two form suffices.
There is no restriction on the denominator of the input field. -/
theorem certificate {A : R} (hF : F.IsHomogeneous 6) (hA : A.IsHomogeneous 6)
    (hf : Prime F) (w : I → K) (hw : fieldDivergence (dz K) w =
      algebraMap R K A / (algebraMap R K F)^2) : HodgeComputer.HasCertificate F 1 A := by
  obtain ⟨i, hi⟩ := transverse hF hf.ne_zero
  let S := localRing K hf
  let g := algebraMap R K (pderiv i F)
  have hg : g ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr
    (fun h => hi (h.symm ▸ dvd_zero _))
  have hinv : g⁻¹ ∈ S :=
    ⟨1, pderiv i F, (away_iff hf _).mpr hi, by rw [map_one, one_mul]⟩
  let u := fun j => if j = i then g⁻¹ else 0
  have hu : normal (dz K) u (algebraMap R K F) = 1 := by
    simp only [normal, u, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, dz_map]
    exact inv_mul_cancel₀ hg
  have hreg (j : I) : u j ∈ S := by
    unfold u
    split
    · exact hinv
    · exact S.zero_mem
  -- An oversized clearing can overestimate the pole order. Stop at a simple pole.
  classical
  have bound := bounded hf w
  obtain ⟨v, hv, he⟩ := simple_pole hf u hu hreg _ (S.algebraMap_mem A)
    (Nat.find bound) w (Nat.find_spec bound) hw
  obtain ⟨b, t, hb, ht, h1, h2⟩ := normalize hf u hu hreg v hv _ he
  exact DoubleOctic.Legal.certificate hF hA hf i hi b t hb ht h1 h2

end
end DoubleOctic.PoleReduction

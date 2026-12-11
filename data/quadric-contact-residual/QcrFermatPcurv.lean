import Proposal.QcrMonomials
import Proposal.QcrMultiplication
import Proposal.QcrStrictGrowth3
import Proposal.QcrSymbols
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.MvPolynomial.Basic

/-! # Fermat orbit detectors and exact prime-iterate entries -/

set_option autoImplicit false
noncomputable section

namespace QcrFermatPcurv

open MvPolynomial QcrMonomials QcrSymbols QcrStrictGrowth3
open scoped BigOperators

section StripArithmetic

/-- Integer numerator product accumulated while reducing one Fermat coordinate. -/
def rowFactor (p q b : ℕ) : ZMod p :=
  if b + 1 = 6 then 0 else
    ∏ j ∈ Finset.range q, ((b + 1 + 6 * j : ℕ) : ZMod p)

private theorem strip {p a m q b : ℕ} (hp : 6 < p) (ha : a + 1 < 6)
    (hb : b < 6) (he : a + p * m = 6 * q + b) :
    (b + 1 ≠ 6 ∧ ∀ j < q, ¬ p ∣ b + 1 + 6 * j) ↔
    ∀ h ≤ m, ¬ 6 ∣ a + 1 + p * h := by
  constructor
  · rintro ⟨hend, hstrip⟩ h hm ⟨t, ht⟩
    by_cases eq : h = m
    · subst h
      have hbd : 6 ∣ b + 1 := by
        apply (Nat.dvd_add_iff_right (dvd_mul_right 6 q)).mpr
        exact ⟨t, by omega⟩
      exact hend (by have := Nat.le_of_dvd (by omega) hbd; omega)
    · have hmul := Nat.mul_le_mul_left p (show h + 1 ≤ m by omega)
      rw [Nat.mul_succ] at hmul
      have htq : t ≤ q := by
        apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 6)
        omega
      have htpos : 0 < t := by
        by_contra! hz
        simp [show t = 0 by omega] at ht
      apply hstrip (q - t) (by omega)
      refine ⟨m - h, ?_⟩
      rw [Nat.mul_sub, Nat.mul_sub]
      omega
  · intro nohit
    constructor
    · intro eq
      exact nohit m le_rfl ⟨q + 1, by rw [Nat.mul_succ]; omega⟩
    · rintro j hj ⟨k, hk⟩
      have hmul := Nat.mul_le_mul_left 6 (show j + 1 ≤ q by omega)
      rw [Nat.mul_succ] at hmul
      have hkpos : 0 < k := by
        by_contra! hz
        simp [show k = 0 by omega] at hk
      have hkm : k ≤ m := by
        by_contra! hm
        have hh := Nat.mul_le_mul_left p (show m + 1 ≤ k by omega)
        rw [Nat.mul_succ] at hh
        omega
      apply nohit (m - k) (Nat.sub_le _ _)
      refine ⟨q - j, ?_⟩
      rw [Nat.mul_sub, Nat.mul_sub]
      omega

theorem rowFactor_ne_zero_iff {p a m q b : ℕ} [Fact p.Prime] (hp : 6 < p)
    (ha : a + 1 < 6) (hb : b < 6) (he : a + p * m = 6 * q + b) :
    rowFactor p q b ≠ 0 ↔ ∀ h ≤ m, ¬ 6 ∣ a + 1 + p * h := by
  rw [← strip hp ha hb he]
  by_cases hd : b + 1 = 6
  · simp [rowFactor, hd]
  · simp only [rowFactor, ite_eq_right hd, Finset.prod_ne_zero_iff, Finset.mem_range,
      and_iff_right hd]
    apply forall_congr'
    intro j
    exact forall_congr' fun _ ↦ not_congr (ZMod.natCast_eq_zero_iff _ _)

theorem rowFactor_split {p a m q b : ℕ} [Fact p.Prime] (hp : 6 < p)
    (ha : a + 1 < 6) (hb : b < 6) (he : a + p * m = 6 * q + b)
    (hpd : p ≡ 1 [MOD 6]) :
    rowFactor p q b ≠ 0 ↔ a + m + 1 < 6 := by
  rw [rowFactor_ne_zero_iff hp ha hb he]
  have corr (h : ℕ) : 6 ∣ a + 1 + p * h ↔ 6 ∣ a + 1 + h := by
    simpa only [one_mul] using ((hpd.mul_right h).add_left (a + 1)).dvd_iff (dvd_refl 6)
  constructor
  · intro hh
    by_contra! hx
    apply hh (6 - (a + 1)) (by omega)
    exact (corr _).mpr (by rw [show a + 1 + (6 - (a + 1)) = 6 by omega])
  · intro hs h hm hh
    have := Nat.le_of_dvd (by omega) ((corr h).mp hh)
    omega

theorem rowFactor_inert {p a m q b : ℕ} [Fact p.Prime] (hp : 6 < p)
    (ha : a + 1 < 6) (hb : b < 6) (he : a + p * m = 6 * q + b)
    (hpd : 6 ∣ p + 1) :
    rowFactor p q b ≠ 0 ↔ m ≤ a := by
  rw [rowFactor_ne_zero_iff hp ha hb he]
  constructor
  · intro hh
    by_contra! hx
    apply hh (a + 1) (by omega)
    simpa only [Nat.add_mul, one_mul, Nat.add_comm (a + 1)] using dvd_mul_of_dvd_left hpd (a + 1)
  · intro hs h hm hh
    have hx : a + 1 + p * h = (a + 1 - h) + (p + 1) * h := by
      rw [Nat.add_mul, one_mul]
      omega
    rw [hx] at hh
    have hd := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hpd h)).mpr hh
    have := Nat.le_of_dvd (by omega) hd
    omega

def count (p : ℕ) (a e : Tuple) (k : Fin 6) : ℕ := (a k + p * e k) / 6
def terminal (p : ℕ) (a e : Tuple) (k : Fin 6) : ℕ := (a k + p * e k) % 6

private theorem division (p : ℕ) (a e : Tuple) (k : Fin 6) :
    a k + p * e k = 6 * count p a e k + terminal p a e k :=
  (Nat.div_add_mod _ _).symm

private theorem tail_lt (p : ℕ) (a e : Tuple) (k : Fin 6) : terminal p a e k < 6 :=
  Nat.mod_lt _ (by decide)

/-- The six-coordinate reduced residue entry in `ZMod p`. -/
def reducedEntry (p : ℕ) [Fact p.Prime] (a e out : Tuple) : ZMod p :=
  if terminal p a e = out then
    ∏ k : Fin 6, rowFactor p (count p a e k) (terminal p a e k) /
      (6 : ZMod p) ^ (count p a e k)
  else 0

private theorem six_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp : 6 < p) : (6 : ZMod p) ≠ 0 := by
  intro h
  have hd := (ZMod.natCast_eq_zero_iff 6 p).mp h
  have := Nat.le_of_dvd (by decide) hd
  omega

private theorem reducedEntry_ne_zero_iff {p : ℕ} [Fact p.Prime] (hp : 6 < p)
    (a e out : Tuple) :
    reducedEntry p a e out ≠ 0 ↔
      terminal p a e = out ∧ ∀ k : Fin 6, rowFactor p (count p a e k) (terminal p a e k) ≠ 0 := by
  have h6 : (6 : ZMod p) ≠ 0 := six_ne_zero_zmod hp
  by_cases h : terminal p a e = out
  · simp [reducedEntry, h, Finset.prod_ne_zero_iff, h6]
  · simp [reducedEntry, h]

theorem reducedEntry_split {p : ℕ} [Fact p.Prime] (hp : 6 < p) (hs : p ≡ 1 [MOD 6])
    (a e out : Tuple) (ha : ∀ k, a k ≤ 4) (ho : ∀ k, out k ≤ 4) :
    reducedEntry p a e out ≠ 0 ↔ ∀ k, a k + e k = out k := by
  rw [reducedEntry_ne_zero_iff hp]
  have hr (k : Fin 6) := rowFactor_split hp (show a k + 1 < 6 by have := ha k; omega)
    (tail_lt p a e k) (division p a e k) hs
  have term (k : Fin 6) (h : a k + e k + 1 < 6) : terminal p a e k = a k + e k := by
    have he := ((hs.mul_right (e k)).add_left (a k))
    change (a k + p * e k) % 6 = (a k + 1 * e k) % 6 at he
    simpa only [terminal, one_mul, Nat.mod_eq_of_lt (show a k + e k < 6 by omega)] using he
  constructor
  · rintro ⟨h, hv⟩ k
    exact (term k ((hr k).mp (hv k))).symm.trans (congrFun h k)
  · intro he
    have h (k : Fin 6) : a k + e k + 1 < 6 := by
      rw [he k]; have := ho k; omega
    exact ⟨funext fun k ↦ (term k (h k)).trans (he k), fun k ↦ (hr k).mpr (h k)⟩

theorem reducedEntry_inert {p : ℕ} [Fact p.Prime] (hp : 6 < p) (hi : p ≡ 5 [MOD 6])
    (a e out : Tuple) (ha : ∀ k, a k ≤ 4) :
    reducedEntry p a e out ≠ 0 ↔ ∀ k, out k + e k = a k := by
  rw [reducedEntry_ne_zero_iff hp]
  have hdvd : 6 ∣ p + 1 := by
    have h1 : p % 6 = 5 := hi
    omega
  have hr (k : Fin 6) := rowFactor_inert hp (show a k + 1 < 6 by have := ha k; omega)
    (tail_lt p a e k) (division p a e k) hdvd
  have term (k : Fin 6) (h : e k ≤ a k) : terminal p a e k = a k - e k := by
    have h6 : a k + p * e k = (a k - e k) + (p + 1) * e k := by
      rw [Nat.add_mul, one_mul]
      omega
    obtain ⟨t, ht⟩ := hdvd
    rw [terminal, h6, ht, mul_assoc, Nat.add_mul_mod_self_left]
    have hak := ha k
    exact Nat.mod_eq_of_lt (by omega)
  constructor
  · rintro ⟨h, hv⟩ k
    have hle : e k ≤ a k := (hr k).mp (hv k)
    have htk : terminal p a e k = out k := congrFun h k
    rw [term k hle] at htk
    omega
  · intro he
    have hle (k : Fin 6) : e k ≤ a k := by have := he k; omega
    refine ⟨funext fun k ↦ ?_, fun k ↦ (hr k).mpr (hle k)⟩
    rw [term k (hle k)]
    have := he k
    omega

/-- Exact prime-iterate entry, summed over distinct direction and source orbit monomials. -/
def pcurvEntry (p : ℕ) [Fact p.Prime] (m : Fin 36) (u s : Label) : ZMod p :=
  (-1 : ZMod p) ^ p *
    ∑ a ∈ orbitFinset (E36 m), ∑ b ∈ orbitFinset (labelTuple s),
      reducedEntry p b a (labelTuple u)

end StripArithmetic

section FermatDetector

variable (K : Type*) [Field K]

theorem partial_fermatF (i : Fin 6) :
    pderiv i (fermatF K) = C (6 : K) * X i ^ 5 := by
  classical
  rw [map_ofNat]
  simp only [fermatF, map_sum]
  rw [Finset.sum_eq_single i]
  · simp [Derivation.leibniz_pow]
  · intro j _ hji
    simp [Derivation.leibniz_pow, pderiv_X_of_ne hji]
  · simp

def coordCoeff (b n : ℕ) : K :=
  if n % 6 = b then ∏ j ∈ Finset.range (n / 6), (((b + 1 + 6 * j : ℕ) : K) / 6) else 0

private theorem coordCoeff_step (b n : ℕ) :
    coordCoeff K b (n + 6) = coordCoeff K b n * ((n + 1 : ℕ) : K) / 6 := by
  unfold coordCoeff
  rw [Nat.add_mod_right, Nat.add_div_right _ (by decide : 0 < 6)]
  by_cases h : n % 6 = b
  · rw [ite_eq_left h, ite_eq_left h, Finset.prod_range_succ]
    have he : b + 1 + 6 * (n / 6) = n + 1 := by
      have := Nat.mod_add_div n 6; omega
    rw [he, mul_div_assoc]
  · simp [h]

private def component (u : Label) (a : Exp) (i : Fin 6) : K :=
  coordCoeff K (labelTuple u i) (a i)

def weight (u : Label) (a : Exp) : K :=
  ∏ i : Fin 6, component K u a i

variable [NeZero (6 : K)]

private theorem weight_axis (u : Label) (i : Fin 6) (a : Exp) :
    (6 : K) * weight K u (a + Finsupp.single i 5) =
      (a i : K) * weight K u (a - Finsupp.single i 1) := by
  classical
  let R := ∏ k ∈ (Finset.univ : Finset (Fin 6)).erase i, component K u a k
  have same (v : Exp) (h : ∀ j, j ≠ i → v j = a j) :
      weight K u v = component K u v i * R := by
    rw [weight, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    exact Finset.prod_congr rfl fun j hj ↦ congrArg _ (h j (Finset.mem_erase.mp hj).1)
  rw [same _ (fun j hj ↦ by simp [hj.symm]), same _ (fun j hj ↦ by simp [hj.symm])]
  dsimp only [component]
  simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
  have h6 : (6 : K) ≠ 0 := NeZero.ne (6 : K)
  by_cases hz : a i = 0
  · have hne : (5 : ℕ) ≠ labelTuple u i := by
      have := labelTuple_le_four u i; omega
    simp [hz, coordCoeff, hne]
  · have he : a i + 5 = (a i - 1) + 6 := by omega
    rw [he, coordCoeff_step K, show a i - 1 + 1 = a i by omega]
    field_simp [h6]

def onPolynomial (u : Label) : MvPolynomial (Fin 6) K →ₗ[K] K :=
  (basisMonomials (Fin 6) K).constr K (weight K u)

omit [NeZero (6 : K)] in
private theorem onPolynomial_monomial (u : Label) (a : Exp) (c : K) :
    onPolynomial K u (monomial a c) = c * weight K u a := by
  have e : monomial a c = c • basisMonomials (Fin 6) K a := by
    rw [coe_basisMonomials, smul_monomial]; simp
  rw [e, map_smul]
  exact congrArg (c * ·) ((basisMonomials (Fin 6) K).constr_basis K (weight K u) a)

private theorem onPolynomial_divergence (u : Label) (i : Fin 6) (Q : MvPolynomial (Fin 6) K) :
    onPolynomial K u (Q * pderiv i (fermatF K)) = onPolynomial K u (pderiv i Q) := by
  induction Q using MvPolynomial.induction_on' with
  | monomial a c =>
    rw [partial_fermatF, X_pow_eq_monomial, C_mul_monomial, monomial_mul_monomial,
      pderiv_monomial, onPolynomial_monomial, onPolynomial_monomial, mul_one]
    change c * (6 : K) * weight K u (a + Finsupp.single i 5) =
      c * (a i : K) * weight K u (a - Finsupp.single i 1)
    rw [mul_assoc, mul_assoc, weight_axis]
  | add P Q hP hQ => simp only [add_mul, map_add, hP, hQ]

/-- Exact Fermat symbol detector `Symbols K (fermatF K) →ₗ[K] K` dual to the 168 basis symbols. -/
def normalForm (u : Label) : Symbols K (fermatF K) →ₗ[K] K :=
  let L : Poles K →ₗ[K] K := Finsupp.lsum K (fun _ ↦ onPolynomial K u)
  (relations K (fermatF K)).liftQ L (Submodule.span_le.mpr (by
    rintro _ ⟨k, i, Q, rfl⟩
    change L (relGen K (fermatF K) k i Q) = 0
    simp only [L, relGen, map_sub, Finsupp.lsum_single, onPolynomial_divergence, sub_self]))

@[simp] theorem normalForm_symbol (u : Label) (k : ℕ) (P : MvPolynomial (Fin 6) K) :
    normalForm K u (symbol K (fermatF K) k P) = onPolynomial K u P := by
  change Finsupp.lsum K (fun _ : ℕ ↦ onPolynomial K u) (Finsupp.single k P) = _
  exact Finsupp.lsum_single _ _ _ _

theorem normalForm_monomial (u : Label) (k : ℕ) (a : Exp) (c : K) :
    normalForm K u (symbol K (fermatF K) k (monomial a c)) =
      c * ∏ i : Fin 6,
        (if a i % 6 = labelTuple u i then
          ∏ j ∈ Finset.range (a i / 6), (((labelTuple u i + 1 + 6 * j : ℕ) : K) / 6)
        else 0) :=
  (normalForm_symbol K u k _).trans (onPolynomial_monomial K u a c)

theorem labelTuple_canonical (s : Label) : canonical (labelTuple s) = labelTuple s := by
  rcases s with a | (b | c)
  · exact B6_canonical a
  · exact B12_canonical b
  · exact B18_canonical c

theorem normalForm_basisSymbol (u s : Label) :
    normalForm K u (basisSymbol (fermatF K) s) = if s = u then 1 else 0 := by
  classical
  have hw (a : Tuple) (ha : ∀ i, a i ≤ 4) :
      weight K u (toExp a) = if a = labelTuple u then 1 else 0 := by
    have entry (i : Fin 6) : component K u (toExp a) i =
        if a i = labelTuple u i then 1 else 0 := by
      have hlt : a i < 6 := by have := ha i; omega
      simp [component, coordCoeff, Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt]
    simp only [weight, entry]
    split_ifs with h
    · subst a; simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  have hle {a : Tuple} (ha : a ∈ orbitFinset (labelTuple s)) (i : Fin 6) : a i ≤ 4 := by
    simp only [orbitFinset, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact labelTuple_le_four s i
    · fin_cases i <;> exact labelTuple_le_four s _
    · fin_cases i <;> exact labelTuple_le_four s _
    · fin_cases i <;> exact labelTuple_le_four s _
  rw [basisSymbol, normalForm_symbol, orbitPoly, map_sum]
  simp only [onPolynomial_monomial, one_mul]
  have hs : (∑ a ∈ orbitFinset (labelTuple s), weight K u (toExp a)) =
      ∑ a ∈ orbitFinset (labelTuple s), if a = labelTuple u then (1 : K) else 0 := by
    apply Finset.sum_congr rfl
    intro a ha
    exact hw a (hle ha)
  rw [hs]
  by_cases h : s = u
  · subst s
    have hm : labelTuple u ∈ orbitFinset (labelTuple u) := by simp [orbitFinset]
    simp [hm]
  · have hm : labelTuple u ∉ orbitFinset (labelTuple s) := by
      intro hm
      apply h
      apply labelTuple_injective
      exact (labelTuple_canonical s).symm.trans
        ((canonical_of_mem hm).symm.trans (labelTuple_canonical u))
    simp [h, hm]

/-- The 168 Fermat basis symbols are linearly independent over any field `K` with `6 ≠ 0`. -/
theorem fermat_basisSymbol_linearIndependent :
    LinearIndependent K (basisSymbol (fermatF K)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc u
  have he := congrArg (normalForm K u) hc
  simp only [map_sum, map_smul, normalForm_basisSymbol, map_zero, smul_eq_mul,
    mul_ite, mul_one, mul_zero] at he
  simpa only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] using he

/-- Exact detector evaluation of a single monomial in the prime-fold Fermat iterate. -/
theorem normalForm_pcurv_monomial {p : ℕ} [Fact p.Prime] [NeZero (6 : ZMod p)]
    (ι : ZMod p →+* K) (a e : Tuple) (u : Label) (k : ℕ) :
    normalForm K u ((-1 : K) ^ p •
      symbol K (fermatF K) k (monomial (toExp (fun i ↦ a i + p * e i)) 1)) =
      ι ((-1 : ZMod p) ^ p * reducedEntry p a e (labelTuple u)) := by
  classical
  rw [map_smul, smul_eq_mul, normalForm_monomial, one_mul]
  simp only [map_mul, map_pow, map_neg, map_one]
  congr 1
  unfold reducedEntry
  by_cases h : terminal p a e = labelTuple u
  · rw [ite_eq_left h, map_prod]
    apply Finset.prod_congr rfl
    intro i _
    have hi : (a i + p * e i) % 6 = labelTuple u i := congrFun h i
    have hu : labelTuple u i + 1 ≠ 6 := by have := labelTuple_le_four u i; omega
    simp only [toExp_apply, hi, ite_true, rowFactor, count, terminal, ite_eq_right hu,
      map_div₀, map_prod, map_pow, map_natCast, map_ofNat, Finset.prod_div_distrib,
      Finset.prod_const, Finset.card_range]
  · rw [ite_eq_right h, map_zero]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp only [toExp_apply]; exact ite_eq_right hi)

omit [NeZero (6 : K)] in
/-- Frobenius expands a direction orbit without cross terms. -/
theorem orbitPoly_pow_prime {p : ℕ} [Fact p.Prime] (ι : ZMod p →+* K) (e : Tuple) :
    orbitPoly K e ^ p =
      ∑ a ∈ orbitFinset e, monomial (p • toExp a) (1 : K) := by
  have : CharP K p := charP_of_injective_ringHom ι.injective p
  rw [orbitPoly, sum_pow_char]
  simp only [monomial_pow, one_pow]

/-- Exact detector evaluation of the prime-fold constant-direction connection iterate. -/
theorem normalForm_pcurv_orbit {p : ℕ} [Fact p.Prime] [NeZero (6 : ZMod p)]
    (ι : ZMod p →+* K) (m : Fin 36) (u s : Label) (k : ℕ) :
    normalForm K u ((-1 : K) ^ p • symbol K (fermatF K) k
      (orbitPoly K (E36 m) ^ p * orbitPoly K (labelTuple s))) =
        ι (pcurvEntry p m u s) := by
  classical
  rw [orbitPoly_pow_prime K ι, orbitPoly]
  simp only [Finset.sum_mul, Finset.mul_sum, monomial_mul_monomial, one_mul,
    show ∀ a b : Tuple, p • toExp a + toExp b =
      toExp (fun i ↦ b i + p * a i) by
        intro a b; ext i; simp [Nat.add_comm, nsmul_eq_mul]]
  simp only [symbol_sum, Finset.smul_sum, map_sum, normalForm_pcurv_monomial K ι]
  simp only [pcurvEntry, map_mul, map_pow, map_neg, map_one, map_sum,
    Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Detector matrix entry at the actual pole index of the prime-fold orbit iterate. -/
theorem normalForm_primeIterate {p : ℕ} [Fact p.Prime] [NeZero (6 : ZMod p)]
    (ι : ZMod p →+* K) (m : Fin 36) (u s : Label) :
    normalForm K u ((-1 : K) ^ p • symbol K (fermatF K) (labelPole s - 1 + p)
      (orbitPoly K (E36 m) ^ p * orbitPoly K (labelTuple s))) =
        ι (pcurvEntry p m u s) := by
  exact normalForm_pcurv_orbit K ι m u s _

/-- The matrix entry equals detection of the actual universal connection iterate at Fermat. -/
theorem normalForm_fermatSpecialize_iterate {p : ℕ} [Fact p.Prime]
    [NeZero (6 : ZMod p)] (ι : ZMod p →+* K) (m : Fin 36) (u s : Label) :
    normalForm K u (fermatSpecialize K
      ((connection (pderivInt (R := K) (directionIndex m)) (universalF K))^[p]
        (basisSymbol (universalF K) s))) = ι (pcurvEntry p m u s) := by
  rw [fermatSpecialize_iterate]
  exact normalForm_primeIterate K ι m u s

end FermatDetector

section CoordinateGauges

private theorem prod_range_blocks {M : Type*} [CommMonoid M] (f : ℕ → M) (q e : ℕ) :
    (∏ j ∈ Finset.range (q * e), f j) =
      ∏ t ∈ Finset.range e, ∏ j ∈ Finset.range q, f (q * t + j) := by
  induction e with
  | zero => simp
  | succ e ih => rw [Nat.mul_succ, Finset.prod_range_add, Finset.prod_range_succ, ih]

/-- Coordinate gauge at a split prime. -/
def splitCoordGauge (p : ℕ) [Fact p.Prime] (x : ℕ) : ZMod p :=
  ∏ r ∈ Finset.range x, ∏ j ∈ Finset.range (p / 6),
    (((r + 2 + 6 * j : ℕ) : ZMod p) / 6)

/-- Coordinate gauge at an inert prime. -/
def inertCoordGauge (p : ℕ) [Fact p.Prime] (x : ℕ) : ZMod p :=
  ∏ t ∈ Finset.range x, ∏ j ∈ Finset.range ((p + 1) / 6),
    (((t + 1 + 6 * j : ℕ) : ZMod p) / 6)

theorem splitCoordGauge_ne_zero {p : ℕ} [Fact p.Prime]
    (hp : 6 < p) (hs : p ≡ 1 [MOD 6]) {x : ℕ} (hx : x ≤ 4) :
    splitCoordGauge p x ≠ 0 := by
  have hpq : p = 6 * (p / 6) + 1 := by
    have hmod : p % 6 = 1 := hs
    have := Nat.div_add_mod p 6
    omega
  simp only [splitCoordGauge, Finset.prod_ne_zero_iff, Finset.mem_range]
  intro r hr j hj
  apply div_ne_zero _ (six_ne_zero_zmod hp)
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hd
  have hlt : r + 2 + 6 * j < p := by omega
  have hpos : 0 < r + 2 + 6 * j := by omega
  exact (not_le_of_gt hlt) (Nat.le_of_dvd hpos hd)

theorem inertCoordGauge_ne_zero {p : ℕ} [Fact p.Prime]
    (hp : 6 < p) (hi : p ≡ 5 [MOD 6]) {x : ℕ} (hx : x ≤ 4) :
    inertCoordGauge p x ≠ 0 := by
  have hpq : 6 * ((p + 1) / 6) = p + 1 := by
    have hmod : p % 6 = 5 := hi
    omega
  simp only [inertCoordGauge, Finset.prod_ne_zero_iff, Finset.mem_range]
  intro t ht j hj
  apply div_ne_zero _ (six_ne_zero_zmod hp)
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hd
  have hlt : t + 1 + 6 * j < p := by omega
  have hpos : 0 < t + 1 + 6 * j := by omega
  exact (not_le_of_gt hlt) (Nat.le_of_dvd hpos hd)

/-- Split coordinate reduction is exactly the quotient of endpoint gauges. -/
theorem splitCoordGauge_reduction {p : ℕ} [Fact p.Prime]
    (hp : 6 < p) (hs : p ≡ 1 [MOD 6]) {a e : ℕ} (hae : a + e ≤ 4) :
    rowFactor p ((a + p * e) / 6) ((a + p * e) % 6) /
        (6 : ZMod p) ^ ((a + p * e) / 6) =
      splitCoordGauge p (a + e) * (splitCoordGauge p a)⁻¹ := by
  have hpq : p = 6 * (p / 6) + 1 := by
    have hmod : p % 6 = 1 := hs
    have := Nat.div_add_mod p 6
    omega
  have heq : a + p * e = a + e + 6 * ((p / 6) * e) := by
    calc
      a + p * e = a + (6 * (p / 6) + 1) * e := by rw [← hpq]
      _ = _ := by ring
  have hmod : (a + p * e) % 6 = a + e := by
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hdiv : (a + p * e) / 6 = (p / 6) * e := by
    rw [heq, Nat.add_mul_div_left _ _ (by decide : 0 < 6),
      Nat.div_eq_of_lt (by omega), zero_add]
  have hcast : (6 : ZMod p) * (p / 6 : ℕ) = -1 := by
    have h := congrArg (fun n : ℕ ↦ (n : ZMod p)) hpq
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_self] at h
    linear_combination -h
  rw [hmod, hdiv, rowFactor, ite_eq_right (by omega)]
  have hden : (6 : ZMod p) ^ ((p / 6) * e) =
      ∏ _j ∈ Finset.range ((p / 6) * e), (6 : ZMod p) := by simp
  rw [hden, ← Finset.prod_div_distrib, prod_range_blocks]
  have hprod : (∏ t ∈ Finset.range e, ∏ j ∈ Finset.range (p / 6),
      (((a + e + 1 + 6 * ((p / 6) * t + j) : ℕ) : ZMod p) / 6)) =
      ∏ t ∈ Finset.range e, ∏ j ∈ Finset.range (p / 6),
        (((a + t + 2 + 6 * j : ℕ) : ZMod p) / 6) := by
    rw [← Finset.prod_range_reflect (fun t ↦ ∏ j ∈ Finset.range (p / 6),
      (((a + t + 2 + 6 * j : ℕ) : ZMod p) / 6)) e]
    apply Finset.prod_congr rfl
    intro t ht
    apply Finset.prod_congr rfl
    intro j _
    congr 1
    have ht' : t < e := Finset.mem_range.mp ht
    have hr : a + (e - 1 - t) + 2 = a + e + 1 - t := by omega
    rw [hr]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : t ≤ a + e + 1),
      Nat.cast_one, Nat.cast_ofNat]
    linear_combination hcast * (t : ZMod p)
  rw [hprod]
  have hg : splitCoordGauge p (a + e) = splitCoordGauge p a *
      (∏ t ∈ Finset.range e, ∏ j ∈ Finset.range (p / 6),
        (((a + t + 2 + 6 * j : ℕ) : ZMod p) / 6)) :=
    Finset.prod_range_add _ a e
  rw [hg]
  field_simp [splitCoordGauge_ne_zero hp hs (show a ≤ 4 by omega)]

/-- Inert coordinate reduction is exactly the quotient of endpoint gauges. -/
theorem inertCoordGauge_reduction {p : ℕ} [Fact p.Prime]
    (hp : 6 < p) (hi : p ≡ 5 [MOD 6]) {a e : ℕ} (he : e ≤ a) (ha : a ≤ 4) :
    rowFactor p ((a + p * e) / 6) ((a + p * e) % 6) /
        (6 : ZMod p) ^ ((a + p * e) / 6) =
      inertCoordGauge p a * (inertCoordGauge p (a - e))⁻¹ := by
  have hpq : 6 * ((p + 1) / 6) = p + 1 := by
    have hmod : p % 6 = 5 := hi
    omega
  have heq : a + p * e = a - e + 6 * (((p + 1) / 6) * e) := by
    rw [← mul_assoc, hpq, Nat.add_mul, one_mul]
    omega
  have hmod : (a + p * e) % 6 = a - e := by
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hdiv : (a + p * e) / 6 = ((p + 1) / 6) * e := by
    rw [heq, Nat.add_mul_div_left _ _ (by decide : 0 < 6),
      Nat.div_eq_of_lt (by omega), zero_add]
  have hcast : (6 : ZMod p) * ((p + 1) / 6 : ℕ) = 1 := by
    have h := congrArg (fun n : ℕ ↦ (n : ZMod p)) hpq
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      ZMod.natCast_self, zero_add] using h
  rw [hmod, hdiv, rowFactor, ite_eq_right (by omega)]
  have hden : (6 : ZMod p) ^ (((p + 1) / 6) * e) =
      ∏ _j ∈ Finset.range (((p + 1) / 6) * e), (6 : ZMod p) := by simp
  rw [hden, ← Finset.prod_div_distrib, prod_range_blocks]
  have hprod : (∏ t ∈ Finset.range e, ∏ j ∈ Finset.range ((p + 1) / 6),
      (((a - e + 1 + 6 * (((p + 1) / 6) * t + j) : ℕ) : ZMod p) / 6)) =
      ∏ t ∈ Finset.range e, ∏ j ∈ Finset.range ((p + 1) / 6),
        (((a - e + t + 1 + 6 * j : ℕ) : ZMod p) / 6) := by
    apply Finset.prod_congr rfl
    intro t _
    apply Finset.prod_congr rfl
    intro j _
    congr 1
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    linear_combination hcast * (t : ZMod p)
  rw [hprod]
  have hg : inertCoordGauge p a = inertCoordGauge p (a - e) *
      (∏ t ∈ Finset.range e, ∏ j ∈ Finset.range ((p + 1) / 6),
        (((a - e + t + 1 + 6 * j : ℕ) : ZMod p) / 6)) := by
    have ht := Finset.prod_range_add (fun t ↦ ∏ j ∈ Finset.range ((p + 1) / 6),
      (((t + 1 + 6 * j : ℕ) : ZMod p) / 6)) (a - e) e
    simpa only [Nat.sub_add_cancel he, inertCoordGauge] using ht
  rw [hg]
  field_simp [inertCoordGauge_ne_zero hp hi (show a - e ≤ 4 by omega)]

end CoordinateGauges

section OrbitReduction

private theorem orbit_le_four {t a : Tuple} (ht : ∀ i, t i ≤ 4)
    (ha : a ∈ orbitFinset t) : ∀ i, a i ≤ 4 := by
  simp only [orbitFinset, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact ht
  · intro i; fin_cases i <;> exact ht _
  · intro i; fin_cases i <;> exact ht _
  · intro i; fin_cases i <;> exact ht _

private theorem orbit_deg {t a : Tuple} (ha : a ∈ orbitFinset t) :
    totalDeg a = totalDeg t := by
  simp only [orbitFinset, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · rfl
  · simp [totalDeg, sw0]; omega
  · simp [totalDeg, sw1]; omega
  · simp [totalDeg, sw0, sw1]; omega

private def coordProduct {A : Type*} [CommMonoid A] (f : ℕ → A) (t : Tuple) : A :=
  ∏ i : Fin 6, f (t i)

private theorem coordProduct_sw0 {A : Type*} [CommMonoid A] (f : ℕ → A) (t : Tuple) :
    coordProduct f (sw0 t) = coordProduct f t := by
  unfold coordProduct
  apply Fintype.prod_equiv (Equiv.swap (0 : Fin 6) 3)
  intro i
  fin_cases i <;> simp [sw0, Equiv.swap_apply_def]

private theorem coordProduct_sw1 {A : Type*} [CommMonoid A] (f : ℕ → A) (t : Tuple) :
    coordProduct f (sw1 t) = coordProduct f t := by
  unfold coordProduct
  apply Fintype.prod_equiv (Equiv.swap (1 : Fin 6) 4)
  intro i
  fin_cases i <;> simp [sw1, Equiv.swap_apply_def]

private theorem coordProduct_of_mem {A : Type*} [CommMonoid A] (f : ℕ → A)
    {t a : Tuple} (ha : a ∈ orbitFinset t) : coordProduct f a = coordProduct f t := by
  simp only [orbitFinset, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · rfl
  · exact coordProduct_sw0 f t
  · exact coordProduct_sw1 f t
  · rw [coordProduct_sw0, coordProduct_sw1]

def splitValue (p : ℕ) [Fact p.Prime] (t : Tuple) : ZMod p :=
  coordProduct (splitCoordGauge p) t

def inertValue (p : ℕ) [Fact p.Prime] (t : Tuple) : ZMod p :=
  coordProduct (inertCoordGauge p) t

/-- Coordinate gauges are invariant under all six-variable permutations. -/
theorem splitValue_perm (p : ℕ) [Fact p.Prime] (t : Tuple) (σ : Equiv.Perm (Fin 6)) :
    splitValue p (t ∘ σ) = splitValue p t :=
  Equiv.prod_comp σ (fun i ↦ splitCoordGauge p (t i))

theorem inertValue_perm (p : ℕ) [Fact p.Prime] (t : Tuple) (σ : Equiv.Perm (Fin 6)) :
    inertValue p (t ∘ σ) = inertValue p t :=
  Equiv.prod_comp σ (fun i ↦ inertCoordGauge p (t i))

theorem splitValue_ne_zero {p : ℕ} [Fact p.Prime]
    (hp : 6 < p) (hs : p ≡ 1 [MOD 6]) (t : Tuple) (ht : ∀ i, t i ≤ 4) :
    splitValue p t ≠ 0 := by
  unfold splitValue coordProduct
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ splitCoordGauge_ne_zero hp hs (ht i)

theorem inertValue_ne_zero {p : ℕ} [Fact p.Prime]
    (hp : 6 < p) (hi : p ≡ 5 [MOD 6]) (t : Tuple) (ht : ∀ i, t i ≤ 4) :
    inertValue p t ≠ 0 := by
  unfold inertValue coordProduct
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ inertCoordGauge_ne_zero hp hi (ht i)

theorem reducedEntry_split_eq {p : ℕ} [Fact p.Prime]
    (hp : 6 < p) (hs : p ≡ 1 [MOD 6]) (a e out : Tuple)
    (ha : ∀ i, a i ≤ 4) (ho : ∀ i, out i ≤ 4) :
    reducedEntry p a e out =
      if a + e = out then splitValue p out * (splitValue p a)⁻¹ else 0 := by
  classical
  by_cases h : a + e = out
  · rw [ite_eq_left h]
    have hn := (reducedEntry_split hp hs a e out ha ho).mpr (congrFun h)
    have ht := ((reducedEntry_ne_zero_iff hp a e out).mp hn).1
    simp only [reducedEntry, ht, ite_true, splitValue, coordProduct,
      ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have he : a i + e i = out i := congrFun h i
    have ht' : (a i + p * e i) % 6 = out i := congrFun ht i
    simpa only [count, terminal, he, ht'] using
      splitCoordGauge_reduction hp hs (show a i + e i ≤ 4 by rw [he]; exact ho i)
  · rw [ite_eq_right h]
    apply not_ne_iff.mp
    rw [reducedEntry_split hp hs a e out ha ho]
    exact fun he ↦ h (funext he)

theorem reducedEntry_inert_eq {p : ℕ} [Fact p.Prime]
    (hp : 6 < p) (hi : p ≡ 5 [MOD 6]) (a e out : Tuple) (ha : ∀ i, a i ≤ 4) :
    reducedEntry p a e out =
      if out + e = a then inertValue p a * (inertValue p out)⁻¹ else 0 := by
  classical
  by_cases h : out + e = a
  · rw [ite_eq_left h]
    have hn := (reducedEntry_inert hp hi a e out ha).mpr (congrFun h)
    have ht := ((reducedEntry_ne_zero_iff hp a e out).mp hn).1
    simp only [reducedEntry, ht, ite_true, inertValue, coordProduct,
      ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have he : out i + e i = a i := congrFun h i
    have hsub : a i - e i = out i := by omega
    have ht' : (a i + p * e i) % 6 = out i := congrFun ht i
    simpa only [count, terminal, hsub, ht'] using
      inertCoordGauge_reduction hp hi (show e i ≤ a i by omega) (ha i)
  · rw [ite_eq_right h]
    apply not_ne_iff.mp
    rw [reducedEntry_inert hp hi a e out ha]
    exact fun he ↦ h (funext he)

private theorem orbitMult_cast (p : ℕ) [Fact p.Prime] (E X Y : Tuple) :
    (orbitMult E X Y : ZMod p) =
      ∑ a ∈ orbitFinset E, ∑ b ∈ orbitFinset X,
        if a + b = Y then (1 : ZMod p) else 0 := by
  classical
  simp only [orbitMult, Finset.card_eq_sum_ones, Finset.sum_filter,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.product_eq_sprod, Finset.sum_product]

theorem pcurvEntry_split_eq {p : ℕ} [Fact p.Prime]
    (hp : 6 < p) (hs : p ≡ 1 [MOD 6]) (m : Fin 36) (u s : Label) :
    pcurvEntry p m u s = (-1 : ZMod p) ^ p *
      splitValue p (labelTuple u) * (splitValue p (labelTuple s))⁻¹ *
        (orbitMult (E36 m) (labelTuple s) (labelTuple u) : ZMod p) := by
  classical
  rw [pcurvEntry, orbitMult_cast]
  simp only [mul_assoc, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b hb
  rw [reducedEntry_split_eq hp hs b a (labelTuple u)
    (orbit_le_four (labelTuple_le_four s) hb) (labelTuple_le_four u)]
  have hv : splitValue p b = splitValue p (labelTuple s) :=
    coordProduct_of_mem (splitCoordGauge p) hb
  rw [hv, add_comm b a]
  split_ifs <;> ring

private theorem sw0_add (a b : Tuple) : sw0 (a + b) = sw0 a + sw0 b := by
  funext i; fin_cases i <;> rfl

private theorem sw1_add (a b : Tuple) : sw1 (a + b) = sw1 a + sw1 b := by
  funext i; fin_cases i <;> rfl

private theorem orbit_image_sw0 (t : Tuple) : (orbitFinset t).image sw0 = orbitFinset t := by
  ext a
  simp only [orbitFinset, Finset.image_insert, Finset.image_singleton, sw0_sw0,
    Finset.mem_insert, Finset.mem_singleton]
  tauto

private theorem orbit_image_sw1 (t : Tuple) : (orbitFinset t).image sw1 = orbitFinset t := by
  ext a
  simp only [orbitFinset, Finset.image_insert, Finset.image_singleton, sw0_sw1, sw1_sw1,
    Finset.mem_insert, Finset.mem_singleton]
  tauto

private theorem sum_orbit_reindex {A : Type*} [AddCommMonoid A]
    (τ : Tuple → Tuple) (hτ : Function.Involutive τ)
    (ho : ∀ t, (orbitFinset t).image τ = orbitFinset t) (f : Tuple → A) (t : Tuple) :
    (∑ a ∈ orbitFinset t, f (τ a)) = ∑ a ∈ orbitFinset t, f a := by
  rw [← Finset.sum_image hτ.injective.injOn, ho]

private theorem sum_orbit_pair_reindex
    (τ : Tuple → Tuple) (hτ : Function.Involutive τ)
    (ho : ∀ t, (orbitFinset t).image τ = orbitFinset t)
    (f : Tuple → Tuple → ℕ) (E X : Tuple) :
    (∑ a ∈ orbitFinset E, ∑ b ∈ orbitFinset X, f (τ a) (τ b)) =
      ∑ a ∈ orbitFinset E, ∑ b ∈ orbitFinset X, f a b := by
  simp_rw [sum_orbit_reindex τ hτ ho]
  exact sum_orbit_reindex τ hτ ho (fun a ↦ ∑ b ∈ orbitFinset X, f a b) E

private def forwardCount (E X Y : Tuple) : ℕ :=
  ∑ a ∈ orbitFinset E, ∑ b ∈ orbitFinset X, if a + b = Y then 1 else 0

/-- Number of reverse incidences at a fixed representative. -/
def reverseCount (E X Y : Tuple) : ℕ :=
  ∑ a ∈ orbitFinset E, ∑ b ∈ orbitFinset Y, if a + X = b then 1 else 0

private theorem forwardCount_transform
    (τ : Tuple → Tuple) (hτ : Function.Involutive τ)
    (ho : ∀ t, (orbitFinset t).image τ = orbitFinset t)
    (ha : ∀ a b, τ (a + b) = τ a + τ b) (E X Y : Tuple) :
    forwardCount E X (τ Y) = forwardCount E X Y := by
  classical
  unfold forwardCount
  rw [← sum_orbit_pair_reindex τ hτ ho]
  simp only [← ha, hτ.injective.eq_iff]

private theorem reverseCount_transform
    (τ : Tuple → Tuple) (hτ : Function.Involutive τ)
    (ho : ∀ t, (orbitFinset t).image τ = orbitFinset t)
    (ha : ∀ a b, τ (a + b) = τ a + τ b) (E X Y : Tuple) :
    reverseCount E (τ X) Y = reverseCount E X Y := by
  classical
  unfold reverseCount
  rw [← sum_orbit_pair_reindex τ hτ ho]
  simp only [← ha, hτ.injective.eq_iff]

private theorem forwardCount_of_mem (E X : Tuple) {Y y : Tuple}
    (hy : y ∈ orbitFinset Y) : forwardCount E X y = forwardCount E X Y := by
  simp only [orbitFinset, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · rfl
  · exact forwardCount_transform sw0 sw0_sw0 orbit_image_sw0 sw0_add E X Y
  · exact forwardCount_transform sw1 sw1_sw1 orbit_image_sw1 sw1_add E X Y
  · rw [forwardCount_transform sw0 sw0_sw0 orbit_image_sw0 sw0_add,
      forwardCount_transform sw1 sw1_sw1 orbit_image_sw1 sw1_add]

private theorem reverseCount_of_mem (E Y : Tuple) {X x : Tuple}
    (hx : x ∈ orbitFinset X) : reverseCount E x Y = reverseCount E X Y := by
  simp only [orbitFinset, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · rfl
  · exact reverseCount_transform sw0 sw0_sw0 orbit_image_sw0 sw0_add E X Y
  · exact reverseCount_transform sw1 sw1_sw1 orbit_image_sw1 sw1_add E X Y
  · rw [reverseCount_transform sw0 sw0_sw0 orbit_image_sw0 sw0_add,
      reverseCount_transform sw1 sw1_sw1 orbit_image_sw1 sw1_add]

private theorem orbitMult_eq_forwardCount (E X Y : Tuple) :
    orbitMult E X Y = forwardCount E X Y := by
  classical
  simp only [orbitMult, forwardCount, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.product_eq_sprod, Finset.sum_product]

/-- Double counting the triples `a + x = y` gives the reverse orbit-size factor. -/
theorem orbit_size_double_count (E X Y : Tuple) :
    (orbitFinset X).card * reverseCount E X Y =
      (orbitFinset Y).card * orbitMult E X Y := by
  classical
  have hX : (∑ x ∈ orbitFinset X, reverseCount E x Y) =
      (orbitFinset X).card * reverseCount E X Y := by
    calc
      _ = ∑ _x ∈ orbitFinset X, reverseCount E X Y :=
        Finset.sum_congr rfl fun x hx ↦ reverseCount_of_mem E Y hx
      _ = _ := by simp
  have hY : (∑ y ∈ orbitFinset Y, forwardCount E X y) =
      (orbitFinset Y).card * orbitMult E X Y := by
    rw [orbitMult_eq_forwardCount]
    calc
      _ = ∑ _y ∈ orbitFinset Y, forwardCount E X Y :=
        Finset.sum_congr rfl fun y hy ↦ forwardCount_of_mem E X hy
      _ = _ := by simp
  rw [← hX, ← hY]
  unfold reverseCount forwardCount
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := orbitFinset X) (t := orbitFinset Y)]
  rw [Finset.sum_comm]

theorem orbit_card_ne_zero {p : ℕ} [Fact p.Prime] (hp : 6 < p) (t : Tuple) :
    ((orbitFinset t).card : ZMod p) ≠ 0 := by
  have hle : (orbitFinset t).card ≤ 4 := Finset.card_le_four
  have hpos : 0 < (orbitFinset t).card :=
    Finset.card_pos.mpr ⟨t, by simp [orbitFinset]⟩
  intro hz
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
  have := Nat.le_of_dvd hpos hd
  omega

theorem pcurvEntry_inert_count_eq {p : ℕ} [Fact p.Prime]
    (hp : 6 < p) (hi : p ≡ 5 [MOD 6]) (m : Fin 36) (u s : Label) :
    pcurvEntry p m u s = (-1 : ZMod p) ^ p *
      inertValue p (labelTuple s) * (inertValue p (labelTuple u))⁻¹ *
        (reverseCount (E36 m) (labelTuple u) (labelTuple s) : ZMod p) := by
  classical
  simp only [pcurvEntry, reverseCount, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, mul_assoc, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b hb
  rw [reducedEntry_inert_eq hp hi b a (labelTuple u)
    (orbit_le_four (labelTuple_le_four s) hb)]
  have hv : inertValue p b = inertValue p (labelTuple s) :=
    coordProduct_of_mem (inertCoordGauge p) hb
  rw [hv, add_comm (labelTuple u) a]
  split_ifs <;> ring

/-- The reverse diagonal includes the orbit cardinality. -/
def inertGaugeValue (p : ℕ) [Fact p.Prime] (t : Tuple) : ZMod p :=
  (inertValue p t * (orbitFinset t).card)⁻¹

/-- The exact inert entry is diagonally conjugate to transposed orbit multiplication. -/
theorem pcurvEntry_inert_eq {p : ℕ} [Fact p.Prime]
    (hp : 6 < p) (hi : p ≡ 5 [MOD 6]) (m : Fin 36) (u s : Label) :
    pcurvEntry p m u s = (-1 : ZMod p) ^ p *
      inertGaugeValue p (labelTuple u) * (inertGaugeValue p (labelTuple s))⁻¹ *
        (orbitMult (E36 m) (labelTuple u) (labelTuple s) : ZMod p) := by
  have hc := congrArg (fun n : ℕ ↦ (n : ZMod p))
    (orbit_size_double_count (E36 m) (labelTuple u) (labelTuple s))
  simp only [Nat.cast_mul] at hc
  have hr : (reverseCount (E36 m) (labelTuple u) (labelTuple s) : ZMod p) =
      (orbitFinset (labelTuple s)).card *
        (orbitMult (E36 m) (labelTuple u) (labelTuple s) : ZMod p) /
          (orbitFinset (labelTuple u)).card :=
    (eq_div_iff (orbit_card_ne_zero hp (labelTuple u))).mpr (by
      simpa only [mul_comm] using hc)
  rw [pcurvEntry_inert_count_eq hp hi, hr]
  simp only [inertGaugeValue, inv_inv, mul_inv_rev]
  ring

/-- Split orbit gauge as a unit, on tuples in the Fermat box. -/
def splitGauge {p : ℕ} [Fact p.Prime] (hp : 6 < p) (hs : p ≡ 1 [MOD 6])
    (t : Tuple) (ht : ∀ i, t i ≤ 4) : (ZMod p)ˣ :=
  Units.mk0 (splitValue p t) (splitValue_ne_zero hp hs t ht)

/-- Inert orbit gauge as a unit, including the stabilizer correction. -/
def inertGauge {p : ℕ} [Fact p.Prime] (hp : 6 < p) (hi : p ≡ 5 [MOD 6])
    (t : Tuple) (ht : ∀ i, t i ≤ 4) : (ZMod p)ˣ :=
  (Units.mk0 (inertValue p t * (orbitFinset t).card)
    (mul_ne_zero (inertValue_ne_zero hp hi t ht) (orbit_card_ne_zero hp t)))⁻¹

theorem orbitMult_degree {E X Y : Tuple} (h : orbitMult E X Y ≠ 0) :
    totalDeg Y = totalDeg X + totalDeg E := by
  obtain ⟨⟨a, b⟩, hab⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨hab, he⟩ := Finset.mem_filter.mp hab
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
  have hda := orbit_deg ha
  have hdb := orbit_deg hb
  rw [← he]
  simp only [totalDeg, Pi.add_apply] at *
  omega

theorem pcurvEntry_split_zero {p : ℕ} [Fact p.Prime]
    (hp : 6 < p) (hs : p ≡ 1 [MOD 6]) (m : Fin 36) (u s : Label)
    (h : totalDeg (labelTuple u) ≠ totalDeg (labelTuple s) + 6) :
    pcurvEntry p m u s = 0 := by
  have hz : orbitMult (E36 m) (labelTuple s) (labelTuple u) = 0 := by
    by_contra hn
    exact h (by simpa only [E36_deg] using orbitMult_degree hn)
  rw [pcurvEntry_split_eq hp hs, hz, Nat.cast_zero, mul_zero]

theorem pcurvEntry_inert_zero {p : ℕ} [Fact p.Prime]
    (hp : 6 < p) (hi : p ≡ 5 [MOD 6]) (m : Fin 36) (u s : Label)
    (h : totalDeg (labelTuple s) ≠ totalDeg (labelTuple u) + 6) :
    pcurvEntry p m u s = 0 := by
  have hz : orbitMult (E36 m) (labelTuple u) (labelTuple s) = 0 := by
    by_contra hn
    exact h (by simpa only [E36_deg] using orbitMult_degree hn)
  rw [pcurvEntry_inert_eq hp hi, hz, Nat.cast_zero, mul_zero]

end OrbitReduction

section OppositePrimeDichotomy

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime]

/-- The actual normalized prime-iterate matrix on the orbit frame. -/
def pcurvMatrix (ι : ZMod p →+* K) (m : Fin 36) : Matrix Label Label K :=
  fun u s ↦ ι (pcurvEntry p m u s)

def splitUpBlock (ι : ZMod p →+* K) (m : Fin 36) : Matrix (Fin 102) (Fin 33) K :=
  fun b a ↦ pcurvMatrix ι m (.inr (.inl b)) (.inl a)

def splitDnBlock (ι : ZMod p →+* K) (m : Fin 36) : Matrix (Fin 33) (Fin 102) K :=
  fun c b ↦ pcurvMatrix ι m (.inr (.inr c)) (.inr (.inl b))

def inertDnBlock (ι : ZMod p →+* K) (m : Fin 36) : Matrix (Fin 102) (Fin 33) K :=
  fun b c ↦ pcurvMatrix ι m (.inr (.inl b)) (.inr (.inr c))

def inertUpBlock (ι : ZMod p →+* K) (m : Fin 36) : Matrix (Fin 33) (Fin 102) K :=
  fun a b ↦ pcurvMatrix ι m (.inl a) (.inr (.inl b))

/-- Exact forward diagonal gauge for both split blocks. -/
def split_gauge (ι : ZMod p →+* K) (hp : 6 < p) (hs : p ≡ 1 [MOD 6]) :
    ForwardGauge K (splitUpBlock ι) (splitDnBlock ι) where
  dA a := Units.map ι.toMonoidHom (splitGauge hp hs (B6 a) (B6_le_four a))
  dB b := Units.map ι.toMonoidHom (splitGauge hp hs (B12 b) (B12_le_four b))
  dC c := Units.map ι.toMonoidHom (splitGauge hp hs (B18 c) (B18_le_four c))
  sE _ := (-1 : Kˣ) ^ p
  up_eq m b a := by
    have ho : (-1 : K) ^ p = -1 :=
      ((Fact.out : p.Prime).odd_of_ne_two (by omega)).neg_one_pow
    simpa [splitUpBlock, pcurvMatrix, splitGauge, upMult, labelTuple, ho] using
      congrArg ι (pcurvEntry_split_eq hp hs m (.inr (.inl b)) (.inl a))
  dn_eq m c b := by
    have ho : (-1 : K) ^ p = -1 :=
      ((Fact.out : p.Prime).odd_of_ne_two (by omega)).neg_one_pow
    simpa [splitDnBlock, pcurvMatrix, splitGauge, dnMult, labelTuple, ho] using
      congrArg ι (pcurvEntry_split_eq hp hs m (.inr (.inr c)) (.inr (.inl b)))

/-- Exact reverse diagonal gauge, including orbit-cardinality factors. -/
def inert_gauge (ι : ZMod p →+* K) (hp : 6 < p) (hi : p ≡ 5 [MOD 6]) :
    ReverseGauge K (inertDnBlock ι) (inertUpBlock ι) where
  dA a := Units.map ι.toMonoidHom (inertGauge hp hi (B6 a) (B6_le_four a))
  dB b := Units.map ι.toMonoidHom (inertGauge hp hi (B12 b) (B12_le_four b))
  dC c := Units.map ι.toMonoidHom (inertGauge hp hi (B18 c) (B18_le_four c))
  sE _ := (-1 : Kˣ) ^ p
  dn_eq m b c := by
    have ho : (-1 : K) ^ p = -1 :=
      ((Fact.out : p.Prime).odd_of_ne_two (by omega)).neg_one_pow
    simpa [inertDnBlock, pcurvMatrix, inertGauge, inertGaugeValue, dnMult, labelTuple, ho] using
      congrArg ι (pcurvEntry_inert_eq hp hi m (.inr (.inl b)) (.inr (.inr c)))
  up_eq m a b := by
    have ho : (-1 : K) ^ p = -1 :=
      ((Fact.out : p.Prime).odd_of_ne_two (by omega)).neg_one_pow
    simpa [inertUpBlock, pcurvMatrix, inertGauge, inertGaugeValue, upMult, labelTuple, ho] using
      congrArg ι (pcurvEntry_inert_eq hp hi m (.inl a) (.inr (.inl b)))

/-- Coordinate identification with the three-layer space used by strict growth. -/
def totalEquiv (K : Type*) [Field K] : (Label → K) ≃ₗ[K] V K where
  toFun v := (fun a ↦ v (.inl a), fun b ↦ v (.inr (.inl b)), fun c ↦ v (.inr (.inr c)))
  invFun x := Sum.elim x.1 (Sum.elim x.2.1 x.2.2)
  left_inv v := by funext s; rcases s with a | (b | c) <;> rfl
  right_inv x := by rcases x with ⟨a, b, c⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pcurvMatrix_split_blocks (ι : ZMod p →+* K)
    (hp : 6 < p) (hs : p ≡ 1 [MOD 6]) (m : Fin 36) (u s : Label) :
    pcurvMatrix ι m u s = match u, s with
      | .inr (.inl b), .inl a => splitUpBlock ι m b a
      | .inr (.inr c), .inr (.inl b) => splitDnBlock ι m c b
      | _, _ => 0 := by
  rcases u with a | (b | c) <;> rcases s with a' | (b' | c')
  all_goals first
    | rfl
    | change ι (pcurvEntry p m _ _) = 0
      rw [pcurvEntry_split_zero hp hs m _ _ (by
        simp [labelTuple, B6_deg, B12_deg, B18_deg]), map_zero]

theorem pcurvMatrix_inert_blocks (ι : ZMod p →+* K)
    (hp : 6 < p) (hi : p ≡ 5 [MOD 6]) (m : Fin 36) (u s : Label) :
    pcurvMatrix ι m u s = match u, s with
      | .inr (.inl b), .inr (.inr c) => inertDnBlock ι m b c
      | .inl a, .inr (.inl b) => inertUpBlock ι m a b
      | _, _ => 0 := by
  rcases u with a | (b | c) <;> rcases s with a' | (b' | c')
  all_goals first
    | rfl
    | change ι (pcurvEntry p m _ _) = 0
      rw [pcurvEntry_inert_zero hp hi m _ _ (by
        simp [labelTuple, B6_deg, B12_deg, B18_deg]), map_zero]

theorem split_action (ι : ZMod p →+* K) (hp : 6 < p) (hs : p ≡ 1 [MOD 6])
    (m : Fin 36) (v : Label → K) :
    totalEquiv K ((pcurvMatrix ι m).mulVec v) =
      forwardBlock K (splitUpBlock ι m) (splitDnBlock ι m) (totalEquiv K v) := by
  rw [forwardBlock_apply]
  apply Prod.ext
  · funext a
    change (∑ s : Label, pcurvMatrix ι m (.inl a) s * v s) = 0
    simp only [pcurvMatrix_split_blocks ι hp hs, zero_mul, Finset.sum_const_zero]
  · apply Prod.ext
    · funext b
      change (∑ s : Label, pcurvMatrix ι m (.inr (.inl b)) s * v s) =
        ∑ a : Fin 33, splitUpBlock ι m b a * v (.inl a)
      simp only [Fintype.sum_sum_type, pcurvMatrix_split_blocks ι hp hs,
        zero_mul, Finset.sum_const_zero, add_zero]
    · funext c
      change (∑ s : Label, pcurvMatrix ι m (.inr (.inr c)) s * v s) =
        ∑ b : Fin 102, splitDnBlock ι m c b * v (.inr (.inl b))
      simp only [Fintype.sum_sum_type, pcurvMatrix_split_blocks ι hp hs,
        zero_mul, Finset.sum_const_zero, zero_add, add_zero]

private theorem reverseBlock_apply
    (Gdn : Matrix (Fin 102) (Fin 33) K) (Gup : Matrix (Fin 33) (Fin 102) K)
    (x : V K) : reverseBlock K Gdn Gup x =
      (Gup.mulVec x.2.1, Gdn.mulVec x.2.2, 0) := by
  simp [reverseBlock, inB, inA, piC, piB]

theorem inert_action (ι : ZMod p →+* K) (hp : 6 < p) (hi : p ≡ 5 [MOD 6])
    (m : Fin 36) (v : Label → K) :
    totalEquiv K ((pcurvMatrix ι m).mulVec v) =
      reverseBlock K (inertDnBlock ι m) (inertUpBlock ι m) (totalEquiv K v) := by
  rw [reverseBlock_apply]
  apply Prod.ext
  · funext a
    change (∑ s : Label, pcurvMatrix ι m (.inl a) s * v s) =
      ∑ b : Fin 102, inertUpBlock ι m a b * v (.inr (.inl b))
    simp only [Fintype.sum_sum_type, pcurvMatrix_inert_blocks ι hp hi,
      zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  · apply Prod.ext
    · funext b
      change (∑ s : Label, pcurvMatrix ι m (.inr (.inl b)) s * v s) =
        ∑ c : Fin 33, inertDnBlock ι m b c * v (.inr (.inr c))
      simp only [Fintype.sum_sum_type, pcurvMatrix_inert_blocks ι hp hi,
        zero_mul, Finset.sum_const_zero, zero_add]
    · funext c
      change (∑ s : Label, pcurvMatrix ι m (.inr (.inr c)) s * v s) = 0
      simp only [pcurvMatrix_inert_blocks ι hp hi, zero_mul, Finset.sum_const_zero]

theorem split_stable (ι : ZMod p →+* K) (hp : 6 < p) (hs : p ≡ 1 [MOD 6])
    (W : Submodule K (Label → K))
    (hW : ∀ m v, v ∈ W → (pcurvMatrix ι m).mulVec v ∈ W) :
    ForwardStable K (splitUpBlock ι) (splitDnBlock ι)
      (W.map (totalEquiv K).toLinearMap) := by
  rintro m _ ⟨v, hv, rfl⟩
  exact ⟨(pcurvMatrix ι m).mulVec v, hW m v hv, split_action ι hp hs m v⟩

theorem inert_stable (ι : ZMod p →+* K) (hp : 6 < p) (hi : p ≡ 5 [MOD 6])
    (W : Submodule K (Label → K))
    (hW : ∀ m v, v ∈ W → (pcurvMatrix ι m).mulVec v ∈ W) :
    ReverseStable K (inertDnBlock ι) (inertUpBlock ι)
      (W.map (totalEquiv K).toLinearMap) := by
  rintro m _ ⟨v, hv, rfl⟩
  exact ⟨(pcurvMatrix ι m).mulVec v, hW m v hv, inert_action ι hp hi m v⟩

private theorem small_ne_zero (ι : ZMod p →+* K) (hp : 6 < p)
    {n : ℕ} (hn : 0 < n) (hn6 : n ≤ 6) : (n : K) ≠ 0 := by
  rw [← map_natCast ι, map_ne_zero]
  intro h
  have hd := (ZMod.natCast_eq_zero_iff n p).mp h
  have := Nat.le_of_dvd hn hd
  omega

/-- Opposite split and inert prime iterates force the three-layer zero-or-full dichotomy. -/
theorem opposite_prime_dichotomy {L : Type*} [Field L] {q : ℕ} [Fact q.Prime]
    (ι : ZMod p →+* K) (κ : ZMod q →+* L)
    (hp : 6 < p) (hs : p ≡ 1 [MOD 6]) (hq : 6 < q) (hi : q ≡ 5 [MOD 6])
    (W : Submodule K (Label → K)) (W' : Submodule L (Label → L))
    (hW : ∀ m v, v ∈ W → (pcurvMatrix ι m).mulVec v ∈ W)
    (hW' : ∀ m v, v ∈ W' → (pcurvMatrix κ m).mulVec v ∈ W')
    (hA : Module.finrank K ((W.map (totalEquiv K).toLinearMap).map (piA K)) =
      Module.finrank L ((W'.map (totalEquiv L).toLinearMap).map (piA L)))
    (hC : Module.finrank K ((W.map (totalEquiv K).toLinearMap).map (piC K)) =
      Module.finrank L ((W'.map (totalEquiv L).toLinearMap).map (piC L))) :
    (W = ⊥ ∧ W' = ⊥) ∨ (W = ⊤ ∧ W' = ⊤) := by
  have : NeZero (2 : K) := ⟨small_ne_zero ι hp (by decide) (by decide)⟩
  have : NeZero (3 : K) := ⟨small_ne_zero ι hp (by decide) (by decide)⟩
  have : NeZero (5 : K) := ⟨small_ne_zero ι hp (by decide) (by decide)⟩
  have : NeZero (2 : L) := ⟨small_ne_zero κ hq (by decide) (by decide)⟩
  have : NeZero (3 : L) := ⟨small_ne_zero κ hq (by decide) (by decide)⟩
  have : NeZero (5 : L) := ⟨small_ne_zero κ hq (by decide) (by decide)⟩
  have hd := nonsplit_dichotomy_3layer (splitUpBlock ι) (splitDnBlock ι)
    (inertDnBlock κ) (inertUpBlock κ) ⟨split_gauge ι hp hs⟩ ⟨inert_gauge κ hq hi⟩
    (W.map (totalEquiv K).toLinearMap) (W'.map (totalEquiv L).toLinearMap)
    (split_stable ι hp hs W hW) (inert_stable κ hq hi W' hW') hA hC
  simpa only [Submodule.map_eq_bot_iff, Submodule.map_eq_top_iff] using hd

end OppositePrimeDichotomy

end QcrFermatPcurv

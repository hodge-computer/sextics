import Proposal.Descent
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! Differential constants on the generic conic have base denominators. -/
noncomputable section
namespace SymmetricSexticResidual.SheetCalculus
open K5Field MvPolynomial
local instance : Algebra ℤ K4 := Ring.toIntAlgebra K4
local instance : Algebra ℤ K5 := Ring.toIntAlgebra K5

private lemma derivative_drop (p : Poly4) (h : pderiv 3 p ≠ 0) :
    degreeOf 3 (pderiv 3 p) < degreeOf 3 p := by
  have h' : ∀ m ∈ (pderiv 3 p).support, m 3 + 1 ≤ degreeOf 3 p := by
    intro m hm
    have hn : m + Finsupp.single 3 1 ∈ p.support := by
      rw [mem_support_iff] at hm ⊢
      rw [coeff_pderiv] at hm
      exact left_ne_zero_of_mul hm
    simpa using monomial_le_degreeOf 3 hn
  obtain ⟨m,hm⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp h)
  have ht := h' m hm
  have hl : degreeOf 3 (pderiv 3 p) ≤ degreeOf 3 p - 1 :=
    degreeOf_le_iff.mpr (fun i hi => Nat.le_sub_one_of_lt (h' i hi))
  omega

private lemma base_of_fixed (z : K4) (hz : pderiv4_K4 3 z = 0) :
    ∃ p q : Poly4, q ≠ 0 ∧ pderiv 3 q = 0 ∧
      algebraMap Poly4 K4 q * z = algebraMap Poly4 K4 p := by
  let p := IsFractionRing.num Poly4 z
  let q : Poly4 := IsFractionRing.den Poly4 z
  have hq : q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp (IsFractionRing.den Poly4 z).2
  have hr : IsRelPrime q p := (IsFractionRing.num_den_reduced Poly4 z).symm
  let ι := algebraMap Poly4 K4
  have hq' : ι q ≠ 0 := (map_ne_zero_iff ι (IsFractionRing.injective _ _)).mpr hq
  have he : ι q * z = ι p := by
    rw [mul_comm]; exact (div_eq_iff hq').mp (IsFractionRing.mk'_num_den' Poly4 z) |>.symm
  refine ⟨p,q,hq,?_,he⟩
  have hd := congrArg (pderiv4_K4 3) he
  simp only [ι,Derivation.leibniz,pderiv4_K4_map,hz,smul_eq_mul,mul_zero,zero_add] at hd
  have hdv : q ∣ pderiv 3 q := by
    apply hr.dvd_of_dvd_mul_left
    refine ⟨pderiv 3 p,IsFractionRing.injective Poly4 K4 ?_⟩
    rw [map_mul,map_mul,← hd]
    change ι p * _ = ι q * _
    rw [← he,mul_assoc]
  by_contra hn
  have hl := derivative_drop q hn
  obtain ⟨w,hw⟩ := hdv
  have hw' : w ≠ 0 := right_ne_zero_of_mul (hw ▸ hn)
  rw [hw,degreeOf_mul_eq hq hw'] at hl
  omega

private lemma hzero : pderiv (3 : Fin 4) H0_4 = 0 := by
  simp [H0_4,H0_3,poly3ToPoly4,map_ofNat,pderiv_ofNat,pderiv_X]

private lemma hne : H0_4 ≠ 0 := by
  intro h
  exact H0_K_ne_zero (by rw [H0_K,h,map_zero])

/-- A repeated factor of the quadratic radicand divides its constant
term. The same argument absorbs any constant scalar multiplier. -/
private lemma rad_cancel {q d : Poly4} (hd : pderiv 3 d = 0)
    (h : q^2 ∣ d*radPoly4) : q ∣ d*H0_4 := by
  have h₁ : q ∣ d*radPoly4 := dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) h
  obtain ⟨b,hb⟩ := h
  have hr : pderiv 3 radPoly4 = 6 * X 2 * X 3 := by
    simp [radPoly4,Derivation.leibniz,pderiv_ofNat,hzero,smul_eq_mul]; ring
  have h₂ : q ∣ d * (6 * X 2 * X 3) := by
    have he := congrArg (pderiv (3 : Fin 4)) hb
    rw [Derivation.leibniz,hd,hr,Derivation.leibniz,Derivation.leibniz_pow] at he
    simp only [smul_eq_mul,nsmul_eq_mul] at he
    refine ⟨q*pderiv 3 b+2*b*pderiv 3 q,?_⟩
    push_cast at he
    linear_combination he
  obtain ⟨a,ha⟩ := h₁
  obtain ⟨c,hc⟩ := h₂
  refine ⟨a - C (1/2 : ℂ)*X 3*c,?_⟩
  unfold radPoly4 at ha
  have he : (2 : Poly4)*C (1/2 : ℂ) = 1 := by
    rw [show (2 : Poly4) = C (2 : ℂ) from rfl,← map_mul]; norm_num
  linear_combination ha - C (1/2 : ℂ)*X 3*hc + 3*d*X 2*X 3^2*he

private lemma independent {p : Poly4} (hp : pderiv 3 p = 0) : ∃ q, poly3ToPoly4 q = p := by
  have h : 3 ∉ p.vars := by
    rw [mem_vars_iff_degreeOf_ne_zero,not_ne_iff]
    apply Nat.eq_zero_of_le_zero
    rw [degreeOf_le_iff]
    intro m hm
    by_contra! hn
    let n := m - Finsupp.single 3 1
    have he : n + Finsupp.single 3 1 = m := tsub_add_cancel_of_le
      (Finsupp.single_le_iff.mpr hn)
    have hc := coeff_pderiv (i := 3) p n
    rw [hp,he] at hc
    change 0 = _ at hc
    exact mul_ne_zero (mem_support_iff.mp hm) (by exact_mod_cast Nat.succ_ne_zero (n 3)) hc.symm
  let cut : Poly4 →+* Poly3 := eval₂Hom C ![X 0,X 1,X 2,0]
  refine ⟨cut p,?_⟩
  change (poly3ToPoly4.comp cut) p = RingHom.id Poly4 p
  apply hom_congr_vars _ _ rfl
  · ext; simp [cut,poly3ToPoly4]
  · intro j hj _
    fin_cases j <;> first | exact (h hj).elim | simp [cut,poly3ToPoly4]

private lemma b_clear (b : K4)
    (hc : pderiv4_K4 3 (b^2 * algebraMap Poly4 K4 radPoly4) = 0) :
    ∃ (d : Poly3) (p : Poly4), d ≠ 0 ∧
      algebraMap Poly4 K4 (poly3ToPoly4 d) * b = algebraMap Poly4 K4 p := by
  obtain ⟨a,d,hd,hd',he⟩ := base_of_fixed _ hc
  let p := IsFractionRing.num Poly4 b
  let q : Poly4 := IsFractionRing.den Poly4 b
  have hq : q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp (IsFractionRing.den Poly4 b).2
  have hr : IsRelPrime q p := (IsFractionRing.num_den_reduced Poly4 b).symm
  let ι := algebraMap Poly4 K4
  have hq' : ι q ≠ 0 := (map_ne_zero_iff ι (IsFractionRing.injective _ _)).mpr hq
  have hf : ι q * b = ι p := by
    rw [mul_comm]; exact (div_eq_iff hq').mp (IsFractionRing.mk'_num_den' Poly4 b) |>.symm
  have hg : q^2 ∣ d*radPoly4 := by
    apply (show IsRelPrime (q^2) (p^2) from hr.pow_left.pow_right).dvd_of_dvd_mul_left
    refine ⟨a,IsFractionRing.injective Poly4 K4 ?_⟩
    simp only [map_mul,map_pow]
    change ι p ^ 2 * _ = ι q ^ 2 * _
    rw [← hf,← he]
    ring
  obtain ⟨c,hc'⟩ := rad_cancel hd' hg
  obtain ⟨d',he'⟩ := independent (p := d*H0_4)
    (by rw [Derivation.leibniz,hzero,hd',smul_zero,smul_zero,add_zero])
  refine ⟨d',c*p,fun h0 => mul_ne_zero hd hne (by rw [← he',h0,map_zero]),?_⟩
  rw [he',hc',map_mul,map_mul,← hf]
  change ι q * ι c * b = ι c * (ι q * b)
  ring

private lemma split_fixed (a b : K4)
    (h : δ 3 (k4ToK5 a + k4ToK5 b*x_K) = 0) :
    pderiv4_K4 3 a = 0 ∧ pderiv4_K4 3 (b^2 * algebraMap Poly4 K4 radPoly4) = 0 := by
  have h₁ : δ 3 (k4ToK5 b*x_K) = -k4ToK5 (pderiv4_K4 3 a) := by
    rw [map_add,δ_k4] at h
    linear_combination h
  have he : k4ToK5 (b^2 * algebraMap Poly4 K4 radPoly4) =
      -(3*S_K) * (k4ToK5 b * x_K)^2 := by
    have hr : k4ToK5 (algebraMap Poly4 K4 radPoly4) = 3 * T_K * y_K ^ 2 + poly4ToK5 H0_4 := by
      simp only [radPoly4,map_add,map_mul,map_pow,map_ofNat]
      rfl
    rw [map_mul,map_pow,hr]
    linear_combination k4ToK5 b ^ 2 * x_K_sq_relation
  have hd := congrArg (δ 3) he
  rw [δ_k4, (δ 3).leibniz,(δ 3).leibniz_pow,h₁,map_neg,(δ 3).leibniz,
    δ_ofNat,δ_S] at hd
  simp only [smul_eq_mul,nsmul_eq_mul,mul_zero,add_zero,neg_zero,
    show (3 : Fin 4) ≠ 0 by decide,↓reduceIte] at hd
  push_cast at hd
  have hz := k5_linear_indep (pderiv4_K4 3 (b^2 * algebraMap Poly4 K4 radPoly4))
    (-6*S_4*b*pderiv4_K4 3 a) (by
      simp only [map_mul,map_neg,map_ofNat,S_K] at hd ⊢
      linear_combination hd)
  refine ⟨?_,hz.1⟩
  by_cases hb : b = 0
  · subst b
    rw [map_zero,zero_mul,add_zero,δ_k4] at h
    exact k4ToK5.injective (h.trans (map_zero _).symm)
  exact (mul_eq_zero.mp hz.2).resolve_left (mul_ne_zero
    (mul_ne_zero (by norm_num) S_4_ne_zero) hb)

def baseMap : Poly3 →+* K5 := poly4ToK5.comp poly3ToPoly4

lemma baseMap_ne {d : Poly3} (h : d ≠ 0) : baseMap d ≠ 0 :=
  poly4ToK5_ne_zero (fun e => h (poly3ToPoly4_injective (e.trans (map_zero _).symm)))

lemma baseMap_eq (d : Poly3) : toK5 (poly3ToPoly5 d) = baseMap d :=
  toK5_poly4 _

def HasBase (z : K5) : Prop :=
  ∃ (d : Poly3) (p : Poly5), d ≠ 0 ∧ baseMap d * z = toK5 p

lemma HasBase.add {z t : K5} (hz : HasBase z) (ht : HasBase t) : HasBase (z+t) := by
  obtain ⟨d,p,hd,he⟩ := hz
  obtain ⟨e,q,hq,hf⟩ := ht
  refine ⟨d*e, poly3ToPoly5 e * p + poly3ToPoly5 d * q, mul_ne_zero hd hq,?_⟩
  rw [map_mul,map_add,map_mul,map_mul,baseMap_eq,baseMap_eq,← he,← hf]
  ring

lemma HasBase.mul {z t : K5} (hz : HasBase z) (ht : HasBase t) : HasBase (z*t) := by
  obtain ⟨d,p,hd,he⟩ := hz
  obtain ⟨e,q,hq,hf⟩ := ht
  refine ⟨d*e,p*q,mul_ne_zero hd hq,?_⟩
  rw [map_mul,map_mul,← he,← hf]
  ring

lemma polynomial_base (p : Poly5) : HasBase (toK5 p) :=
  ⟨1,p,one_ne_zero,by rw [map_one,one_mul]⟩

lemma fixed_base {z : K5} (h : δ 3 z = 0) : HasBase z := by
  obtain ⟨a,b,rfl⟩ := exists_k4_coeffs z
  obtain ⟨ha,hb⟩ := split_fixed a b h
  obtain ⟨p,d,hd,hd',he⟩ := base_of_fixed _ ha
  obtain ⟨e,hf⟩ := independent hd'
  obtain ⟨f,q,hg,hh⟩ := b_clear b hb
  have hx : HasBase x_K := by
    rw [← show toK5 (X 3) = x_K by simp [toK5]]
    exact polynomial_base _
  apply HasBase.add
  · refine ⟨e,poly4ToPoly5 p,fun hz => hd (by rw [← hf,hz,map_zero]),?_⟩
    rw [toK5_poly4,baseMap,RingHom.comp_apply,hf]
    exact (map_mul k4ToK5 _ _).symm.trans (congrArg k4ToK5 he)
  · refine HasBase.mul ⟨f,poly4ToPoly5 q,hg,?_⟩ hx
    rw [toK5_poly4]
    exact (map_mul k4ToK5 _ _).symm.trans (congrArg k4ToK5 hh)

theorem chart_base {z : K5} (h : z ∈ chartRing) : HasBase z := by
  unfold chartRing at h
  induction h using Subring.closure_induction with
  | mem z hz =>
    rcases hz with hz|hz|hz
    · exact fixed_base hz
    · rw [hz,← show toK5 (X 3) = x_K by simp [toK5]]
      exact polynomial_base _
    · rw [hz,← show toK5 (X 4) = y_K by simp [toK5]]
      exact polynomial_base _
  | zero => exact fixed_base (map_zero _)
  | one => exact fixed_base (δ 3).map_one_eq_zero
  | add _ _ _ _ a b => exact a.add b
  | mul _ _ _ _ a b => exact a.mul b
  | neg _ _ a =>
    obtain ⟨d,p,hd,he⟩ := a
    exact ⟨d,-p,hd,by rw [map_neg,mul_neg,he]⟩

/-- The chart denominator may depend on x. The remaining scalar
denominator uses only S,Q,T, simultaneously in all four components. -/
theorem base_clear (w : Fin 4 → K5) (p : Poly5)
    (h : ∀ i, toK5 p * w i ∈ chartRing) :
    ∃ (d : Poly3) (n : Fin 4 → Poly5), d ≠ 0 ∧
      ∀ i, toK5 (n i) = toK5 (poly3ToPoly5 d * p) * w i := by
  have h' := fun i => chart_base (h i)
  unfold HasBase at h'
  choose b m hb hm using h'
  refine ⟨∏ i, b i, fun i => poly3ToPoly5 (∏ j ∈ Finset.univ.erase i, b j) * m i,
    Finset.prod_ne_zero_iff.mpr (fun i _ => hb i),?_⟩
  intro i
  rw [map_mul,baseMap_eq,← hm,← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i)]
  rw [map_mul toK5,baseMap_eq,map_mul]
  ring

/-- For horizontal clearance, test one binary form at each sheet slope.
No factorization, multiplicity or leading coefficient is required. -/
theorem slope_clear {L : Type*} [Field L] [Algebra K5 L] [FiniteDimensional K5 L]
    {ι : Type*} (s : Finset ι) (a b U V : ι → L)
    (h : ∀ r ∈ s, (∀ k : Fin 4, E_fn k SL QL TL (a r) (b r) (U r) (V r) = 0) ∧
      U r ≠ 0 ∧ V r ≠ 0 ∧ U r ≠ 1 ∧ V r ≠ 1 ∧
      (J_fib SL QL TL (a r) (b r) (U r) (V r)).det ≠ 0 ∧
      (M_abSQ SL QL TL (a r) (b r) (U r) (V r)).det ≠ 0)
    (p : Poly5) (hn : toK5 p ≠ 0) (m : ℕ) (c : ℕ → L) (hc : ∀ j, δL 3 (c j) = 0)
    (hp : ιL (toK5 p) = binaryValue m c (-DX2_of SL QL xL) (DY2_of TL yL))
    (hz : ∀ r ∈ s, binaryValue m c ((V r-1)/(U r-1)) 1 = 0) :
    let u := fun i => ∑ r ∈ s, w_horiz (a r) (b r) (U r) (V r) i
    let w := fun i => (Algebra.normalizedTrace K5 L (ιL (VerticalIdentity.w_V i) + u i) -
      (![0,0,0,y_K * MA_K / H0_K] : Fin 4 → K5) i) / 2
    ∃ (d : Poly3) (n : Fin 4 → Poly5), toK5 (poly3ToPoly5 d * p) ≠ 0 ∧
      ∀ i, toK5 (n i) = toK5 (poly3ToPoly5 d * p) * w i := by
  intro u w
  have hm : ∀ i, toK5 p * w i ∈ chartRing := by
    intro i
    apply descend_mem (toK5 p) u i
    · rw [hp]
      exact binary_mem m c hc
    rw [hp,show u i = ∑ r ∈ s, w_horiz (a r) (b r) (U r) (V r) i from rfl,Finset.mul_sum]
    apply (conicRing L).sum_mem
    intro r hr
    obtain ⟨he,hu,hv,hui,hvi,hj,hm⟩ := h r hr
    exact slope_regular m c hc _ _ _ _ he hu hv hui hvi hj hm (hz r hr) i
  obtain ⟨d,n,hd,he⟩ := base_clear w p hm
  refine ⟨d,n,?_,he⟩
  rw [map_mul,baseMap_eq]
  exact mul_ne_zero (baseMap_ne hd) hn

end SymmetricSexticResidual.SheetCalculus

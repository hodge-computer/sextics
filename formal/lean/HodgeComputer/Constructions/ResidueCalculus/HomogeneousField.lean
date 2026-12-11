import Mathlib.Algebra.GroupWithZero.Associated
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic

/-!
Finite homogeneous-component calculus, homogeneous ideal cancellation at a legal
leading term, denominator replacement, and homogeneous projection of rational
fields. No formal power series or Laurent series occur in this construction.
Prepared with OpenAI ChatGPT assistance for a contribution through GitHub
account `fqlx`.
-/

noncomputable section

namespace ResidueCalculus

section HomogeneousOrder

open MvPolynomial
open scoped BigOperators

variable {R σ : Type*} [CommRing R]

/-- Every monomial has degree at least `n`; the zero polynomial satisfies
this condition for every `n`. -/
def HasOrder (n : ℕ) (p : MvPolynomial σ R) : Prop :=
  ∀ m : σ →₀ ℕ, m.degree < n → p.coeff m = 0

theorem HasOrder.mono {n k : ℕ} {p : MvPolynomial σ R}
    (h : HasOrder n p) (hk : k ≤ n) : HasOrder k p :=
  fun m hm => h m (lt_of_lt_of_le hm hk)

theorem hasOrder_zero (n : ℕ) : HasOrder n (0 : MvPolynomial σ R) := by
  intro m _
  simp

theorem hasOrder_zero_degree (p : MvPolynomial σ R) : HasOrder 0 p := by
  intro m hm
  omega

theorem HasOrder.add {n : ℕ} {p q : MvPolynomial σ R}
    (hp : HasOrder n p) (hq : HasOrder n q) : HasOrder n (p+q) := by
  intro m hm
  simp [hp m hm, hq m hm]

theorem HasOrder.sub {n : ℕ} {p q : MvPolynomial σ R}
    (hp : HasOrder n p) (hq : HasOrder n q) : HasOrder n (p-q) := by
  intro m hm
  simp [hp m hm, hq m hm]

theorem HasOrder.neg {n : ℕ} {p : MvPolynomial σ R}
    (hp : HasOrder n p) : HasOrder n (-p) := by
  intro m hm
  simp [hp m hm]

theorem HasOrder.sum {ι : Type*} (s : Finset ι) {n : ℕ}
    (p : ι → MvPolynomial σ R) (hp : ∀ i ∈ s, HasOrder n (p i)) :
    HasOrder n (∑ i ∈ s, p i) := by
  intro m hm
  simp only [coeff_sum]
  exact Finset.sum_eq_zero fun i hi => hp i hi m hm

theorem HasOrder.mul {n k : ℕ} {p q : MvPolynomial σ R}
    (hp : HasOrder n p) (hq : HasOrder k q) : HasOrder (n+k) (p*q) := by
  classical
  intro m hm
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro a ha
  have he := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp ha)
  simp only [map_add] at he
  by_cases h : a.1.degree < n
  · rw [hp _ h, zero_mul]
  · have h' : a.2.degree < k := by omega
    rw [hq _ h', mul_zero]

theorem HasOrder.pow {n : ℕ} {p : MvPolynomial σ R}
    (hp : HasOrder n p) (k : ℕ) : HasOrder (k*n) (p^k) := by
  induction k with
  | zero => simpa using hasOrder_zero_degree (1 : MvPolynomial σ R)
  | succ k ih =>
    simpa only [pow_succ, Nat.succ_mul] using ih.mul hp

theorem HasOrder.pderiv {n : ℕ} {p : MvPolynomial σ R}
    (hp : HasOrder n p) (i : σ) : HasOrder (n-1) (pderiv i p) := by
  intro m hm
  rw [coeff_pderiv]
  have hd : (m + Finsupp.single i 1).degree < n := by
    simp only [map_add, Finsupp.degree_single]
    omega
  rw [hp _ hd, zero_mul]

theorem isHomogeneous_hasOrder {n : ℕ} {p : MvPolynomial σ R}
    (hp : p.IsHomogeneous n) : HasOrder n p := by
  intro m hm
  exact hp.coeff_eq_zero (ne_of_lt hm)

theorem HasOrder.component_eq_zero {n : ℕ} {p : MvPolynomial σ R}
    (hp : HasOrder n p) {k : ℕ} (hk : k < n) : homogeneousComponent k p = 0 := by
  classical
  ext m
  rw [coeff_homogeneousComponent]
  split_ifs with h
  · exact hp m (h ▸ hk)
  · rfl

theorem hasOrder_of_components_zero {n : ℕ} {p : MvPolynomial σ R}
    (hp : ∀ k < n, homogeneousComponent k p = 0) : HasOrder n p := by
  intro m hm
  have h := congrArg (·.coeff m) (hp m.degree hm)
  simpa [coeff_homogeneousComponent] using h

/-- Multiplication of the first possible homogeneous components. -/
theorem component_mul_initial {n k : ℕ} {p q : MvPolynomial σ R}
    (hp : HasOrder n p) (hq : HasOrder k q) :
    homogeneousComponent (n+k) (p*q) =
      homogeneousComponent n p * homogeneousComponent k q := by
  classical
  ext m
  rw [coeff_homogeneousComponent, coeff_mul, coeff_mul]
  rw [Finset.ite_sum_zero]
  apply Finset.sum_congr rfl
  intro a ha
  have he := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp ha)
  simp only [map_add] at he
  rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
  by_cases h1 : a.1.degree < n
  · simp [hp _ h1, ne_of_lt h1]
  by_cases h2 : a.2.degree < k
  · simp [hq _ h2, ne_of_lt h2]
  by_cases h1' : a.1.degree = n
  · by_cases h2' : a.2.degree = k
    · have hm : m.degree = n+k := by omega
      simp [h1', h2', hm]
    · have hm : m.degree ≠ n+k := by omega
      simp [h2', hm]
  · have hm : m.degree ≠ n+k := by omega
    simp [h1', hm]

theorem pderiv_component (n : ℕ) (p : MvPolynomial σ R) (i : σ) :
    pderiv i (homogeneousComponent (n+1) p) =
      homogeneousComponent n (pderiv i p) := by
  classical
  ext m
  simp only [coeff_pderiv, coeff_homogeneousComponent, map_add,
    Finsupp.degree_single, Nat.add_right_cancel_iff, ite_mul, zero_mul]

theorem component_mul_homogeneous {n : ℕ} {p : MvPolynomial σ R}
    (hp : p.IsHomogeneous n) (k : ℕ) (q : MvPolynomial σ R) :
    homogeneousComponent (n+k) (p*q) = p*homogeneousComponent k q := by
  classical
  induction q using MvPolynomial.induction_on' with
  | monomial m a =>
    have hm : (monomial m a : MvPolynomial σ R).IsHomogeneous m.degree :=
      isHomogeneous_monomial _ rfl
    rw [homogeneousComponent_of_mem (hp.mul hm), homogeneousComponent_of_mem hm]
    simp only [Nat.add_left_cancel_iff]
    split_ifs <;> simp
  | add q r hq hr => simp only [mul_add, map_add, hq, hr]

theorem pderiv_isHomogeneous {n : ℕ} {p : MvPolynomial σ R}
    (hp : p.IsHomogeneous (n+1)) (i : σ) : (pderiv i p).IsHomogeneous n := by
  have h := pderiv_component n p i
  rw [homogeneousComponent_eq_self hp] at h
  rw [h]
  exact homogeneousComponent_isHomogeneous n _

/-- Subtracting the least component raises the order strictly. -/
theorem order_sub_initial {n : ℕ} {p : MvPolynomial σ R}
    (hp : HasOrder n p) : HasOrder (n+1) (homogeneousComponent n p - p) := by
  classical
  intro m hm
  rw [coeff_sub, coeff_homogeneousComponent]
  by_cases h : m.degree = n
  · simp [h]
  · have hlt : m.degree < n := by omega
    simp [h, hp _ hlt]

end HomogeneousOrder

section HomogeneousIdeal

open MvPolynomial
open scoped BigOperators

variable {R σ : Type*} [CommRing R]

theorem component_component (n k : ℕ) (p : MvPolynomial σ R) :
    homogeneousComponent n (homogeneousComponent k p) =
      if n = k then homogeneousComponent k p else 0 :=
  homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous k p)

/-- A homogeneous principal ideal contains every homogeneous component of
each of its elements. This proof uses only a finite decomposition. -/
theorem component_dvd_of_dvd {F p : MvPolynomial σ R} {f : ℕ}
    (hF : F.IsHomogeneous f) (hp : F ∣ p) (n : ℕ) :
    F ∣ homogeneousComponent n p := by
  classical
  obtain ⟨q, rfl⟩ := hp
  rw [← sum_homogeneousComponent q, Finset.mul_sum, map_sum]
  apply Finset.dvd_sum
  intro i _
  rw [homogeneousComponent_of_mem (hF.mul (homogeneousComponent_isHomogeneous i q))]
  split_ifs
  · exact dvd_mul_right F _
  · exact dvd_zero F

/-- Sum of the components of degree strictly below `n`. -/
def truncateBelow (n : ℕ) (p : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ k ∈ Finset.range n, homogeneousComponent k p

theorem component_truncateBelow (n k : ℕ) (p : MvPolynomial σ R) :
    homogeneousComponent k (truncateBelow n p) =
      if k < n then homogeneousComponent k p else 0 := by
  classical
  simp [truncateBelow, component_component]

theorem order_sub_truncateBelow (n : ℕ) (p : MvPolynomial σ R) :
    HasOrder n (p - truncateBelow n p) := by
  apply hasOrder_of_components_zero
  intro k hk
  simp [component_truncateBelow, hk]

theorem component_sub_truncateBelow (n : ℕ) (p : MvPolynomial σ R) :
    homogeneousComponent n (p - truncateBelow n p) = homogeneousComponent n p := by
  simp [component_truncateBelow]

/-- Cancellation of a denominator's legal initial component, proved by
induction over finitely many homogeneous components. -/
theorem component_dvd_of_product {F C B : MvPolynomial σ R} {f c : ℕ}
    (hF : F.IsHomogeneous f) (hprime : Prime F)
    (hC : HasOrder c C) (hlegal : ¬ F ∣ homogeneousComponent c C)
    (n : ℕ)
    (hproduct : ∀ k ≤ n, F ∣ homogeneousComponent (c+k) (C*B)) :
    F ∣ homogeneousComponent n B := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have htrunc : F ∣ truncateBelow n B := by
      apply Finset.dvd_sum
      intro k hk
      have hkn : k < n := Finset.mem_range.mp hk
      exact ih k hkn (fun j hj => hproduct j (le_trans hj (Nat.le_of_lt hkn)))
    have hprod : F ∣ homogeneousComponent (c+n) (C*(B-truncateBelow n B)) := by
      rw [mul_sub, map_sub]
      exact dvd_sub (hproduct n le_rfl)
        (component_dvd_of_dvd hF (dvd_mul_of_dvd_right htrunc C) (c+n))
    rw [component_mul_initial hC (order_sub_truncateBelow n B),
      component_sub_truncateBelow] at hprod
    exact (hprime.dvd_mul.mp hprod).resolve_left hlegal

/-- A polynomial nonzero modulo `F` can be replaced, modulo `F`, by one
whose least homogeneous component is already nonzero modulo `F`. Only the
finitely many preceding homogeneous components are discarded. -/
theorem exists_legal_initial_representative (F p : MvPolynomial σ R)
    (hp : ¬ F ∣ p) :
    ∃ d : ℕ, ∃ q : MvPolynomial σ R,
      F ∣ p-q ∧ HasOrder d q ∧ ¬ F ∣ homogeneousComponent d q := by
  classical
  have hex : ∃ d : ℕ, ¬ F ∣ homogeneousComponent d p := by
    by_contra h
    push Not at h
    apply hp
    rw [← sum_homogeneousComponent p]
    exact Finset.dvd_sum (fun i _ => h i)
  let d := Nat.find hex
  have hfirst : ¬ F ∣ homogeneousComponent d p := Nat.find_spec hex
  have hprevious : ∀ k < d, F ∣ homogeneousComponent k p := by
    intro k hk
    by_contra hbad
    have hmin : d ≤ k := Nat.find_min' hex hbad
    omega
  have htrunc : F ∣ truncateBelow d p := by
    apply Finset.dvd_sum
    intro k hk
    exact hprevious k (Finset.mem_range.mp hk)
  refine ⟨d, p-truncateBelow d p, ?_, order_sub_truncateBelow d p, ?_⟩
  · simpa only [sub_sub_cancel] using htrunc
  · rwa [component_sub_truncateBelow]

/-- Multiplication by a fixed homogeneous normal derivative preserves a
legal initial component and makes its degree positive. -/
theorem legal_initial_mul_homogeneous {F g q : MvPolynomial σ R} {k d : ℕ}
    (hprime : Prime F) (hg : g.IsHomogeneous k) (hglegal : ¬ F ∣ g)
    (hq : HasOrder d q) (hqlegal : ¬ F ∣ homogeneousComponent d q) :
    HasOrder (k+d) (g*q) ∧ ¬ F ∣ homogeneousComponent (k+d) (g*q) := by
  refine ⟨(isHomogeneous_hasOrder hg).mul hq, ?_⟩
  rw [component_mul_initial (isHomogeneous_hasOrder hg) hq,
    homogeneousComponent_eq_self hg]
  intro h
  exact (hprime.dvd_mul.mp h).elim hglegal hqlegal

end HomogeneousIdeal

section HomogeneousField

open MvPolynomial
open scoped BigOperators

variable {R σ : Type*} [CommRing R] [Fintype σ]

def polynomialDirectional (p : MvPolynomial σ R) (N : σ → MvPolynomial σ R) :
    MvPolynomial σ R := ∑ i, N i * pderiv i p

def polynomialDivergence (N : σ → MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ i, pderiv i (N i)

def polynomialDivNum (D : MvPolynomial σ R) (N : σ → MvPolynomial σ R) :
    MvPolynomial σ R := D*polynomialDivergence N - polynomialDirectional D N

theorem polynomialDirectional_mul (p q : MvPolynomial σ R)
    (N : σ → MvPolynomial σ R) :
    polynomialDirectional (p*q) N =
      p*polynomialDirectional q N + q*polynomialDirectional p N := by
  simp only [polynomialDirectional, pderiv_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  conv_rhs => rw [add_comm]
  apply congrArg₂ (·+·) <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

theorem polynomialDirectional_scale (p S : MvPolynomial σ R)
    (N : σ → MvPolynomial σ R) :
    polynomialDirectional p (fun i => S*N i) = S*polynomialDirectional p N := by
  simp only [polynomialDirectional, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem polynomialDivergence_scale (S : MvPolynomial σ R)
    (N : σ → MvPolynomial σ R) :
    polynomialDivergence (fun i => S*N i) =
      polynomialDirectional S N + S*polynomialDivergence N := by
  simp only [polynomialDivergence, polynomialDirectional, pderiv_mul,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The exact identity behind finite geometric-series replacement of a
denominator. The original divergence may be a nonzero multiple of `F`. -/
theorem denominator_replacement_divergence
    (D S H U : MvPolynomial σ R) (N : σ → MvPolynomial σ R)
    (hDS : D*S = H-U) :
    D^2*polynomialDivNum H (fun i => S*N i) =
      H*(H-U)*polynomialDivNum D N -
        D*(H*polynomialDirectional U N - U*polynomialDirectional H N) := by
  have hd := congrArg (fun p => polynomialDirectional p N) hDS
  rw [polynomialDirectional_mul] at hd
  simp only [polynomialDirectional, map_sub,
    mul_sub, Finset.sum_sub_distrib] at hd
  change D*polynomialDirectional S N + S*polynomialDirectional D N =
    polynomialDirectional H N - polynomialDirectional U N at hd
  simp only [polynomialDivNum, polynomialDivergence_scale, polynomialDirectional_scale]
  linear_combination D*H*hd +
    (D*polynomialDivergence N - polynomialDirectional D N)*H*hDS -
    D*polynomialDirectional H N*hDS

theorem order_polynomialDirectional {n : ℕ} {p : MvPolynomial σ R}
    (hp : HasOrder n p) (N : σ → MvPolynomial σ R) :
    HasOrder (n-1) (polynomialDirectional p N) := by
  apply HasOrder.sum
  intro i _
  simpa using (hasOrder_zero_degree (N i)).mul (hp.pderiv i)

/-- Projection of the divergence numerator when the new denominator is
already homogeneous. -/
theorem component_polynomialDivNum {d : ℕ} {H : MvPolynomial σ R}
    (hd : 0 < d) (hH : H.IsHomogeneous d) (N : σ → MvPolynomial σ R) :
    homogeneousComponent (2*d) (polynomialDivNum H N) =
      polynomialDivNum H (fun i => homogeneousComponent (d+1) (N i)) := by
  have hderiv (i : σ) : (pderiv i H).IsHomogeneous (d-1) := by
    apply pderiv_isHomogeneous
    have he : d-1+1 = d := by omega
    simpa only [he] using hH
  simp only [polynomialDivNum, polynomialDivergence, polynomialDirectional, map_sub, map_sum]
  rw [show 2*d = d+d by omega, component_mul_homogeneous hH]
  simp only [map_sum, ← pderiv_component]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (N i), show d+d = (d-1)+(d+1) by omega,
    component_mul_homogeneous (hderiv i)]
  ring

theorem component_polynomialDirectional {f d : ℕ} {F : MvPolynomial σ R}
    (hF : F.IsHomogeneous (f+1)) (N : σ → MvPolynomial σ R) :
    homogeneousComponent (f+d) (polynomialDirectional F N) =
      polynomialDirectional F (fun i => homogeneousComponent d (N i)) := by
  simp only [polynomialDirectional, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (N i), component_mul_homogeneous (pderiv_isHomogeneous hF i)]
  ring

/-- A finite geometric sum; no rational function is integrated here. -/
def finiteInverse (D h : MvPolynomial σ R) (p : ℕ) : MvPolynomial σ R :=
  ∑ i ∈ Finset.range p, h^i * (h-D)^(p-1-i)

omit [Fintype σ] in
theorem finiteInverse_identity (D h : MvPolynomial σ R) (p : ℕ) :
    D*finiteInverse D h p = h^p - (h-D)^p := by
  rw [mul_comm]
  simpa only [finiteInverse, sub_sub_cancel] using geom_sum₂_mul h (h-D) p

/-- A normalized rational field with a legal initial denominator component
has homogeneous polynomial certificate data. The degree estimate is finite:
`p > d+1` suffices, and the new denominator has degree `p*d`.

The hypotheses allow a nonzero divergence quotient `Q`; this is the full
pole-order-one identity, not only its strict variant. -/
theorem homogeneous_data_from_initial_denominator
    [IsDomain R]
    (F A D : MvPolynomial σ R) (N : σ → MvPolynomial σ R) (Q : MvPolynomial σ R)
    (hF : F.IsHomogeneous 6) (hA : A.IsHomogeneous 6) (hprime : Prime F)
    (normal : polynomialDirectional F N = A*D)
    (divergence : polynomialDivNum D N = F*Q)
    (d : ℕ) (hd : 0 < d) (hD : HasOrder d D)
    (hlegal : ¬ F ∣ homogeneousComponent d D)
    (p : ℕ) (hp : d+1 < p) :
    ∃ H : MvPolynomial σ R, ∃ M : σ → MvPolynomial σ R, ∃ Q' : MvPolynomial σ R,
      H ≠ 0 ∧ H.IsHomogeneous (p*d) ∧ (∀ i, (M i).IsHomogeneous (p*d+1)) ∧
      IsRelPrime F H ∧ polynomialDirectional F M = A*H ∧
      polynomialDivNum H M = F*Q' := by
  classical
  let h := homogeneousComponent d D
  let H := h^p
  let U := (h-D)^p
  let S := finiteInverse D h p
  let M : σ → MvPolynomial σ R := fun i => S*N i
  let M' : σ → MvPolynomial σ R := fun i => homogeneousComponent (p*d+1) (M i)
  have hp0 : 0 < p := by omega
  have hpd : 0 < p*d := Nat.mul_pos hp0 hd
  have hh : h.IsHomogeneous d := homogeneousComponent_isHomogeneous d D
  have hH : H.IsHomogeneous (p*d) := by
    simpa only [H, Nat.mul_comm] using hh.pow p
  have hH0 : H ≠ 0 := by
    intro hz
    have hdiv : F ∣ h^p := by
      rw [show h^p = 0 from hz]
      exact dvd_zero F
    exact hlegal (hprime.dvd_of_dvd_pow hdiv)
  have hHlegal : IsRelPrime F H := by
    apply hprime.irreducible.isRelPrime_iff_not_dvd.mpr
    intro hv
    exact hlegal (hprime.dvd_of_dvd_pow hv)
  have hU : HasOrder (p*(d+1)) U := (order_sub_initial hD).pow p
  have hHorder : HasOrder (p*d) H := isHomogeneous_hasOrder hH
  have hDS : D*S = H-U := finiteInverse_identity D h p
  have hnormal : polynomialDirectional F M = A*(H-U) := by
    rw [show M = (fun i => S*N i) from rfl, polynomialDirectional_scale, normal]
    calc
      S*(A*D) = A*(D*S) := by ring
      _ = A*(H-U) := by rw [hDS]
  have hnormal' : polynomialDirectional F M' = A*H := by
    have hhcomp := congrArg (homogeneousComponent (p*d+6)) hnormal
    have hgrade : p*d+6 = 5+(p*d+1) := by omega
    rw [hgrade, component_polynomialDirectional (show F.IsHomogeneous (5+1) from hF)]
      at hhcomp
    have hAU : homogeneousComponent (p*d+6) (A*U) = 0 :=
      ((isHomogeneous_hasOrder hA).mul hU).component_eq_zero (by
        simp only [Nat.mul_add, Nat.mul_one]
        omega)
    have hAH : (A*H).IsHomogeneous (p*d+6) := by
      convert hA.mul hH using 1
      omega
    rw [← hgrade, mul_sub, map_sub, homogeneousComponent_eq_self hAH, hAU, sub_zero]
      at hhcomp
    exact hhcomp
  have herror : HasOrder (2*d+2*(p*d)+1)
      (-D*(H*polynomialDirectional U N-U*polynomialDirectional H N)) := by
    have hleft : HasOrder (p*d+p*(d+1)-1) (H*polynomialDirectional U N) :=
      (hHorder.mul (order_polynomialDirectional hU N)).mono (by omega)
    have hright : HasOrder (p*d+p*(d+1)-1) (U*polynomialDirectional H N) :=
      (hU.mul (order_polynomialDirectional hHorder N)).mono (by omega)
    have h := (hD.neg).mul (hleft.sub hright)
    exact h.mono (by
      simp only [Nat.mul_add, Nat.mul_one]
      omega)
  have hdivreplace := denominator_replacement_divergence D S H U N hDS
  rw [divergence] at hdivreplace
  have hproduct (k : ℕ) (hk : k ≤ 2*(p*d)) :
      F ∣ homogeneousComponent (2*d+k) (D^2*polynomialDivNum H M) := by
    rw [show M = (fun i => S*N i) from rfl, hdivreplace, sub_eq_add_neg, map_add]
    have hzero : homogeneousComponent (2*d+k)
        (-(D*(H*polynomialDirectional U N-U*polynomialDirectional H N))) = 0 := by
      apply HasOrder.component_eq_zero (by simpa only [neg_mul] using herror)
      omega
    rw [hzero, add_zero]
    exact component_dvd_of_dvd hF (dvd_mul_of_dvd_right (dvd_mul_right F Q) _) _
  have hCorder : HasOrder (2*d) (D^2) := by
    simpa only [pow_two, two_mul] using hD.mul hD
  have hClegal : ¬ F ∣ homogeneousComponent (2*d) (D^2) := by
    rw [pow_two, two_mul, component_mul_initial hD hD]
    intro hv
    exact (hprime.dvd_mul.mp hv).elim hlegal hlegal
  have hB := component_dvd_of_product hF hprime hCorder hClegal (2*(p*d)) hproduct
  rw [component_polynomialDivNum hpd hH] at hB
  obtain ⟨Q', hQ'⟩ := hB
  refine ⟨H, M', Q', hH0, hH, ?_, hHlegal, hnormal', hQ'⟩
  intro i
  exact homogeneousComponent_isHomogeneous (p*d+1) (M i)

end HomogeneousField

end ResidueCalculus
end

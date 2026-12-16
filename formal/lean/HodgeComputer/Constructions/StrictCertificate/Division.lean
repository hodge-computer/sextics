import HodgeComputer.Constructions.StrictCertificate.DirectionalOrder

/-!
# Division along a direction

Pseudo-division makes the leading coefficients into multipliers, all
constant in the chosen direction. A least-degree element in the ideal
of two relatively prime polynomials must itself be constant in this
direction.
Prepared with OpenAI Codex.
-/

noncomputable section
namespace StrictCertificate.Division

open StrictCertificate.DirectionalOrder

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
  {d : Derivation k R R} {t g x : R} {n m : ℕ}

structure Fixed (d : Derivation k R R) (x : R) : Prop where
  ne : x ≠ 0
  zero : d x = 0

variable [IsDomain R]

theorem Fixed.one (d : Derivation k R R) : Fixed d 1 := ⟨one_ne_zero, d.map_one_eq_zero⟩

theorem Fixed.mul {y : R} (hx : Fixed d x) (hy : Fixed d y) : Fixed d (x*y) :=
  ⟨mul_ne_zero hx.ne hy.ne, by rw [Derivation.leibniz, hx.zero, hy.zero]; simp⟩

omit [IsDomain R] in
theorem Fixed.degree (hx : Fixed d x) : Degree d x 0 := ⟨hx.ne, hx.zero⟩

variable [CharZero R]

theorem step (ht : Degree d t 1) (hg : Degree d g n) (hx : Bound d x m) (hn : n ≤ m) :
    ∃ a q, Fixed d a ∧ d^[m] (a*x - g*q) = 0 := by
  let y := g*t^(m-n)
  have hy : Degree d y m := by
    simpa [Nat.add_sub_of_le hn] using hg.mul (ht.pow (m-n))
  let a := d^[m] y
  let b := d^[m] x
  refine ⟨a, b*t^(m-n), ⟨hy.top, hy.bound.top⟩, ?_⟩
  rw [show g*(b*t^(m-n)) = b*y by unfold y; ring]
  rw [iter_sub, iter_mul_of_left hy.bound.top, iter_mul_of_left hx.top, mul_comm, sub_self]

theorem remainder_bound (ht : Degree d t 1) (hg : Degree d g n) (hn : 0 < n)
    (hx : Bound d x m) : ∃ a q, Fixed d a ∧ d^[n] (a*x - g*q) = 0 := by
  induction m using Nat.strong_induction_on generalizing x with
  | ind m ih =>
    by_cases hm : m < n
    · refine ⟨1, 0, Fixed.one d, ?_⟩
      rw [one_mul, mul_zero, sub_zero]
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      exact hx.mono (by omega)
    obtain ⟨a, q, ha, hq⟩ := step ht hg hx (by omega)
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    have hlow : Bound d (a*x-g*q) j := by rw [hj] at hq; exact hq
    obtain ⟨b, r, hb, hr⟩ := ih j (by omega) hlow
    exact ⟨b*a, b*q+r, hb.mul ha, by rwa [show b*a*x-g*(b*q+r) = b*(a*x-g*q)-g*r by ring]⟩

theorem remainder (hd : StrictCertificate.DirectionalOrder.Finite d) (ht : Degree d t 1)
    (hg : Degree d g n) (hn : 0 < n) (x : R) :
    ∃ a q, Fixed d a ∧ d^[n] (a*x - g*q) = 0 := by
  obtain ⟨m, hm⟩ := hd x
  exact remainder_bound ht hg hn hm

theorem minimal (hd : StrictCertificate.DirectionalOrder.Finite d) (ht : Degree d t 1)
    {I : Ideal R} (hg : Degree d g n) (hI : g ∈ I) (hn : 0 < n)
    (least : ∀ j, (∃ y ∈ I, Degree d y j) → n ≤ j) (hx : x ∈ I) :
    ∃ a, Fixed d a ∧ g ∣ a*x := by
  obtain ⟨a, q, ha, hq⟩ := remainder hd ht hg hn x
  refine ⟨a, ha, q, sub_eq_zero.mp ?_⟩
  by_contra hz
  obtain ⟨j, hj⟩ := hd.exists_degree hz
  have hl := least j ⟨_, I.sub_mem (I.mul_mem_left a hx) (I.mul_mem_right q hI), hj⟩
  apply hj.top
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [add_comm, Function.iterate_add_apply, hq, iter_zero]

theorem eliminate [DecompositionMonoid R] (hd : StrictCertificate.DirectionalOrder.Finite d)
    (ht : Degree d t 1) {F D : R} (hp : IsRelPrime F D) (hn : D ≠ 0) :
    ∃ a b, Fixed d (a*F+b*D) := by
  classical
  let I := Ideal.span ({F,D} : Set R)
  have hF : F ∈ I := Ideal.subset_span (by simp)
  have hD : D ∈ I := Ideal.subset_span (by simp)
  have hex : ∃ j, ∃ y ∈ I, Degree d y j := by
    obtain ⟨j, hj⟩ := hd.exists_degree hn
    exact ⟨j, D, hD, hj⟩
  obtain ⟨y, hy, hdeg⟩ := Nat.find_spec hex
  have he : Nat.find hex = 0 := by
    by_contra! hne
    have hall {x : R} (hx : x ∈ I) :=
      minimal hd ht hdeg hy (Nat.pos_of_ne_zero hne) (fun _ => Nat.find_min' hex) hx
    obtain ⟨a, ha, h₁⟩ := hall hF
    obtain ⟨b, hb, h₂⟩ := hall hD
    have hyab : y ∣ a*b := by
      obtain ⟨u, v, hu, hv, huv⟩ := exists_dvd_and_dvd_of_dvd_mul h₁
      rw [huv] at h₂ ⊢
      have hvb : v ∣ b := (hp.of_dvd_left hv).dvd_of_dvd_mul_right
        ((dvd_mul_left v u).trans h₂)
      exact mul_dvd_mul hu hvb
    exact hne (Nat.eq_zero_of_le_zero
      (hdeg.le_of_dvd hd (ha.mul hb).degree.bound (ha.mul hb).ne hyab))
  obtain ⟨a, b, h⟩ := Ideal.mem_span_pair.mp hy
  rw [he] at hdeg
  exact ⟨a, b, h.symm ▸ (show Fixed d y from ⟨hdeg.ne, hdeg.bound⟩)⟩

omit [CharZero R] in
theorem fixed_product {ι : Type*} (s : Finset ι) {a : ι → R} (h : ∀ i, Fixed d (a i)) :
    Fixed d (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact Fixed.one d
  | @insert i s hi ih => rw [Finset.prod_insert hi]; exact (h i).mul ih

theorem simultaneous {ι : Type*} [Fintype ι] (hd : StrictCertificate.DirectionalOrder.Finite d)
    (ht : Degree d t 1) (hg : Degree d g n) (hn : 0 < n) (x : ι → R) :
    ∃ a, ∃ r : ι → R, Fixed d a ∧ ∀ i, d^[n] (r i) = 0 ∧ g ∣ r i - a*x i := by
  classical
  choose b q hb hq using fun i => remainder hd ht hg hn (x i)
  let c := fun i => ∏ j ∈ Finset.univ.erase i, b j
  refine ⟨∏ i, b i, fun i => c i * (b i*x i - g*q i), fixed_product _ hb, fun i => ?_⟩
  have hc : Fixed d (c i) := fixed_product _ hb
  have he : ∏ j, b j = c i * b i := (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
  constructor
  · rw [iter_mul_of_left hc.zero, hq, mul_zero]
  · refine ⟨-(c i * q i), ?_⟩
    rw [he]
    ring

end StrictCertificate.Division
end

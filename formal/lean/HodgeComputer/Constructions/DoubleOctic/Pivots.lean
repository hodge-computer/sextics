import HodgeComputer.Constructions.DoubleOctic.Labels

/-!
# Detecting pivots by annihilators

A missing pivot at j gives a dual vector with last nonzero coordinate
j. This lets us use one modular pairing at a time. We need no common
choice of a prime, a row reduction, or a rank comparison across primes.
Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Pivots

noncomputable section

variable {ι K : Type*} [Fintype ι] [Field K]

def First (n : ι → ℕ) (v : ι → K) (i : ι) : Prop :=
  v i ≠ 0 ∧ ∀ j, n j < n i → v j = 0

def Pivot (n : ι → ℕ) (W : Submodule K (ι → K)) (i : ι) : Prop :=
  ∃ v ∈ W, First n v i

def Kills (W : Submodule K (ι → K)) (l : ι → K) : Prop :=
  ∀ v ∈ W, ∑ j, v j * l j = 0

theorem first_exists (n : ι → ℕ) {v : ι → K} (hv : v ≠ 0) : ∃ i, First n v i := by
  classical
  let s := Finset.univ.filter fun i => v i ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨i, hi, hm⟩ := s.exists_min_image n hs
  refine ⟨i, (Finset.mem_filter.mp hi).2, fun j hj => ?_⟩
  by_contra he
  exact hj.not_ge (hm j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩))

theorem pivot_exists (n : ι → ℕ) {W : Submodule K (ι → K)} (h : W ≠ ⊥) :
    ∃ i, Pivot n W i := by
  obtain ⟨v, hv, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨i, hi⟩ := first_exists n hn
  exact ⟨i, v, hv, hi⟩

/-- Projection to coordinates strictly before i. -/
def before (K : Type*) [Field K] (n : ι → ℕ) (i : ι) : (ι → K) →ₗ[K] (ι → K) :=
  LinearMap.pi fun j => if n j < n i then LinearMap.proj j else 0

omit [Fintype ι] in
theorem before_apply (n : ι → ℕ) (i : ι) (v : ι → K) (j : ι) :
    before K n i v j = if n j < n i then v j else 0 := by
  by_cases h : n j < n i <;> simp [before, h]

omit [Fintype ι] in
theorem factor_of_missing {n : ι → ℕ} {W : Submodule K (ι → K)} {i : ι}
    (h : ¬ Pivot n W i) :
    ∃ f : (ι → K) →ₗ[K] K, ∀ v ∈ W, f (before K n i v) = v i := by
  let t := (before K n i).comp W.subtype
  obtain ⟨s, hs⟩ := t.rangeRestrict.exists_rightInverse_of_surjective t.range_rangeRestrict
  let g : LinearMap.range t →ₗ[K] K := (LinearMap.proj i).comp (W.subtype.comp s)
  obtain ⟨f, hf⟩ := g.exists_extend
  refine ⟨f, fun v hv => ?_⟩
  let z := t.rangeRestrict ⟨v, hv⟩
  have he : f (before K n i v) = (s z).val i := LinearMap.congr_fun hf z
  rw [he, ← sub_eq_zero]
  by_contra hn
  refine h ⟨(s z).val - v, W.sub_mem (s z).property hv, hn, ?_⟩
  intro j hj
  have ht : before K n i (s z).val = before K n i v :=
    congrArg Subtype.val (LinearMap.congr_fun hs z)
  have hh := congrFun ht j
  simp only [before_apply, ite_eq_left hj] at hh
  exact sub_eq_zero.mpr hh

theorem dual_of_missing {n : ι → ℕ} {W : Submodule K (ι → K)} {i : ι}
    (h : ¬ Pivot n W i) :
    ∃ l : ι → K, Kills W l ∧ l i = 1 ∧ ∀ j, n i < n j → l j = 0 := by
  classical
  obtain ⟨f, hf⟩ := factor_of_missing h
  let d : (ι → K) →ₗ[K] K := LinearMap.proj i - f.comp (before K n i)
  let b := Pi.basisFun K ι
  have he (j : ι) (hj : n i ≤ n j) : d (b j) = b j i := by
    have hz : before K n i (b j) = 0 := by
      ext k
      rw [before_apply]
      split
      · exact Pi.single_eq_of_ne (by rintro rfl; omega) _
      · rfl
    simp only [d, LinearMap.sub_apply, LinearMap.proj_apply, LinearMap.comp_apply,
      hz, map_zero, sub_zero]
  refine ⟨fun j => d (b j), ?_, ?_, ?_⟩
  · intro v hv
    have ht := congrArg d (b.sum_repr v)
    rw [map_sum] at ht
    simp only [map_smul, smul_eq_mul, b, Pi.basisFun_repr] at ht
    exact ht.trans (sub_eq_zero.mpr (hf v hv).symm)
  · change d (b i) = 1
    rw [he i le_rfl, show b i = Pi.single i 1 from Pi.basisFun_apply _ _ _, Pi.single_eq_same]
  · intro j hj
    change d (b j) = 0
    rw [he j hj.le, show b j = Pi.single j 1 from Pi.basisFun_apply _ _ _]
    exact Pi.single_eq_of_ne (by rintro rfl; omega) _

/-- Eliminate the first entry of a putative vector outside the space,
choosing one with that entry as late as possible. -/
theorem full {n : ι → ℕ} (hn : Function.Injective n) {W : Submodule K (ι → K)}
    (h : ∀ i, Pivot n W i) : W = ⊤ := by
  classical
  apply eq_top_iff.mpr
  intro x _
  by_contra hx
  let s := Finset.univ.filter fun i => ∃ v ∉ W, First n v i
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := first_exists n (v := x) (by rintro rfl; exact hx W.zero_mem)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, hi⟩⟩
  obtain ⟨i, hi, hm⟩ := s.exists_max_image n hs
  obtain ⟨v, hv, _, hz⟩ := (Finset.mem_filter.mp hi).2
  obtain ⟨w, hw, hwi, hwz⟩ := h i
  let y := (v i / w i) • w
  have hy : y ∈ W := W.smul_mem _ hw
  have hne : v - y ∉ W := fun he => hv (by simpa using W.add_mem he hy)
  obtain ⟨j, hj, hjz⟩ := first_exists n (v := v-y) (by
    intro he
    exact hne (he.symm ▸ W.zero_mem))
  have hmem : j ∈ s := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, v-y, hne, hj, hjz⟩
  rcases (hm j hmem).lt_or_eq with hlt | he
  · exact hj (by simp [y, hz j hlt, hwz j hlt])
  · obtain rfl := hn he
    exact hj (by simp [y, div_mul_cancel₀ _ hwi])

end
end DoubleOctic.Pivots

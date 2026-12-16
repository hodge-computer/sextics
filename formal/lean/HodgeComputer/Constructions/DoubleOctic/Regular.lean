import HodgeComputer.Constructions.DoubleOctic.Normal

/-!
# Regularity and the radical of the generic gradient ideal

The linear change of basis intertwines multiplication by seventh
powers with multiplication by the four partials. Thus it transports
a weakly regular sequence and the high degree bound.
Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Regular

open MvPolynomial RingTheory.Sequence DoubleOctic.Normal DoubleOctic.Grading DoubleOctic.Presentation DoubleOctic.Directions
  DoubleOctic.Specializes DoubleOctic.Euler DoubleOctic.Parameters DoubleOctic.Separation
noncomputable section

variable {K L : Type*} [Field K] [Field L]

def small (s : List (Fin 4)) (a : Exp) : Prop := ∀ i ∈ s, a i < 7

def powers (K : Type*) [Field K] (s : List (Fin 4)) : List (Poly K) :=
  s.map (fun i => X i ^ 7)

theorem mem_powers (s : List (Fin 4)) (p : Poly K) :
    p ∈ Ideal.ofList (powers K s) ↔ ∀ a, small s a → p.coeff a = 0 := by
  constructor
  · induction s generalizing p with
    | nil =>
      simp [powers, Ideal.ofList_nil]
      intro h
      simp [h]
    | cons i s ih =>
      rw [powers, List.map_cons, Ideal.ofList_cons, Submodule.mem_sup]
      rintro ⟨y, hy, z, hz, rfl⟩ a ha
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hy
      have h := ih z hz a (fun j hj => ha j (List.mem_cons_of_mem _ hj))
      have hle : ¬ Finsupp.single i 7 ≤ a := by
        rw [Finsupp.single_le_iff]
        exact not_le.mpr (ha i List.mem_cons_self)
      change (X i ^ 7 * q).coeff a + z.coeff a = 0
      rw [h, add_zero, mul_comm, X_pow_eq_monomial, coeff_mul_monomial', ite_eq_right hle]
  · intro h
    rw [p.as_sum]
    apply Ideal.sum_mem
    intro a ha
    have hn : ¬ small s a := fun he => mem_support_iff.mp ha (h a he)
    unfold small at hn
    push Not at hn
    obtain ⟨i, hi, hle⟩ := hn
    have he : Finsupp.single i 7 ≤ a := Finsupp.single_le_iff.mpr hle
    have hx : X i ^ 7 ∈ Ideal.ofList (powers K s) :=
      Ideal.subset_span (List.mem_map.mpr ⟨i, hi, rfl⟩)
    have hm := Ideal.mul_mem_left _ (monomial (a - Finsupp.single i 7) (p.coeff a)) hx
    rwa [← monomial_add_single, tsub_add_cancel_of_le he] at hm

theorem powers_regular (K : Type*) [Field K] (s : List (Fin 4)) (hs : s.Nodup) :
    IsWeaklyRegular (Poly K) (powers K s) := by
  unfold powers
  constructor
  intro i hi
  have hi' : i < s.length := by simpa using hi
  have hni : s[i] ∉ s.take i := by
    intro h
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem h
    rw [List.getElem_take] at e
    obtain rfl := hs.getElem_inj_iff.mp e
    simp at hj
  rw [← List.map_take, List.getElem_map, Ideal.smul_eq_mul, Ideal.mul_top]
  apply (isSMulRegular_on_quot_iff_lsmul_comap_le _ _).mpr
  intro z hz
  change X s[i] ^ 7 * z ∈ Ideal.ofList (powers K (s.take i)) at hz
  rw [mul_comm, mem_powers] at hz
  apply (mem_powers _ _).mpr
  intro a ha
  have h : small (s.take i) (a + Finsupp.single s[i] 7) := by
    intro j hj
    have hne : j ≠ s[i] := by rintro rfl; exact hni hj
    simpa [hne] using ha j hj
  have he := hz _ h
  rwa [X_pow_eq_monomial, coeff_mul_monomial, mul_one] at he

variable [Algebra K L] [CharZero K] (t : Test K L) {f : Poly L}

theorem regular (h : t.Poly f (fermat K)) (hf : Pure octic f) : RegularGradient f := by
  let e := LinearEquiv.ofBijective _ (bijective t h hf)
  let s : List (Fin 4) := [3, 2, 1, 0]
  change IsWeaklyRegular (Poly L) (s.map (fun i => partialD L i f))
  refine (AddEquiv.isWeaklyRegular_congr (e := e.toAddEquiv) ?_).mp
    (powers_regular L s (by decide))
  apply List.forall₂_map_left_iff.mpr
  apply List.forall₂_map_right_iff.mpr
  apply List.forall₂_same.mpr
  intro i _ p
  change changeBasis f (X i ^ 7 * p) = partialD L i f * changeBasis f p
  rw [mul_comm, change_step, mul_comm]

theorem high (h : t.Poly f (fermat K)) (hf : Pure octic f) {g : Grade}
    (hg : 24 < g.1) {p : Poly L} (hp : Pure g p) : p ∈ gradient f := by
  obtain ⟨q, hq, rfl⟩ := homogeneous_preimage t h hf hp
  rw [q.as_sum, map_sum]
  apply Ideal.sum_mem
  intro a ha
  have hb : ∃ i, 7 ≤ a i := by
    by_contra! hc
    rw [← hq.of_mem ha, wt] at hg
    dsimp at hg
    have := hc 0
    have := hc 1
    have := hc 2
    have := hc 3
    omega
  obtain ⟨i, hi⟩ := hb
  have he : Finsupp.single i 7 ≤ a := Finsupp.single_le_iff.mpr hi
  have hm := (gradient f).mul_mem_left
    (changeBasis f (monomial (a - Finsupp.single i 7) (q.coeff a))) (derivative_mem f i)
  rwa [← change_step, ← monomial_add_single, tsub_add_cancel_of_le he] at hm

theorem at_origin (p : Poly L) : zeroEval L (Fin 4) p = p.coeff 0 := by
  have he : (zeroEval L (Fin 4)).toRingHom = constantCoeff := by
    apply ringHom_ext
    · intro c; simp [zeroEval]
    · intro i; simp [zeroEval]
  exact DFunLike.congr_fun he p

theorem radical (h : t.Poly f (fermat K)) (hf : Pure octic f) :
    (gradient f).radical = RingHom.ker (zeroEval L (Fin 4)).toRingHom := by
  apply le_antisymm
  · apply (RingHom.ker_isPrime _).isRadical.radical_le_iff.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change zeroEval L (Fin 4) (partialD L i f) = 0
    rw [at_origin]
    apply hf.partialD i
    fin_cases i <;> simp [octic, varWt, wt]
  · intro p hp
    change zeroEval L (Fin 4) p = 0 at hp
    rw [at_origin] at hp
    rw [p.as_sum]
    apply Ideal.sum_mem
    intro a ha
    refine ⟨25, high t h hf ?_ ((pure_monomial a (p.coeff a)).pow 25)⟩
    have hn : a ≠ 0 := by
      rintro rfl
      exact mem_support_iff.mp ha hp
    have hp : 0 < (wt a).1 := by
      simp only [wt]
      by_contra! hle
      apply hn
      ext i
      fin_cases i <;> simp <;> omega
    change 24 < (25 : ℕ) • (wt a).1
    rw [nsmul_eq_mul]
    omega

end
end DoubleOctic.Regular

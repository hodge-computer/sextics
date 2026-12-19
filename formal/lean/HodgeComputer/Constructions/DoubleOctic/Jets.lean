import HodgeComputer.Constructions.DoubleOctic.Kernel

/-!
# Iterating the parameter connection on normalized symbols

A list of parameter directions gives two computations. The rational
one preserves twisted exactness. The polynomial one only differentiates
coefficients and shifts exponents, with no shift in auxiliary directions.
At the end we reduce once at the normalized Fermat point.
Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Jets

open MvPolynomial DoubleOctic.SeedRelation DoubleOctic.Directions DoubleOctic.Euler DoubleOctic.Twist DoubleOctic.Grading
  DoubleOctic.Presentation DoubleOctic.Rank DoubleOctic.Separation DoubleOctic.OddFrame DoubleOctic.Specializes DoubleOctic.Represent
  DoubleOctic.Normal DoubleOctic.Labels DoubleOctic.Reduction DoubleOctic.Family DoubleOctic.Seed DoubleOctic.Differential DoubleOctic.Slice
  DoubleOctic.Kernel ResidueCalculus DoubleOctic.Projection
noncomputable section

def jet : List Base → Params → Params
  | [], p => p
  | i :: s, p => jet s (pderiv i p)

/-- The vector produced at the special point by an iterated derivative. -/
def moment : List Base → Exp → Params → Vec ℚ
  | [], a, p => atF p • hit a
  | Sum.inl e :: s, a, p =>
      moment s a (pderiv (Sum.inl e) p) - moment s (a + e.val) p
  | Sum.inr i :: s, a, p => moment s a (pderiv (Sum.inr i) p)

variable (K : Type) [Field K] [CharZero K] [Algebra Params K] [IsFractionRing Params K]

def direction (i : Base) : Derivation ℤ K K :=
  extendRingDerivation (P := Params) (partialD ℚ i)

omit [CharZero K] in
theorem direction_map (i : Base) (p : Params) :
    direction K i (algebraMap Params K p) = algebraMap Params K (pderiv i p) :=
  extendRingDerivation_apply (P := Params) (L := K) (partialD ℚ i) p

omit [CharZero K] in
theorem direction_X (i j : Base) :
    direction K i (variableAt K j) = if j = i then 1 else 0 := by
  classical
  rw [variableAt, direction_map]
  by_cases h : j = i
  · subst j; simp
  · simp [pderiv_X_of_ne h, h]

theorem oct_deriv (i : Base) :
    vertical (direction K i) (oct K) =
      Sum.elim (fun e : Oct => monomial e.val 1) (fun _ => 0) i := by
  classical
  have hf : vertical (direction K i) (fermat K) = 0 := by
    rw [← fermat_map (algebraMap ℚ K)]
    exact vertical_map_zero _ (rat_zero _) _
  rw [oct, family, map_add, hf, zero_add]
  change vertical (direction K i) (∑ a : Oct, monomial a.val
    (variableAt K (Sum.inl a : Base))) = _
  rw [map_sum]
  simp only [vertical_monomial, direction_X]
  cases i with
  | inl a =>
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · simp
    · intro b _ hb; simp [hb]
  | inr i => simp

variable (F : Type*) [Field F] [CharZero F] [Algebra (Poly K) F] [IsFractionRing (Poly K) F]

def transport : List Base → F →+ F
  | [] => AddMonoidHom.id F
  | i :: s => (transport s).comp (TwistedDeRham.op (1 / 2 : ℚ) (generic K F) (param F (direction K i)))

omit [CharZero F] [CharZero K] in
theorem transport_exact {x : F} (h : Exact K (generic K F) x) (s : List Base) :
    Exact K (generic K F) (transport K F s x) := by
  induction s generalizing x with
  | nil => exact h
  | cons i s ih => exact ih (h.apply _ (param_dx _))

def term (j : ℕ) (a : Exp) (p : Params) : F :=
  letter (generic K F) j (monomial a (algebraMap Params K p))

theorem step (i : Base) (j : ℕ) (a : Exp) (p : Params) :
    TwistedDeRham.op (1 / 2 : ℚ) (generic K F) (param F (direction K i)) (term K F j a p) =
      term K F j a (pderiv i p) -
        Sum.elim (fun e : Oct => term K F (j+1) (a+e.val) p) (fun _ => 0) i := by
  rw [term, param_letter (H := generic K F) (f := oct K) rfl generic_ne, vertical_monomial, direction_map,
    oct_deriv]
  cases i <;> simp [term]

omit [CharZero F] in
theorem sub {x z : F} {y w : Vec ℚ} (h : Rep (test K) (oct K) False x y 0)
    (h' : Rep (test K) (oct K) False z w 0) :
    Rep (test K) (oct K) False (x - z) (y - w) 0 := by
  have hn := h'.scale ((test K).neg (test K).ones)
  simpa [sub_eq_add_neg] using h.add hn

theorem both (s : List Base) {j : ℕ} {a : Exp} (ha : wt a = pole j) (p : Params) :
    Rep (test K) (oct K) False (transport K F s (term K F j a p)) (moment s a p) 0 := by
  induction s generalizing j a p with
  | nil =>
    have hp := pure_monomial a (algebraMap Params K p)
    rw [ha] at hp
    have hr := DoubleOctic.Reduction.reduce pure_oct (at_zero free)
      (generic_ne (K := K) (F := F)) hp ((test K).poly_monomial a (poly_at K p))
    obtain ⟨c, v, hc, hv, he, _⟩ := hr
    rw [reduce_monomial] at hv
    exact ⟨c, v, hc, hv, he, False.elim⟩
  | cons i s ih =>
    rw [transport, AddMonoidHom.comp_apply, step]
    cases i with
    | inl e =>
      have ha' : wt (a+e.val) = pole (j+1) := by
        rw [wt_add, ha, e.property, pole_step]
      rw [Sum.elim_inl, map_sub, moment]
      exact sub K F (ih ha _) (ih ha' _)
    | inr i =>
      rw [Sum.elim_inr, sub_zero, moment]
      exact ih ha _

/-- Every iterated value of a polynomial relation belongs to the same
rational subspace at the Fermat point. -/
theorem moments_mem (v : Vec Params) (hv : Holds K F (algebraMap Params K ∘ v)) (s : List Base) :
    (∑ a : Frame, moment s a.val (v a)) ∈ space K F := by
  have hr := rep_sum Finset.univ (fun a : Frame => both K F s (level_eq a) (v a))
  apply represented K F hr
  rw [← map_sum]
  apply transport_exact
  unfold Holds at hv
  convert hv using 1
  apply Finset.sum_congr rfl
  intro a _
  exact letter_monomial _ (algebraMap Params K (v a)) a.val

end
end DoubleOctic.Jets

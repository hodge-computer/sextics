import Proposal.DeckNormal

/-!
# The two layers of the weighted Fermat frame

We adapt the DoubleOctic.OddFrame reduction to periods six and four.
The descending factorial has one factor per application of the partial
derivative reduction. It is computed over the integers before taking
its image in a finite prime field.
-/

namespace Deck.OddFrame

open MvPolynomial Module Deck.Grading Deck.Labels DoubleOctic.Directions Deck.Normal
noncomputable section

def pole (j : ℕ) : Grade := (12 * (j : ℤ), 2)

theorem pole_step (j : ℕ) : pole (j+1) = pole j + Deck.Grading.degree := by
  ext <;> simp [pole, Deck.Grading.degree]
  ring

def Small (a : Exp) : Prop := ∀ i, a i < cap i

theorem levels {a : Exp} {j : ℕ} (hw : wt a = pole j) (ha : Small a) : j = 1 ∨ j = 2 := by
  have hd := congrArg Prod.fst hw
  have hp := congrArg Prod.snd hw
  simp only [wt, pole] at hd hp
  have := ha 0
  have := ha 1
  have := ha 2
  have := ha 3
  have := ha 4
  simp [cap] at *
  by_contra! h
  have hy : (a 2 = 0 ∧ a 3 = 0 ∧ a 4 = 0) ∨ (a 2 = 4 ∧ a 3 = 2 ∧ a 4 = 2) := by omega
  rcases hy with ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩ <;> rw [h2, h3, h4] at hp <;> exact (by decide : ¬ _) hp

/-- Reduced exponents in character two and degrees 12 or 24. -/
abbrev Frame := {a : Exp // Small a ∧ (wt a = pole 1 ∨ wt a = pole 2)}

instance : Fintype Frame :=
  Fintype.ofInjective (fun a : Frame => fun i => (⟨a.val i, a.property.1 i⟩ : Fin (cap i)))
    fun _ _ h => Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i))

def level (a : Frame) : ℕ := if wt a.val = pole 1 then 1 else 2

theorem level_eq (a : Frame) : wt a.val = pole (level a) := by
  unfold level
  split
  · assumption
  · exact a.property.2.resolve_left (by assumption)

theorem level_cases (a : Frame) : level a = 1 ∨ level a = 2 := levels (level_eq a) a.property.1

theorem same_pole {j k : ℕ} (h : pole j = pole k) : j = k := by
  have h := congrArg Prod.fst h
  simp [pole] at h
  omega

def pack {j : ℕ} (a : Exp) (hw : wt a = pole j) (ha : Small a) : Frame :=
  ⟨a, ha, Or.imp (fun h => hw.trans (congrArg pole h)) (fun h => hw.trans (congrArg pole h))
    (levels hw ha)⟩

theorem level_pack {j : ℕ} {a : Exp} (hw : wt a = pole j) (ha : Small a) :
    level (pack a hw ha) = j :=
  same_pole ((level_eq _).symm.trans hw)

/-- One factor for every application of the Fermat reduction. -/
def weight (d n : ℕ) : ℕ :=
  if n < d+1 then 1 else (n-d) * weight d (n-(d+1))
termination_by n

theorem weight_low {d n : ℕ} (h : n < d+1) : weight d n = 1 := by
  rw [weight, ite_eq_left h]

theorem weight_step (d n : ℕ) : weight d (n+(d+1)) = (n+1) * weight d n := by
  rw [weight, ite_eq_right (by omega), Nat.add_sub_cancel,
    show n + (d+1) - d = n+1 by omega]

def amplitude (a : Exp) : ℕ := ∏ i, weight (cap i) (a i)

abbrev Vec (K : Type*) := Frame → K

def Hits (a : Exp) (b : Frame) : Prop := ∀ i, a i % period i = b.val i

instance (a : Exp) (b : Frame) : Decidable (Hits a b) := by unfold Hits; infer_instance

def hit (a : Exp) : Vec ℚ := fun b => if Hits a b then (amplitude a : ℚ) else 0

theorem reduced (a : Frame) : hit a.val = Pi.single a 1 := by
  have h (b : Frame) : Hits a.val b ↔ b = a := by
    constructor
    · intro he
      apply Subtype.ext
      ext i
      rw [← he i, period, Nat.mod_eq_of_lt ((a.property.1 i).trans (Nat.lt_succ_self _))]
    · rintro rfl i
      exact Nat.mod_eq_of_lt ((b.property.1 i).trans (Nat.lt_succ_self _))
  have he : amplitude a.val = 1 :=
    Finset.prod_eq_one fun i _ => weight_low ((a.property.1 i).trans (Nat.lt_succ_self _))
  ext b
  simp [hit, h, he, Pi.single_apply]

theorem amplitude_step (a : Exp) (i : Fin 5) :
    amplitude (a + Finsupp.single i (period i)) = (a i + 1) * amplitude a := by
  have h (j : Fin 5) : weight (cap j) ((a + Finsupp.single i (period i) : Exp) j) =
      (if j = i then a i + 1 else 1) * weight (cap j) (a j) := by
    by_cases he : j = i
    · subst j; simp [period, weight_step]
    · simp [he]
  simp only [amplitude, h, Finset.prod_mul_distrib, Fintype.prod_ite_eq']

theorem hit_step (a : Exp) (i : Fin 5) :
    hit (a + Finsupp.single i (period i)) = ((a i : ℚ) + 1) • hit a := by
  have h (b : Frame) : Hits (a + Finsupp.single i (period i)) b ↔ Hits a b := by
    have he (j : Fin 5) : (a + Finsupp.single i (period i) : Exp) j % period j = a j % period j := by
      by_cases hj : j = i
      · subst j; simp
      · simp [hj]
    simp only [Hits, he]
  ext b
  simp [hit, h b, amplitude_step, mul_ite]

def reduceF : Poly ℚ →ₗ[ℚ] Vec ℚ :=
  (basisMonomials (Fin 5) ℚ).constr ℚ hit

theorem reduce_monomial (a : Exp) (c : ℚ) :
    reduceF (monomial a c) = c • hit a := by
  have h : monomial a c = c • basisMonomials (Fin 5) ℚ a := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, reduceF, Basis.constr_basis]

theorem hit_boundary {a : Exp} (i : Fin 5) (h : a i = 0) :
    hit (a + Finsupp.single i (cap i)) = 0 := by
  funext b
  have hn : ¬ Hits (a + Finsupp.single i (cap i)) b := by
    intro he
    have h' := he i
    simp [period, h] at h'
    exact (b.property.1 i).ne h'.symm
  exact ite_eq_right hn

theorem hit_lower (a : Exp) (i : Fin 5) :
    hit (a + Finsupp.single i (cap i)) = (a i : ℚ) • hit (a - Finsupp.single i 1) := by
  by_cases h : a i = 0
  · rw [hit_boundary i h, h, Nat.cast_zero, zero_smul]
  have he : Finsupp.single i 1 ≤ a := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h)
  let b := a - Finsupp.single i 1
  have h' : b + Finsupp.single i 1 = a := tsub_add_cancel_of_le he
  have hi : b i + 1 = a i := by simpa using DFunLike.congr_fun h' i
  have hs : b + Finsupp.single i (period i) = a + Finsupp.single i (cap i) := by
    rw [← h', add_assoc, ← Finsupp.single_add, add_comm 1 (cap i), period]
  have hv := hit_step b i
  rw [hs, ← Nat.cast_add_one, hi] at hv
  exact hv

/-- The specialized reduction respects every normalized Jacobian relation. -/
theorem reduce_lower (B : Poly ℚ) (i : Fin 5) :
    reduceF (B * X i ^ cap i) = reduceF (partialD ℚ i B) := by
  induction B using MvPolynomial.induction_on' with
  | add p q hp hq => rw [add_mul, map_add, map_add (partialD _ _), map_add, hp, hq]
  | monomial a c =>
    change _ = reduceF (pderiv i (monomial a c))
    rw [← monomial_add_single, pderiv_monomial, reduce_monomial, reduce_monomial,
      hit_lower, smul_smul]

end
end Deck.OddFrame

import HodgeComputer.Constructions.DoubleOctic.Normal

/-!
# The 144 reduced odd monomials

At the normalized Fermat polynomial a seventh power is a partial
derivative. Removing eight powers of xᵢ thus multiplies a monomial by
its old exponent minus seven. We compute the reduction in all degrees
over the integers, before reduction at a prime.
Prepared with OpenAI Codex.
-/

namespace DoubleOctic.OddFrame

open MvPolynomial Module DoubleOctic.Grading DoubleOctic.Labels DoubleOctic.Euler DoubleOctic.Directions DoubleOctic.Normal
noncomputable section

def pole (j : ℕ) : Grade := (8 * (j : ℤ), 1)

theorem pole_step (j : ℕ) : pole (j+1) = pole j + DoubleOctic.Presentation.octic := by
  ext <;> simp [pole, DoubleOctic.Presentation.octic]
  ring

def Small (a : Exp) : Prop := ∀ i, a i < 7

theorem levels {a : Exp} {j : ℕ} (hw : wt a = pole j) (ha : Small a) : j = 1 ∨ j = 2 := by
  have hd := congrArg Prod.fst hw
  have hp := congrArg Prod.snd hw
  simp only [wt, pole] at hd hp
  have := ha 0
  have := ha 1
  have := ha 2
  have := ha 3
  have hn : a 2 + a 3 ≠ 0 := by
    intro he
    rw [← Nat.cast_add, he, Nat.cast_zero] at hp
    exact zero_ne_one hp
  have hm : a 2 + a 3 ≠ 12 := by
    intro he
    rw [← Nat.cast_add, he] at hp
    exact (by decide : ((12 : ℕ) : ZMod 2) ≠ 1) hp
  omega

/-- A reduced odd exponent of weight 8 or 16. -/
abbrev Frame := {a : Exp // Small a ∧ (wt a = pole 1 ∨ wt a = pole 2)}

instance : Fintype Frame :=
  Fintype.ofInjective (fun a : Frame => fun i => (⟨a.val i, a.property.1 i⟩ : Fin 7))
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
def weight (n : ℕ) : ℕ :=
  if n < 8 then 1 else (n-7) * weight (n-8)
termination_by n

theorem weight_low {n : ℕ} (h : n < 8) : weight n = 1 := by
  rw [weight, ite_eq_left h]

theorem weight_step (n : ℕ) : weight (n+8) = (n+1) * weight n := by
  rw [weight, ite_eq_right (by omega), Nat.add_sub_cancel,
    show n + 8 - 7 = n+1 by omega]

def amplitude (a : Exp) : ℕ := ∏ i, weight (a i)

abbrev Vec (K : Type*) := Frame → K

def Hits (a : Exp) (b : Frame) : Prop := ∀ i, a i % 8 = b.val i

instance (a : Exp) (b : Frame) : Decidable (Hits a b) := by unfold Hits; infer_instance

def hit (a : Exp) : Vec ℚ := fun b => if Hits a b then (amplitude a : ℚ) else 0

theorem reduced (a : Frame) : hit a.val = Pi.single a 1 := by
  have h (b : Frame) : Hits a.val b ↔ b = a := by
    constructor
    · intro he
      apply Subtype.ext
      ext i
      rw [← he i, Nat.mod_eq_of_lt ((a.property.1 i).trans (by decide))]
    · rintro rfl i
      exact Nat.mod_eq_of_lt ((b.property.1 i).trans (by decide))
  have he : amplitude a.val = 1 :=
    Finset.prod_eq_one fun i _ => weight_low ((a.property.1 i).trans (by decide))
  ext b
  simp [hit, h, he, Pi.single_apply]

theorem amplitude_step (a : Exp) (i : Fin 4) :
    amplitude (a + Finsupp.single i 8) = (a i + 1) * amplitude a := by
  have h (j : Fin 4) : weight ((a + Finsupp.single i 8 : Exp) j) =
      (if j = i then a i + 1 else 1) * weight (a j) := by
    by_cases he : j = i
    · subst j; simp [weight_step]
    · simp [he]
  simp only [amplitude, h, Finset.prod_mul_distrib, Fintype.prod_ite_eq']

theorem hit_step (a : Exp) (i : Fin 4) :
    hit (a + Finsupp.single i 8) = ((a i : ℚ) + 1) • hit a := by
  have h (b : Frame) : Hits (a + Finsupp.single i 8) b ↔ Hits a b := by
    have he (j : Fin 4) : (a + Finsupp.single i 8 : Exp) j % 8 = a j % 8 := by
      by_cases hj : j = i
      · subst j; simp
      · simp [hj]
    simp only [Hits, he]
  ext b
  simp [hit, h b, amplitude_step, mul_ite]

def reduceF : Poly ℚ →ₗ[ℚ] Vec ℚ :=
  (basisMonomials (Fin 4) ℚ).constr ℚ hit

theorem reduce_monomial (a : Exp) (c : ℚ) :
    reduceF (monomial a c) = c • hit a := by
  have h : monomial a c = c • basisMonomials (Fin 4) ℚ a := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, reduceF, Basis.constr_basis]

theorem hit_seven {a : Exp} (i : Fin 4) (h : a i = 0) :
    hit (a + Finsupp.single i 7) = 0 := by
  funext b
  have hn : ¬ Hits (a + Finsupp.single i 7) b := by
    intro he
    have h' := he i
    simp [h] at h'
    exact (b.property.1 i).ne h'.symm
  exact ite_eq_right hn

theorem hit_lower (a : Exp) (i : Fin 4) :
    hit (a + Finsupp.single i 7) = (a i : ℚ) • hit (a - Finsupp.single i 1) := by
  by_cases h : a i = 0
  · rw [hit_seven i h, h, Nat.cast_zero, zero_smul]
  have he : Finsupp.single i 1 ≤ a := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h)
  let b := a - Finsupp.single i 1
  have h' : b + Finsupp.single i 1 = a := tsub_add_cancel_of_le he
  have hi : b i + 1 = a i := by simpa using DFunLike.congr_fun h' i
  have hs : b + Finsupp.single i 8 = a + Finsupp.single i 7 := by
    rw [← h', add_assoc, ← Finsupp.single_add]
  have hv := hit_step b i
  rw [hs, ← Nat.cast_add_one, hi] at hv
  exact hv

/-- The specialized reduction respects every normalized Jacobian relation. -/
theorem reduce_lower (B : Poly ℚ) (i : Fin 4) :
    reduceF (B * X i ^ 7) = reduceF (partialD ℚ i B) := by
  induction B using MvPolynomial.induction_on' with
  | add p q hp hq => rw [add_mul, map_add, map_add (partialD _ _), map_add, hp, hq]
  | monomial a c =>
    change _ = reduceF (pderiv i (monomial a c))
    rw [← monomial_add_single, pderiv_monomial, reduce_monomial, reduce_monomial,
      hit_lower, smul_smul]

end
end DoubleOctic.OddFrame

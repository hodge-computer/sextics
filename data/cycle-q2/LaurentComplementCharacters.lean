import Proposal.LaurentTopLinear
import Proposal.GeometricHodgeTwistDehom
import Mathlib.Data.ZMod.Basic

/-!
# Exact complementary monomials and their order-three characters

Elaborated with Lean 4.36.0 and independently replayed by leanchecker against
the pinned aa6b96f development environment. This is not a full certificate check.

This is an explicit linear equivalence between the all-negative Laurent
coordinates of O(-n) and the nonnegative normal coordinates of O(n).  It is
coordinate duality, not yet an assertion that the native multiplication trace
is perfect.  The latter must include the moving cubic coefficients.

The character calculation is on the original homogeneous exponents.  In
particular it retains the twist frame and does not incorrectly treat the
dehomogenized x0-chart cubic coefficients as invariant.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2LaurentComplementCharacters

open CycleQ2HodgeTwistCech CycleQ2HodgeTwistLinear

def complementarySlot (j : Fin 3) : Fin 3 := ⟨2 - j.val, by omega⟩

@[simp] theorem complementarySlot_involutive (j : Fin 3) :
    complementarySlot (complementarySlot j) = j := by
  apply Fin.ext
  have hj := j.isLt
  simp only [complementarySlot]
  omega

def complementaryExponent (e : Exp) : Exp := fun i => -e i - 1

@[simp] theorem complementaryExponent_involutive (e : Exp) :
    complementaryExponent (complementaryExponent e) = e := by
  funext i
  simp [complementaryExponent]

def exponentComplement : Exp ≃ Exp where
  toFun := complementaryExponent
  invFun := complementaryExponent
  left_inv := complementaryExponent_involutive
  right_inv := complementaryExponent_involutive

theorem complementary_degree (t : ℤ) (j : Fin 3) (e : Exp)
    (h : (∑ i, e i) + 2 * (j.val : ℤ) = t) :
    (∑ i, complementaryExponent e i) +
      2 * ((complementarySlot j).val : ℤ) = -t := by
  have hj := j.isLt
  rw [Fin.sum_univ_four] at h ⊢
  simp only [complementaryExponent, complementarySlot]
  omega

/-- A degree-n polynomial normal monomial has a unique complementary
all-negative degree-minus-n monomial, including the reversed w power. -/
theorem allowed_complement_iff (t : ℤ) (j : Fin 3) (e : Exp) :
    Allowed t ∅ j e ↔
      Allowed (-t) Finset.univ (complementarySlot j) (complementaryExponent e) ∧
        AllNegative (complementaryExponent e) := by
  constructor
  · intro he
    refine ⟨⟨complementary_degree t j e he.1, ?_⟩, ?_⟩
    · intro i hi
      exact Finset.mem_univ i
    · intro i
      have hi : ¬ e i < 0 := by
        intro h
        simpa using he.2 i h
      dsimp [complementaryExponent]
      omega
  · rintro ⟨he, hn⟩
    constructor
    · have hd := complementary_degree (-t) (complementarySlot j)
        (complementaryExponent e) he.1
      simpa only [complementarySlot_involutive,
        complementaryExponent_involutive, neg_neg] using hd
    · intro i hi
      have hh := hn i
      dsimp [complementaryExponent] at hh
      omega

variable {R : Type*} [CommRing R]

def complementNormal (p : NormalForm R) : NormalForm R := fun j =>
  Finsupp.domCongr exponentComplement (p (complementarySlot j))

@[simp] theorem complementNormal_coefficient (p : NormalForm R)
    (j : Fin 3) (e : Exp) :
    complementNormal p j e = p (complementarySlot j) (complementaryExponent e) := rfl

@[simp] theorem complementNormal_involutive (p : NormalForm R) :
    complementNormal (complementNormal p) = p := by
  funext j
  ext e
  simp only [complementNormal_coefficient, complementarySlot_involutive,
    complementaryExponent_involutive]

def complementNormalLinear : NormalForm R →ₗ[R] NormalForm R where
  toFun := complementNormal
  map_add' := by
    intro p q
    funext j
    ext e
    rfl
  map_smul' := by
    intro a p
    funext j
    ext e
    rfl

/-- Read the complementary positive coefficients of an actual all-negative
Laurent normal form. -/
def negativeToPositive (t : ℤ) : Negative R (-t) →ₗ[R] sections R t ∅ where
  toFun p := ⟨complementNormal p.val.val, by
    intro j e he
    change p.val.val (complementarySlot j) (complementaryExponent e) = 0
    by_contra hn
    exact he ((allowed_complement_iff t j e).mpr
      ⟨⟨nonzero_coefficient_degree p.val _ _ hn,
          fun i hi => Finset.mem_univ i⟩,
        negative_nonzero_coefficient p _ _ hn⟩)⟩
  map_add' := by
    intro p q
    apply Subtype.ext
    exact complementNormalLinear.map_add _ _
  map_smul' := by
    intro a p
    apply Subtype.ext
    exact complementNormalLinear.map_smul a p.val.val

def positiveTopComplement (t : ℤ) (p : sections R t ∅) : Top R (-t) :=
  ⟨complementNormal p.val, by
    intro j e he
    change p.val (complementarySlot j) (complementaryExponent e) = 0
    apply p.property
    intro hp
    have hh := (allowed_complement_iff t (complementarySlot j)
      (complementaryExponent e)).mp hp
    exact he (by simpa only [complementarySlot_involutive,
      complementaryExponent_involutive] using hh.1)⟩

theorem positiveTopComplement_negative (t : ℤ) (p : sections R t ∅) :
    negativePart (positiveTopComplement t p) = positiveTopComplement t p := by
  classical
  apply Subtype.ext
  ext j e
  by_cases he : AllNegative e
  · simp [negativePart, Finsupp.filter_apply, he]
  · have hz : (positiveTopComplement t p).val j e = 0 := by
      change p.val (complementarySlot j) (complementaryExponent e) = 0
      apply p.property
      intro hp
      have hh := (allowed_complement_iff t (complementarySlot j)
        (complementaryExponent e)).mp hp
      exact he (by simpa only [complementaryExponent_involutive] using hh.2)
    simp [negativePart, Finsupp.filter_apply, he, hz]

def positiveToNegative (t : ℤ) : sections R t ∅ →ₗ[R] Negative R (-t) where
  toFun p := ⟨positiveTopComplement t p,
    ⟨positiveTopComplement t p, positiveTopComplement_negative t p⟩⟩
  map_add' := by
    intro p q
    apply Subtype.ext
    apply Subtype.ext
    exact complementNormalLinear.map_add _ _
  map_smul' := by
    intro a p
    apply Subtype.ext
    apply Subtype.ext
    exact complementNormalLinear.map_smul a p.val

/-- Exact coefficient duality on the existing Laurent section modules. -/
def complementaryCoordinates (t : ℤ) :
    Negative R (-t) ≃ₗ[R] sections R t ∅ where
  toFun := negativeToPositive t
  invFun := positiveToNegative t
  left_inv := by
    intro p
    apply Subtype.ext
    apply Subtype.ext
    exact complementNormal_involutive p.val.val
  right_inv := by
    intro p
    apply Subtype.ext
    exact complementNormal_involutive p.val
  map_add' := (negativeToPositive t).map_add
  map_smul' := (negativeToPositive t).map_smul

/-- The original homogeneous character of x^e w^j; w has character zero. -/
def character (e : Exp) : ZMod 3 :=
  2 * (e 0 : ZMod 3) + 2 * (e 1 : ZMod 3) + (e 2 : ZMod 3)

theorem complementary_character (e : Exp) :
    character (complementaryExponent e) = 1 - character e := by
  unfold character complementaryExponent
  push_cast
  have hthree : (3 : ZMod 3) = 0 := by decide
  linear_combination -2 * hthree

theorem complementary_character_zero_iff (e : Exp) :
    character (complementaryExponent e) = 0 ↔ character e = 1 := by
  rw [complementary_character, sub_eq_zero]
  exact eq_comm

/-- Thus the fixed all-negative coordinates correspond to character-one
positive coordinates, before any Jacobian relation is imposed. -/
theorem fixed_support_iff_character_one (t : ℤ) (p : Negative R (-t)) :
    (∀ j e, character e ≠ 0 → p.val.val j e = 0) ↔
    (∀ j e, character e ≠ 1 →
      (complementaryCoordinates t p).val j e = 0) := by
  constructor
  · intro hp j e he
    change p.val.val (complementarySlot j) (complementaryExponent e) = 0
    apply hp
    exact fun h => he ((complementary_character_zero_iff e).mp h)
  · intro hp j e he
    have hchar : character (complementaryExponent e) ≠ 1 := by
      rw [complementary_character]
      intro h
      apply he
      linear_combination -h
    have hh := hp (complementarySlot j) (complementaryExponent e) hchar
    change p.val.val (complementarySlot (complementarySlot j))
      (complementaryExponent (complementaryExponent e)) = 0 at hh
    simpa only [complementarySlot_involutive, complementaryExponent_involutive] using hh

end CycleQ2LaurentComplementCharacters

#print axioms CycleQ2LaurentComplementCharacters.complementaryCoordinates
#print axioms CycleQ2LaurentComplementCharacters.complementary_character
#print axioms CycleQ2LaurentComplementCharacters.fixed_support_iff_character_one

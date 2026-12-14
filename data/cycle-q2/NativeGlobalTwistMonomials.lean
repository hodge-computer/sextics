import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.Tactic
import Proposal.LaurentTopLinear
import Proposal.GeometricHodgeTwistDehom
import Mathlib.Data.ZMod.Basic
import Proposal.GeometricHodgeTwistTorus
import Proposal.NativeGlobalPolynomialSections
import Proposal.NativeGlobalTwistPairing

/-!
# Separation of negative twist classes by complementary monomials

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-!
## Highest-slot power-basis coefficient calculation

The functional is explicitly b.coord 2, and the only structural hypothesis
is that the given basis is 1,w,w². This is the identical coefficient and
power-basis condition used by the native localized cubic. The native comparison appears below.
No cubic root relation, separability, or abstract nondegeneracy is assumed.
-/

noncomputable section

namespace CycleQ2CubicHighestSlotSeparation

open Module

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (b : Basis (Fin 3) A B) (w : B) (hw : ∀ j, b j = w^j.val)

/-- The actual second basis coordinate; no trace functional is postulated. -/
def coefficientTwo : B →ₗ[A] A := b.coord 2

/-- The literal three-term power expansion. -/
def powerNormal (a : Fin 3 → A) : B :=
  algebraMap A B (a 0) + algebraMap A B (a 1) * w +
    algebraMap A B (a 2) * w^2

include hw

theorem powerNormal_sum (a : Fin 3 → A) :
    powerNormal w a = ∑ j, a j • b j := by
  simp only [powerNormal, Fin.sum_univ_three, hw, Algebra.smul_def,
    pow_zero, pow_one, mul_one, Fin.val_zero, Fin.val_one,
    show (2 : Fin 3).val = 2 from rfl]

theorem powerNormal_repr (x : B) :
    powerNormal w (fun j => b.repr x j) = x := by
  rw [powerNormal_sum b w hw]
  exact b.sum_repr x

theorem repr_powerNormal (a : Fin 3 → A) (j : Fin 3) :
    b.repr (powerNormal w a) j = a j := by
  classical
  rw [powerNormal_sum b w hw]
  simp [map_sum, map_smul, Basis.repr_self, Finsupp.single_apply]

theorem coefficientTwo_powerNormal (a : Fin 3 → A) :
    coefficientTwo b (powerNormal w a) = a 2 :=
  repr_powerNormal b w hw a 2

theorem coefficientTwo_root : coefficientTwo b w = 0 := by
  have ht := coefficientTwo_powerNormal b w hw ![0,1,0]
  simpa [powerNormal] using ht

theorem coefficientTwo_square : coefficientTwo b (w^2) = 1 := by
  have ht := coefficientTwo_powerNormal b w hw ![0,0,1]
  simpa [powerNormal] using ht

/-- A triangular coefficient calculation; unlike a full dual-basis formula,
this does not use the cubic root relation at all. -/
theorem top_complementaryPower_normal (a : Fin 3 → A) (j : Fin 3)
    (ha : ∀ i : Fin 3, j.val < i.val → a i = 0) :
    coefficientTwo b (w^(2 - j.val) * powerNormal w a) = a j := by
  fin_cases j
  · have h1 := ha 1 (by decide)
    have h2 := ha 2 (by decide)
    have hm : w^2 * powerNormal w a = a 0 • w^2 := by
      simp [powerNormal, h1, h2, Algebra.smul_def, mul_comm]
    change coefficientTwo b (w^2 * powerNormal w a) = a 0
    rw [hm, map_smul, coefficientTwo_square b w hw]
    simp
  · have h2 := ha 2 (by decide)
    have hm : w * powerNormal w a = a 0 • w + a 1 • w^2 := by
      simp only [powerNormal, h2, map_zero, zero_mul, add_zero, Algebra.smul_def]
      ring
    change coefficientTwo b (w^1 * powerNormal w a) = a 1
    rw [pow_one, hm, map_add, map_smul, map_smul,
      coefficientTwo_root b w hw, coefficientTwo_square b w hw]
    simp
  · change coefficientTwo b (w^0 * powerNormal w a) = a 2
    rw [pow_zero, one_mul, coefficientTwo_powerNormal b w hw]

theorem top_complementaryPower (x : B) (j : Fin 3)
    (hx : ∀ i : Fin 3, j.val < i.val → b.repr x i = 0) :
    coefficientTwo b (w^(2 - j.val) * x) = b.repr x j := by
  conv_lhs => rw [← powerNormal_repr b w hw x]
  exact top_complementaryPower_normal b w hw (fun i => b.repr x i) j hx

theorem top_scalar_complementaryPower (a : A) (x : B) (j : Fin 3)
    (hx : ∀ i : Fin 3, j.val < i.val → b.repr x i = 0) :
    coefficientTwo b ((algebraMap A B a * w^(2 - j.val)) * x) = a * b.repr x j := by
  rw [mul_assoc]
  rw [← Algebra.smul_def, map_smul, top_complementaryPower b w hw x j hx]
  rfl

omit hw in
theorem highest_nonzero_slot (x : B) (hx : x ≠ 0) :
    ∃ j : Fin 3, b.repr x j ≠ 0 ∧
      ∀ i : Fin 3, j.val < i.val → b.repr x i = 0 := by
  by_cases h2 : b.repr x 2 = 0
  · by_cases h1 : b.repr x 1 = 0
    · have h0 : b.repr x 0 ≠ 0 := by
        intro h0
        apply hx
        apply b.repr.injective
        ext i
        fin_cases i <;> simp [h0, h1, h2]
      refine ⟨0, h0, ?_⟩
      intro i hi
      fin_cases i
      · change (0 : ℕ) < 0 at hi
        omega
      · exact h1
      · exact h2
    · refine ⟨1, h1, ?_⟩
      intro i hi
      fin_cases i
      · change (1 : ℕ) < 0 at hi
        omega
      · change (1 : ℕ) < 1 at hi
        omega
      · exact h2
  · refine ⟨2, h2, ?_⟩
    intro i hi
    have := i.isLt
    change 2 < i.val at hi
    omega

theorem exists_complementaryPower_detects (x : B) (hx : x ≠ 0) :
    ∃ j : Fin 3, coefficientTwo b (w^(2 - j.val) * x) ≠ 0 := by
  obtain ⟨j, hj, hupper⟩ := highest_nonzero_slot b x hx
  refine ⟨j, ?_⟩
  rw [top_complementaryPower b w hw x j hupper]
  exact hj

end CycleQ2CubicHighestSlotSeparation

end

/-!
## Exact complementary monomials and their order-three characters

This is an explicit linear equivalence between the all-negative Laurent
coordinates of O(-n) and the nonnegative normal coordinates of O(n).  It is
coordinate duality, not yet an assertion that the native multiplication trace
is perfect.  The latter must include the moving cubic coefficients.

The character calculation is on the original homogeneous exponents.  In
particular it retains the twist frame and does not incorrectly treat the
dehomogenized x0-chart cubic coefficients as invariant.
-/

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

end

/-!
## Highest-slot separation in the actual localized monic cubic

The underlying algebra is in the small Mathlib-only CubicHighestSlotAlgebra
module. These declarations instantiate its concrete b.coord 2 coefficient
with the original native topCoefficient and original localized power basis.
-/

noncomputable section

namespace CycleQ2TorusCubicTrace

open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (vertexCoefficient)

variable {R : Type} [CommRing R] [Nontrivial R]
    (φ : CoeffRing →+* R) (i : Fin 4) (h : IsUnit (φ vertexCoefficient))
    (S : Finset (Fin 3))

/-- Highest-slot separation in the original moving localized cubic. -/
theorem native_top_complementaryPower (x : Cubic φ i h S) (j : Fin 3)
    (hx : ∀ l : Fin 3, j.val < l.val → (powerBasis φ i h S).repr x l = 0) :
    topCoefficient φ i h S ((root φ i h S)^(2 - j.val) * x) =
      (powerBasis φ i h S).repr x j :=
  CycleQ2CubicHighestSlotSeparation.top_complementaryPower
    (powerBasis φ i h S) (root φ i h S) (powerBasis_apply φ i h S) x j hx

theorem native_top_scalar_complementaryPower (a : Coefficients (R := R) S)
    (x : Cubic φ i h S) (j : Fin 3)
    (hx : ∀ l : Fin 3, j.val < l.val → (powerBasis φ i h S).repr x l = 0) :
    topCoefficient φ i h S
        ((algebraMap (Coefficients (R := R) S) (Cubic φ i h S) a *
          (root φ i h S)^(2 - j.val)) * x) =
      a * (powerBasis φ i h S).repr x j :=
  CycleQ2CubicHighestSlotSeparation.top_scalar_complementaryPower
    (powerBasis φ i h S) (root φ i h S) (powerBasis_apply φ i h S) a x j hx

end CycleQ2TorusCubicTrace

end

/-!
## Actual global monomials detect all-negative native twist sections

Verification status and exact-source receipts are recorded in the checkpoint manifest.

The complementary monomial is realized by the original global gluing
equivalence. Its image in the original localized cubic is computed from the
original homogeneous Laurent coordinates. Thus the detector is an actual
global section and its value is the actual multiplication/residue pairing.
-/

noncomputable section

namespace CycleQ2NativeGlobalTwistMonomials

open AlgebraicGeometry CategoryTheory Module MvPolynomial
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold vertexCoefficient)
open CycleQ2HodgeThreefoldTwist (twist)
open CycleQ2SeedSectionSheafLocal (moduleRes)
open CycleQ2HodgeTwistAnchor (torus)
open CycleQ2HodgeTwistTorusChart (globalSections nativeLaurentSections)
open CycleQ2HodgeTwistCoordinates (nativeTopCoordinates)
open CycleQ2HodgeTwistCech
open CycleQ2HodgeTwistDehom
open CycleQ2HodgeTwistLocalization
open CycleQ2HodgeTwistLinear
open CycleQ2LaurentComplementCharacters
open CycleQ2SeedCechLocalization
open CycleQ2TorusCubicTrace (Coefficients Cubic powerBasis powerBasis_apply root
  topCoefficient residueTrace native_top_scalar_complementaryPower)
open CycleQ2NativeTwistCoordinatesLinear
open CycleQ2NativeTorusCubicTraceBridge
open CycleQ2NativeGlobalTwistPairing

variable {R : Type} [CommRing R]

/-- One actual homogeneous normal monomial in the original section module. -/
def monomialSection (t : ℤ) (S : Finset Vertex) (j : Fin 3) (e : Exp)
    (he : Allowed t S j e) : sections R t S := by
  classical
  refine ⟨fun l => if l = j then Finsupp.single e 1 else 0, ?_⟩
  intro l f hf
  by_cases hl : l = j
  · subst l
    by_cases hef : e = f
    · subst f
      exact False.elim (hf he)
    · simp [hef]
  · simp [hl]

@[simp] theorem monomialSection_val (t : ℤ) (S : Finset Vertex)
    (j : Fin 3) (e : Exp) (he : Allowed t S j e) (l : Fin 3) :
    (monomialSection (R := R) t S j e he).val l =
      if l = j then Finsupp.single e 1 else 0 := rfl

theorem intersectionCoordinates_slot_zero (i : Vertex) (S : Finset Vertex)
    (hi : i ∈ S) (t : ℤ) (p : sections R t S) (j : Fin 3)
    (hp : p.val j = 0) : intersectionCoordinates R i S t hi p j = 0 := by
  apply (localizationOffset R i S).injective
  change localizationOffset R i S
      ((localizationOffset R i S).symm (chartCoordinates t i S hi p j)) =
    localizationOffset R i S 0
  rw [AddEquiv.apply_symm_apply, map_zero]
  change Finsupp.domCongr (exponentEquiv t j i S hi)
      ((p.val j).subtypeDomain (Allowed t S j)) = 0
  rw [hp]
  simp

/-- In the full native torus, the coefficient of a homogeneous monomial is
exactly the corresponding Laurent monomial in the three base coordinates. -/
theorem monomialSection_laurent (t : ℤ) (j : Fin 3) (e : Exp)
    (he : Allowed t Finset.univ j e) :
    localizationToLaurent R fullInverted
        (intersectionCoordinates R 0 Finset.univ t (Finset.mem_univ 0)
          (monomialSection t Finset.univ j e he) j) =
      T R (fun q => e ((0 : Vertex).succAbove q)) := by
  apply AddMonoidAlgebra.coeff_injective
  ext b
  let E := exponentEquiv t j 0 Finset.univ (Finset.mem_univ 0)
  let d := E.symm ⟨b, fun q hq => Finset.mem_univ _⟩
  have hd : (fun q => d.val ((0 : Vertex).succAbove q)) = b := by
    exact congrArg Subtype.val (E.apply_symm_apply ⟨b, fun q hq => Finset.mem_univ _⟩)
  have hc := intersectionCoordinates_allowed_coeff
    0 Finset.univ (Finset.mem_univ 0) t
      (monomialSection (R := R) t Finset.univ j e he) j d.val d.property
  rw [hd] at hc
  rw [hc]
  have heq : e = d.val ↔ (fun q => e ((0 : Vertex).succAbove q)) = b := by
    constructor
    · intro h
      simpa only [h] using hd
    · intro h
      have hh : E ⟨e, he⟩ = E d := Subtype.ext (h.trans hd.symm)
      exact congrArg Subtype.val (E.injective hh)
  simp only [monomialSection_val, ite_true, T,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp only [heq]

def monomialCoefficient (t : ℤ) (j : Fin 3) (e : Exp)
    (he : Allowed t Finset.univ j e) : Coefficients (R := R) fullInverted :=
  intersectionCoordinates R 0 Finset.univ t (Finset.mem_univ 0)
    (monomialSection t Finset.univ j e he) j

theorem monomialCoefficient_laurent (t : ℤ) (j : Fin 3) (e : Exp)
    (he : Allowed t Finset.univ j e) :
    localizationToLaurent R fullInverted (monomialCoefficient t j e he) =
      T R (fun q => e ((0 : Vertex).succAbove q)) :=
  monomialSection_laurent t j e he

private theorem fullAllowed {n : ℤ} {j : Fin 3} {e : Exp}
    (he : Allowed n ∅ j e) : Allowed n Finset.univ j e :=
  ⟨he.1, fun i _ => Finset.mem_univ i⟩

variable [Nontrivial R] (φ : CoeffRing →+* R) (h : IsUnit (φ vertexCoefficient))

/-- The polynomial normal monomial is glued to an actual global twist section. -/
def globalMonomial (n : ℤ) (j : Fin 3) (e : Exp) (he : Allowed n ∅ j e) :
    Γ(twist φ n,⊤) :=
  (globalSections φ h n).symm (monomialSection n ∅ j e he)

theorem globalMonomial_coordinates (n : ℤ) (j : Fin 3) (e : Exp)
    (he : Allowed n ∅ j e) :
    torusCoordinates φ h n
        (moduleRes (twist φ n) le_top (globalMonomial φ h n j e he)) =
      monomialSection n Finset.univ j e (fullAllowed he) := by
  rw [torusCoordinates_global]
  simp only [globalMonomial, AddEquiv.apply_symm_apply]
  rfl

/-- The detector made by actual sheaf gluing and the section of the actual
homogeneous polynomial are the same on the original common torus. -/
theorem globalMonomial_torus_homogeneous (n : ℕ) (j : Fin 3) (e : Exp)
    (he : Allowed (n : ℤ) ∅ j e) :
    moduleRes (twist φ (n : ℤ)) le_top (globalMonomial φ h n j e he) =
      CycleQ2HodgeThreefoldTwist.homogeneousSection φ
        (CycleQ2GeometricHodgeThreefold.quotient φ (monomialPolynomial (R := R) j e))
        (CycleQ2GeometricHodgeThreefold.quotient_mem_grade φ _
          (monomialPolynomial_homogeneous n j e he)) (torus φ) := by
  classical
  apply (CycleQ2HodgeThreefoldTwist.chartFrame φ n 0 (torus φ)
    (CycleQ2HodgeTwistAnchor.torus_le φ 0)).injective
  rw [torusCoordinates_frame φ h n _, globalMonomial_coordinates,
    CycleQ2HodgeThreefoldTwist.homogeneousSection_coordinate]
  rw [← CycleQ2WeightedChartTransition.evaluate_eq_normalized φ 0 (torus φ)
    (CycleQ2HodgeTwistAnchor.torus_le φ 0) _ (monomialPolynomial_homogeneous n j e he)]
  change CycleQ2HodgeTwistMonomials.evaluate φ (torus φ)
      (CycleQ2HodgeTwistAnchor.torus_le φ) (CycleQ2HodgeTwistAnchor.commonCoefficient φ) 0
      (monomialSection (R := R) n Finset.univ j e (fullAllowed he)).val =
    CycleQ2WeightedChartTransition.evaluateAlg φ 0 (torus φ)
      (CycleQ2HodgeTwistAnchor.torus_le φ 0) (monomialPolynomial (R := R) j e)
  rw [monomialPolynomial_evaluate φ j e he]
  unfold CycleQ2HodgeTwistMonomials.evaluate
  rw [Finset.sum_eq_single j]
  · simp only [monomialSection_val, ite_true, Finsupp.sum_single_index,
      map_zero, zero_mul, map_one, one_mul]
  · intro l _ hl
    simp only [monomialSection_val, ite_eq_right hl, Finsupp.sum_zero_index]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

/-- The actual global section has the prescribed coefficient times the
prescribed root power in the original localized cubic. -/
theorem globalMonomial_cubic (n : ℤ) (j : Fin 3) (e : Exp)
    (he : Allowed n ∅ j e) :
    nativeToCubic φ h n
        (moduleRes (twist φ n) le_top (globalMonomial φ h n j e he)) =
      algebraMap (Coefficients (R := R) fullInverted) (Cubic φ 0 h fullInverted)
          (monomialCoefficient n j e (fullAllowed he)) *
        (root φ 0 h fullInverted)^j.val := by
  let b := powerBasis φ 0 h fullInverted
  let x := nativeToCubic φ h n
    (moduleRes (twist φ n) le_top (globalMonomial φ h n j e he))
  let a := monomialCoefficient (R := R) n j e (fullAllowed he)
  have hx (l : Fin 3) : b.repr x l = if l = j then a else 0 := by
    change (powerBasis φ 0 h fullInverted).repr x l = _
    dsimp only [x]
    rw [nativeToCubic_coordinates, globalMonomial_coordinates]
    by_cases hl : l = j
    · subst l
      simp only [ite_true]
      rfl
    · rw [ite_eq_right hl]
      exact intersectionCoordinates_slot_zero 0 Finset.univ (Finset.mem_univ 0)
        n _ l (by simp only [monomialSection_val, ite_eq_right hl])
  calc
    x = ∑ l : Fin 3, b.repr x l • b l := (b.sum_repr x).symm
    _ = a • b j := by
      classical
      rw [Finset.sum_eq_single j]
      · rw [hx]
        simp only [ite_true]
      · intro l _ hl
        rw [hx, ite_eq_right hl]
        exact zero_smul (Coefficients (R := R) fullInverted) (b l)
      · intro hj
        exact (hj (Finset.mem_univ j)).elim
    _ = _ := by
      rw [show b j = (root φ 0 h fullInverted)^j.val from powerBasis_apply φ 0 h fullInverted j]
      exact Algebra.smul_def a _

private theorem highest_slot {A : Type*} [Zero A] (a : Fin 3 → A) (ha : a ≠ 0) :
    ∃ j : Fin 3, a j ≠ 0 ∧ ∀ l : Fin 3, j.val < l.val → a l = 0 := by
  by_cases h2 : a 2 = 0
  · by_cases h1 : a 1 = 0
    · have h0 : a 0 ≠ 0 := by
        intro h0
        apply ha
        funext l
        fin_cases l
        · exact h0
        · exact h1
        · exact h2
      refine ⟨0, h0, ?_⟩
      intro l hl
      fin_cases l
      · change (0 : ℕ) < 0 at hl
        omega
      · exact h1
      · exact h2
    · refine ⟨1, h1, ?_⟩
      intro l hl
      fin_cases l
      · change (1 : ℕ) < 0 at hl
        omega
      · change (1 : ℕ) < 1 at hl
        omega
      · exact h2
  · refine ⟨2, h2, ?_⟩
    intro l hl
    have := l.isLt
    change 2 < l.val at hl
    omega

/-- Every nonzero all-negative class is detected by a concrete actual global
complementary monomial, under the original native product/residue trace. -/
theorem canonicalNegative_monomial_detects (n : ℤ) (q : Negative R (-n)) (hq : q ≠ 0) :
    ∃ (j : Fin 3) (e : Exp) (he : Allowed n ∅ j e),
      globalPairedSection φ h n (globalMonomial φ h n j e he)
        ((torusCoordinates φ h (-n)).symm q.val) ≠ 0 := by
  have hraw : q.val.val ≠ 0 := by
    intro hz
    apply hq
    apply Subtype.ext
    apply Subtype.ext
    exact hz
  obtain ⟨j, hj, hupper⟩ := highest_slot q.val.val hraw
  have he : ∃ e : Exp, q.val.val j e ≠ 0 := by
    by_contra! he
    apply hj
    ext e
    exact he e
  obtain ⟨e, hcoeff⟩ := he
  have ha : Allowed (-n) Finset.univ j e := by
    by_contra hbad
    exact hcoeff (q.val.property j e hbad)
  have hn := negative_nonzero_coefficient q j e hcoeff
  have hp : Allowed n ∅ (complementarySlot j) (complementaryExponent e) := by
    apply (allowed_complement_iff n (complementarySlot j) (complementaryExponent e)).mpr
    simpa only [complementarySlot_involutive, complementaryExponent_involutive] using
      And.intro ha hn
  have hx (l : Fin 3) (hl : j.val < l.val) :
      (powerBasis φ 0 h fullInverted).repr
        (nativeToCubic φ h (-n) ((torusCoordinates φ h (-n)).symm q.val)) l = 0 := by
    rw [nativeToCubic_coordinates, AddEquiv.apply_symm_apply]
    exact intersectionCoordinates_slot_zero 0 Finset.univ (Finset.mem_univ 0)
      (-n) q.val l (hupper l hl)
  refine ⟨complementarySlot j, complementaryExponent e, hp, ?_⟩
  rw [globalPairedSection_cubic, globalMonomial_cubic]
  change (localizationToLaurent R fullInverted
      (topCoefficient φ 0 h fullInverted
        ((algebraMap (Coefficients (R := R) fullInverted) (Cubic φ 0 h fullInverted)
            (monomialCoefficient n (complementarySlot j) (complementaryExponent e)
              (fullAllowed hp)) * (root φ 0 h fullInverted)^(2 - j.val)) *
          nativeToCubic φ h (-n) ((torusCoordinates φ h (-n)).symm q.val)))).coeff
        (fun _ => -1) ≠ 0
  rw [native_top_scalar_complementaryPower φ 0 h fullInverted _ _ j hx]
  have heq : (fun _ : Fin 3 => (-1 : ℤ)) -
      (fun l => complementaryExponent e ((0 : Vertex).succAbove l)) =
        fun l => e ((0 : Vertex).succAbove l) := by
    funext l
    change -1 - (-e ((0 : Vertex).succAbove l) - 1) = e ((0 : Vertex).succAbove l)
    omega
  suffices heval : (localizationToLaurent R fullInverted
      (monomialCoefficient n (complementarySlot j) (complementaryExponent e)
        (fullAllowed hp) *
        (powerBasis φ 0 h fullInverted).repr
          (nativeToCubic φ h (-n) ((torusCoordinates φ h (-n)).symm q.val)) j)).coeff
        (fun _ => -1) = q.val.val j e from
    fun hz => hcoeff (heval.symm.trans hz)
  refine (congrArg (fun a => a.coeff (fun _ => (-1 : ℤ)))
    ((localizationToLaurent R fullInverted).map_mul
      (monomialCoefficient n (complementarySlot j) (complementaryExponent e)
        (fullAllowed hp))
      ((powerBasis φ 0 h fullInverted).repr
        (nativeToCubic φ h (-n) ((torusCoordinates φ h (-n)).symm q.val)) j))).trans ?_
  rw [monomialCoefficient_laurent, mul_comm, coeff_mul_T, heq,
    nativeToCubic_coordinates, AddEquiv.apply_symm_apply]
  rw [intersectionCoordinates_allowed_coeff 0 Finset.univ (Finset.mem_univ 0)
    (-n) q.val j e ha]

theorem canonicalNegative_detects (n : ℤ) (q : Negative R (-n)) (hq : q ≠ 0) :
    ∃ p : Γ(twist φ n,⊤),
      globalPairedSection φ h n p ((torusCoordinates φ h (-n)).symm q.val) ≠ 0 := by
  obtain ⟨j, e, he, hp⟩ := canonicalNegative_monomial_detects φ h n q hq
  exact ⟨globalMonomial φ h n j e he, hp⟩

/-- Every nonzero class in the original native negative-twist top quotient
is separated by the actual product trace with an actual global section. -/
theorem globalPairing_monomial_detects (n : ℤ)
    (c : NativeTopLinearQuotient φ h (-n)) (hc : c ≠ 0) :
    ∃ (j : Fin 3) (e : Exp) (he : Allowed n ∅ j e),
      globalPairing φ h n (globalMonomial φ h n j e he) c ≠ 0 := by
  obtain ⟨s, rfl⟩ := (nativeBoundarySubmodule φ h (-n)).mkQ_surjective c
  let q : Negative R (-n) :=
    ⟨nativeNegativeMap φ h (-n) s,
      ⟨nativeTopCoordinates (nativeLaurentSections φ h (-n)) s, rfl⟩⟩
  have hq : q ≠ 0 := by
    intro hz
    apply hc
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change nativeNegativeMap φ h (-n) s = 0
    exact congrArg Subtype.val hz
  obtain ⟨j, e, he, hp⟩ := canonicalNegative_monomial_detects φ h n q hq
  let p := globalMonomial φ h n j e he
  let s₀ := (torusCoordinates φ h (-n)).symm q.val
  have hs₀ : nativeNegativeMap φ h (-n) s₀ = q.val := by
    change negativePart
      (nativeTopCoordinates (nativeLaurentSections φ h (-n)) s₀) = q.val
    rw [← torusCoordinates_eq_nativeTopCoordinates]
    change negativePart
      (torusCoordinates φ h (-n) ((torusCoordinates φ h (-n)).symm q.val)) = q.val
    rw [AddEquiv.apply_symm_apply]
    exact negative_fixed q
  have hdiff : s - s₀ ∈ nativeBoundarySubmodule φ h (-n) := by
    change nativeNegativeMap φ h (-n) (s - s₀) = 0
    rw [map_sub, hs₀]
    exact sub_self _
  have hpair := globalPairedSection_boundary φ h n p (s - s₀) hdiff
  rw [map_sub] at hpair
  refine ⟨j, e, he, ?_⟩
  rw [globalPairing_mk, sub_eq_zero.mp hpair]
  exact hp

theorem globalPairing_detects (n : ℤ)
    (c : NativeTopLinearQuotient φ h (-n)) (hc : c ≠ 0) :
    ∃ p : Γ(twist φ n,⊤), globalPairing φ h n p c ≠ 0 := by
  obtain ⟨j, e, he, hp⟩ := globalPairing_monomial_detects φ h n c hc
  exact ⟨globalMonomial φ h n j e he, hp⟩

/-- Every nonzero native top quotient class is detected by an actual
homogeneous polynomial of the required degree. The proof realizes the
complementary Laurent monomial through the original projective section map. -/
theorem homogeneousPairing_detects (n : ℕ)
    (c : NativeTopLinearQuotient φ h (-(n : ℤ))) (hc : c ≠ 0) :
    ∃ (p : MvPolynomial (Fin 5) R)
      (hp : p.IsWeightedHomogeneous CycleQ2GeometricIncidenceProj.geometricWeight n),
      CycleQ2NativeNegativeTwistPairing.nativeNegativeTwistPairing φ h
        (CycleQ2GeometricHodgeThreefold.quotient φ p)
        (CycleQ2GeometricHodgeThreefold.quotient_mem_grade φ p hp) c ≠ 0 := by
  obtain ⟨j, e, he, hd⟩ := globalPairing_monomial_detects φ h (n : ℤ) c hc
  let p := monomialPolynomial (R := R) j e
  have hp := monomialPolynomial_homogeneous (R := R) n j e he
  refine ⟨p, hp, ?_⟩
  have heq : globalPairing φ h n (globalMonomial φ h n j e he) c =
      CycleQ2NativeNegativeTwistPairing.nativeNegativeTwistPairing φ h
        (CycleQ2GeometricHodgeThreefold.quotient φ p)
        (CycleQ2GeometricHodgeThreefold.quotient_mem_grade φ p hp) c := by
    obtain ⟨s, rfl⟩ := (nativeBoundarySubmodule φ h (-(n : ℤ))).mkQ_surjective c
    change CycleQ2NativeNegativeTwistPairing.nativeTraceLinear φ h
        (CycleQ2HodgeThreefoldTwist.product φ n (-(n : ℤ)) 0 (by omega) (torus φ)
          (moduleRes (twist φ (n : ℤ)) le_top (globalMonomial φ h n j e he)) s) =
      CycleQ2NativeNegativeTwistPairing.nativeTraceLinear φ h
        (CycleQ2HodgeThreefoldTwist.product φ n (-(n : ℤ)) 0 (by omega) (torus φ)
          (CycleQ2HodgeThreefoldTwist.homogeneousSection φ
            (CycleQ2GeometricHodgeThreefold.quotient φ p)
            (CycleQ2GeometricHodgeThreefold.quotient_mem_grade φ p hp) (torus φ)) s)
    rw [globalMonomial_torus_homogeneous]
  exact heq ▸ hd

theorem homogeneousPairing_eq_zero_iff (n : ℕ)
    (c : NativeTopLinearQuotient φ h (-(n : ℤ))) :
    (∀ (p : MvPolynomial (Fin 5) R)
      (hp : p.IsWeightedHomogeneous CycleQ2GeometricIncidenceProj.geometricWeight n),
      CycleQ2NativeNegativeTwistPairing.nativeNegativeTwistPairing φ h
        (CycleQ2GeometricHodgeThreefold.quotient φ p)
        (CycleQ2GeometricHodgeThreefold.quotient_mem_grade φ p hp) c = 0) ↔ c = 0 := by
  constructor
  · intro hz
    by_contra hc
    obtain ⟨p, hp, hd⟩ := homogeneousPairing_detects φ h n c hc
    exact hd (hz p hp)
  · rintro rfl p hp
    exact map_zero _

/-- The actual product/residue map embeds the native negative top quotient
into the dual of the actual weighted-homogeneous polynomial piece. -/
theorem pairingIntoHomogeneousDual_injective (n : ℕ) :
    Function.Injective
      (CycleQ2NativeNegativeTwistPairing.pairingIntoHomogeneousDual φ h n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  apply (homogeneousPairing_eq_zero_iff φ h n c).mp
  intro p hp
  exact LinearMap.congr_fun hc ⟨p, hp⟩

theorem globalPairing_eq_zero_iff (n : ℤ) (c : NativeTopLinearQuotient φ h (-n)) :
    (∀ p : Γ(twist φ n,⊤), globalPairing φ h n p c = 0) ↔ c = 0 := by
  constructor
  · intro hz
    by_contra hc
    obtain ⟨p, hp⟩ := globalPairing_detects φ h n c hc
    exact hp (hz p)
  · rintro rfl p
    exact map_zero _

end CycleQ2NativeGlobalTwistMonomials

end

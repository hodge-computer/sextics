import Proposal.GenericCyclicPolynomialAction
import Proposal.GenericJacobianFrameImage
import Proposal.OrderThreeTwistedCharacter
import Proposal.WeightedPolynomialCyclicAction

/-!
# The character-one polynomial frame and its fixed image

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-!
## The required character is the actual polynomial eigenspace

For an order-three root different from one, a weighted homogeneous
polynomial has full character one exactly when its original diagonal
substitution multiplies it by that root. This supplies the algebraic
identification required by the concrete 33-monomial frame theorem.
-/
noncomputable section
namespace CycleQ2GenericCharacterOnePolynomial
open MvPolynomial
open CycleQ2IncidenceNormalForm
open CycleQ2GeometricIncidenceProj
open CycleQ2SeedCyclicAction

variable {K : Type*} [Field K] (z : K)

theorem action_coeff (p : MvPolynomial (Fin 5) K) (e : FullExponent) :
    (polynomialAction z p).coeff e = z ^ characterExponent e * p.coeff e := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [polynomialAction_monomial, coeff_C_mul]
    by_cases h : d = e
    · subst d
      rfl
    · simp [coeff_monomial, h]
  | add p q hp hq =>
    rw [map_add, MvPolynomial.coeff_add, hp, hq, MvPolynomial.coeff_add, mul_add]

variable (hz : z ^ 3 = 1) (hz1 : z ≠ 1)

include hz hz1 in
private theorem square_ne : z ^ 2 ≠ z := by
  intro h
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hz
    exact zero_ne_one hz
  have he : z * z = z * 1 := by simpa only [pow_two, mul_one] using h
  exact hz1 (mul_left_cancel₀ hz0 he)

include hz hz1 in
theorem character_one_of_eigen {n : ℕ} {p : MvPolynomial (Fin 5) K}
    (hp : p.IsWeightedHomogeneous geometricWeight n)
    (he : polynomialAction z p = C z * p) :
    p.IsWeightedHomogeneous fullGrading (n,1) := by
  intro e hec
  have hc := congrArg (fun P : MvPolynomial (Fin 5) K => P.coeff e) he
  rw [action_coeff, coeff_C_mul] at hc
  have hc' : z ^ characterExponent e = z := mul_right_cancel₀ hec hc
  rw [pow_eq_mod_three z hz] at hc'
  have hmod : characterExponent e % 3 = 1 := by
    have hb : characterExponent e % 3 < 3 := Nat.mod_lt _ (by decide)
    have hc : characterExponent e % 3 = 0 ∨ characterExponent e % 3 = 1 ∨
        characterExponent e % 3 = 2 := by omega
    rcases hc with hc | hc | hc
    · rw [hc, pow_zero] at hc'
      exact False.elim (hz1 hc'.symm)
    · exact hc
    · rw [hc] at hc'
      exact False.elim (square_ne z hz hz1 hc')
  rw [fullGrading_weight]
  apply Prod.ext
  · have hd := hp hec
    simpa only [geometricWeight_weight] using hd
  · apply ZMod.val_injective 3
    simpa only [ZMod.val_natCast, ZMod.val_one, characterExponent] using hmod

include hz in
theorem eigen_of_character_one {n : ℕ} {p : MvPolynomial (Fin 5) K}
    (hp : p.IsWeightedHomogeneous fullGrading (n,1)) :
    polynomialAction z p = C z * p := by
  simpa only [ZMod.val_one, pow_one] using polynomialAction_homogeneous z hz p n 1 hp

include hz hz1 in
theorem character_one_iff_eigen {n : ℕ} {p : MvPolynomial (Fin 5) K}
    (hp : p.IsWeightedHomogeneous geometricWeight n) :
    p.IsWeightedHomogeneous fullGrading (n,1) ↔ polynomialAction z p = C z * p :=
  ⟨eigen_of_character_one z hz, character_one_of_eigen z hz hz1 hp⟩

end CycleQ2GenericCharacterOnePolynomial

end

/-!
## The original 33-monomial frame bounds a twisted fixed image

This theorem accepts a genuine surjective polynomial map, its actual
order-three covariance, and vanishing on the original gradient products.
The character projector supplies a surjection from the original full
character-one polynomial space; the original frame gives its 33 spanning
images. No fixed-space dimension appears as a hypothesis.
-/
noncomputable section
namespace CycleQ2GenericFixedPolynomialImage

open MvPolynomial
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2IncidenceNormalForm (fullGrading)
open CycleQ2NativeHomogeneousSectionLinear (PolynomialSpace)
open CycleQ2NativeTwistPolynomialAction (polynomialLinear polynomialLinear_cube)
open CycleQ2OrderThreeTwistedCharacter
open CycleQ2GenericJacobianFrameImage (Source gradientPolynomial)

variable {K : Type} [Field K] [CharZero K]
  {W : Type*} [AddCommGroup W] [Module K W]
  (z : K) (hz : z ^ 3 = 1) (hz1 : z ≠ 1)

/-- The original full character-one submodule includes into weighted degree six. -/
def characterInclusion : Source (K := K) →ₗ[K] PolynomialSpace (K := K) 6 where
  toFun p := ⟨p.val,CycleQ2GeometricIncidenceProj.homogeneous_of_character p.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (b : Module.End K W) (f : PolynomialSpace (K := K) 6 →ₗ[K] W)
  (hf : ∀ p, b (f p) = z ^ 2 • f (polynomialLinear z 6 p))

/-- Restriction of the actual map lands in the literal target fixed kernel. -/
def fixedMap : Source (K := K) →ₗ[K] Fixed b :=
  (f.comp characterInclusion).codRestrict (Fixed b) (fun p => by
    change b (f (characterInclusion p)) - f (characterInclusion p) = 0
    have he : polynomialLinear z 6 (characterInclusion p) = z • characterInclusion p := by
      apply Subtype.ext
      change CycleQ2SeedCyclicAction.polynomialAction z p.val = z • p.val
      rw [smul_eq_C_mul]
      exact CycleQ2GenericCharacterOnePolynomial.eigen_of_character_one z hz p.property
    rw [hf, he, map_smul, smul_smul,
      show z ^ 2 * z = 1 by rw [← pow_succ, hz], one_smul, sub_self])

@[simp] theorem fixedMap_apply (p : Source (K := K)) :
    (fixedMap z hz b f hf p).val = f (characterInclusion p) := rfl

include hz1 in
theorem fixedMap_surjective (hs : Function.Surjective f) :
    Function.Surjective (fixedMap z hz b f hf) := by
  intro y
  obtain ⟨p,hp⟩ := hs y.val
  let v := characterProjector z (polynomialLinear z 6) p
  have he : polynomialLinear z 6 v = z • v :=
    characterProjector_eigen z hz (polynomialLinear z 6) (polynomialLinear_cube z hz 6) p
  have hv : v.val.IsWeightedHomogeneous fullGrading (6,1) := by
    apply CycleQ2GenericCharacterOnePolynomial.character_one_of_eigen z hz hz1 v.property
    have he' := congrArg Subtype.val he
    change CycleQ2SeedCyclicAction.polynomialAction z v.val = z • v.val at he'
    simpa only [smul_eq_C_mul] using he'
  refine ⟨⟨v.val,hv⟩, ?_⟩
  apply Subtype.ext
  change f v = y.val
  change f (characterProjector z (polynomialLinear z 6) p) = y.val
  rw [map_characterProjector z (polynomialLinear z 6) b f hf, hp]
  exact CycleQ2OrderThreeFixedCohomology.average_eq_self b (fixed_eq b y)

include hz hz1 hf in
/-- Genuine twisted surjectivity and original Jacobian annihilation imply
that the literal fixed space is finite with rank at most thirty-three. -/
theorem finite_finrank_le (φ : CoeffRing →+* K)
    (hd : IsUnit (φ (CycleQ2HiggsJacobianFrames.frameDet 6 1)))
    (hs : Function.Surjective f)
    (hkill : ∀ (j : Fin 5) (P : MvPolynomial (Fin 5) K)
      (hP : P.IsWeightedHomogeneous fullGrading
        ((fullGrading j).1, (1 : ZMod 3) + (fullGrading j).2)),
      f (characterInclusion (gradientPolynomial φ j P hP)) = 0) :
    Module.Finite K (Fixed b) ∧ Module.finrank K (Fixed b) ≤ 33 := by
  apply CycleQ2GenericJacobianFrameImage.finite_finrank_le_of_surjective
    φ hd (fixedMap z hz b f hf)
  · intro j P hP
    apply Subtype.ext
    exact hkill j P hP
  · exact fixedMap_surjective z hz hz1 b f hf hs

end CycleQ2GenericFixedPolynomialImage

end

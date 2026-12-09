import Proposal.GenericJacobianFrameImage
import Proposal.GenericCharacterOnePolynomial
import Proposal.OrderThreeTwistedCharacter
import Proposal.WeightedPolynomialCyclicAction

/-!
# The original 33-monomial frame bounds a twisted fixed image

This theorem accepts a genuine surjective polynomial map, its actual
order-three covariance, and vanishing on the original gradient products.
The character projector supplies a surjection from the original full
character-one polynomial space; the original frame gives its 33 spanning
images. No fixed-space dimension appears as a hypothesis.
Prepared with OpenAI ChatGPT assistance.
-/
set_option autoImplicit false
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

#print axioms CycleQ2GenericFixedPolynomialImage.fixedMap_surjective
#print axioms CycleQ2GenericFixedPolynomialImage.finite_finrank_le

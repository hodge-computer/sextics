import Proposal.GenericFixedPolynomialImage

/-!
# Character-one restriction detects actual covariant functionals

A functional obeying f(a p)=z f(p) takes the same value on p and its
original character-one Reynolds projection. Consequently its restriction
to the original full character-one polynomial space detects it. The
statement applies to any actual injective family of such functionals.
Prepared with OpenAI ChatGPT assistance.
-/
set_option autoImplicit false
noncomputable section
namespace CycleQ2GenericCharacterDualRestriction

open MvPolynomial
open CycleQ2IncidenceNormalForm (fullGrading)
open CycleQ2NativeHomogeneousSectionLinear (PolynomialSpace)
open CycleQ2NativeTwistPolynomialAction (polynomialLinear polynomialLinear_cube)
open CycleQ2GenericJacobianFrameImage (Source)
open CycleQ2GenericFixedPolynomialImage (characterInclusion)
open CycleQ2OrderThreeTwistedCharacter (characterProjector characterProjector_eigen map_characterProjector)

variable {K : Type} [Field K] [CharZero K]
  (z : K) (hz : z ^ 3 = 1) (hz1 : z ≠ 1)

/-- The original Reynolds projection, regarded in the proven full character-one submodule. -/
def characterProjection (p : PolynomialSpace (K := K) 6) : Source (K := K) := by
  let v := characterProjector z (polynomialLinear z 6) p
  refine ⟨v.val, ?_⟩
  apply CycleQ2GenericCharacterOnePolynomial.character_one_of_eigen z hz hz1 v.property
  have he := congrArg Subtype.val
    (characterProjector_eigen z hz (polynomialLinear z 6) (polynomialLinear_cube z hz 6) p)
  change CycleQ2SeedCyclicAction.polynomialAction z v.val = z • v.val at he
  simpa only [smul_eq_C_mul] using he

@[simp] theorem characterProjection_inclusion (p : PolynomialSpace (K := K) 6) :
    characterInclusion (characterProjection z hz hz1 p) =
      characterProjector z (polynomialLinear z 6) p := rfl

variable (f : Module.Dual K (PolynomialSpace (K := K) 6))
  (hf : ∀ p, f (polynomialLinear z 6 p) = z • f p)

include hz hf in
/-- The actual covariant functional has unchanged value on the character projector. -/
theorem functional_projector (p : PolynomialSpace (K := K) 6) :
    f (characterProjector z (polynomialLinear z 6) p) = f p := by
  have h : ∀ p, (LinearMap.id : Module.End K K) (f p) =
      z ^ 2 • f (polynomialLinear z 6 p) := by
    intro p
    rw [hf, smul_smul, show z ^ 2 * z = 1 by rw [← pow_succ, hz], one_smul]
    rfl
  rw [map_characterProjector z (polynomialLinear z 6) LinearMap.id f h]
  exact CycleQ2OrderThreeFixedCohomology.average_eq_self LinearMap.id rfl

include hz hz1 hf in
/-- Vanishing on the original character-one polynomial submodule detects zero. -/
theorem restriction_detects_zero
    (hzero : ∀ p : Source (K := K), f (characterInclusion p) = 0) : f = 0 := by
  ext p
  calc
    f p = f (characterProjector z (polynomialLinear z 6) p) :=
      (functional_projector z hz f hf p).symm
    _ = f (characterInclusion (characterProjection z hz hz1 p)) := rfl
    _ = 0 := hzero _

variable {U : Type*} [AddCommGroup U] [Module K U]
  (pairing : U →ₗ[K] Module.Dual K (PolynomialSpace (K := K) 6))

/-- Restrict an actual family of functionals along the original homogeneous inclusion. -/
def restrictPairing : U →ₗ[K] Module.Dual K (Source (K := K)) where
  toFun u := (pairing u).comp characterInclusion
  map_add' u v := by ext p; simp
  map_smul' c u := by ext p; simp

@[simp] theorem restrictPairing_apply (u : U) (p : Source (K := K)) :
    restrictPairing pairing u p = pairing u (characterInclusion p) := rfl

include hz hz1 in
/-- Restricting an injective covariant family to character one stays injective. -/
theorem restrictPairing_injective
    (hcov : ∀ u p, pairing u (polynomialLinear z 6 p) = z • pairing u p)
    (hinj : Function.Injective pairing) :
    Function.Injective (restrictPairing pairing) := by
  intro u v huv
  apply hinj
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply restriction_detects_zero z hz hz1 (pairing (u-v)) (hcov (u-v))
  intro p
  have he := LinearMap.congr_fun huv p
  change pairing u (characterInclusion p) = pairing v (characterInclusion p) at he
  simp only [map_sub, LinearMap.sub_apply, he, sub_self]

end CycleQ2GenericCharacterDualRestriction

#print axioms CycleQ2GenericCharacterDualRestriction.functional_projector
#print axioms CycleQ2GenericCharacterDualRestriction.restriction_detects_zero
#print axioms CycleQ2GenericCharacterDualRestriction.restrictPairing_injective

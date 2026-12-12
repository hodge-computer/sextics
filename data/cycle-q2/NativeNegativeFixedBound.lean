import Proposal.GenericFixedPolynomialImage
import Proposal.GeometricHodgeCotangentEulerSheaf
import Proposal.NativePositiveHomogeneousNormal
import Proposal.NativeConormalCechConnecting
import Proposal.NativeOrderedTopComparison
import Proposal.NativeNegativeTwistPairing
import Proposal.KComplexClassFormulas
import Proposal.NativeConormalEquivariance
import Proposal.CechColumnArbitraryKernelBound
import Proposal.NativeConormalCechInjection
import Proposal.NativeSixTwistPairingEquivariance
import Proposal.NativeGlobalTwistMonomials

/-!
# The bound of 33 for invariant second cohomology of one-forms

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-!
## Character-one restriction detects actual covariant functionals

A functional obeying f(a p)=z f(p) takes the same value on p and its
original character-one Reynolds projection. Consequently its restriction
to the original full character-one polynomial space detects it. The
statement applies to any actual injective family of such functionals.
-/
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

end

/-!
## The original negative gradient and complementary multiplication

Multiplication by the actual degree-six polynomial P times a partial
derivative of the original equation is the composite of the corresponding
negative conormal component and multiplication by P. This is an equality
of the original sheaf morphisms O(-6) to O(0), valid over the original
coefficient specialization and on every open. No trace, pairing, or
cohomology correspondence is assumed.

Prepared with OpenAI ChatGPT assistance. Development verification is
recorded separately from protected proposal acceptance.
-/

noncomputable section

namespace CycleQ2NativeNegativeGradientAdjointness

open AlgebraicGeometry CategoryTheory MvPolynomial
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2GeometricHodgeThreefold (threefold equation quotient quotient_mem_grade)
open CycleQ2HodgeThreefoldTwist (twist cocycle multiply)
open CycleQ2HodgeTwistRatios (U normalized)
open CycleQ2HodgeAtlasLine (component component_injective)
open CycleQ2HodgeEulerSheaf (partialValue partial_mem multiply_component)
open CycleQ2HodgeCotangentEulerSheaf (normalComponent)
open CycleQ2NativePositiveHomogeneousNormal
  (jacobianProduct_homogeneous normalized_jacobianProduct)

variable {R : Type} [CommRing R] (φ : CoeffRing →+* R)

/-- The genuine section maps agree on every open, by the original
homogeneous coordinates and multiplication in each actual chart. -/
theorem multiply_jacobianProduct_apply (V : (threefold φ).Opens) (j : Fin 5)
    (P : MvPolynomial (Fin 5) R)
    (hP : P.IsWeightedHomogeneous geometricWeight (geometricWeight j))
    (s : Γ(twist φ (-6),V)) :
    (multiply φ (quotient φ (P * pderiv j (equation φ)))
      (quotient_mem_grade φ _ (jacobianProduct_homogeneous φ j P hP))
      (-6) 0 (by norm_num)).app V s =
    (multiply φ (quotient φ P) (quotient_mem_grade φ P hP)
      (-(geometricWeight j : ℤ)) 0 (by simp)).app V
      ((normalComponent φ j).app V s) := by
  apply component_injective (cocycle φ 0) V
  intro i
  have hm : component (cocycle φ (-(geometricWeight j : ℤ))) i V
      ((normalComponent φ j).app V s) =
      normalized φ i (partialValue φ j) (partial_mem φ j) (V ⊓ U φ i) inf_le_right *
        component (cocycle φ (-6)) i V s :=
    multiply_component φ (partialValue φ j) (partial_mem φ j) (-6)
      (-(geometricWeight j : ℤ)) (by fin_cases j <;> decide) i V s
  calc
    _ = normalized φ i (quotient φ (P * pderiv j (equation φ)))
        (quotient_mem_grade φ _ (jacobianProduct_homogeneous φ j P hP))
        (V ⊓ U φ i) inf_le_right * component (cocycle φ (-6)) i V s :=
      multiply_component φ _ _ (-6) 0 (by norm_num) i V s
    _ = normalized φ i (quotient φ P) (quotient_mem_grade φ P hP)
        (V ⊓ U φ i) inf_le_right *
        (normalized φ i (partialValue φ j) (partial_mem φ j)
          (V ⊓ U φ i) inf_le_right * component (cocycle φ (-6)) i V s) := by
      rw [normalized_jacobianProduct φ j P hP]
      ring
    _ = normalized φ i (quotient φ P) (quotient_mem_grade φ P hP)
        (V ⊓ U φ i) inf_le_right *
        component (cocycle φ (-(geometricWeight j : ℤ))) i V
          ((normalComponent φ j).app V s) :=
      congrArg (fun x => normalized φ i (quotient φ P) (quotient_mem_grade φ P hP)
        (V ⊓ U φ i) inf_le_right * x) hm.symm
    _ = _ := (multiply_component φ (quotient φ P) (quotient_mem_grade φ P hP)
      (-(geometricWeight j : ℤ)) 0 (by simp) i V ((normalComponent φ j).app V s)).symm

/-- The actual negative conormal component is adjoint to the original
homogeneous normal generator, before applying any trace or cohomology. -/
theorem multiply_jacobianProduct (j : Fin 5) (P : MvPolynomial (Fin 5) R)
    (hP : P.IsWeightedHomogeneous geometricWeight (geometricWeight j)) :
    multiply φ (quotient φ (P * pderiv j (equation φ)))
      (quotient_mem_grade φ _ (jacobianProduct_homogeneous φ j P hP))
      (-6) 0 (by norm_num) =
    normalComponent φ j ≫
      multiply φ (quotient φ P) (quotient_mem_grade φ P hP)
        (-(geometricWeight j : ℤ)) 0 (by simp) := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro O
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  exact multiply_jacobianProduct_apply φ O.unop j P hP s

end CycleQ2NativeNegativeGradientAdjointness

end

/-!
## The actual conormal image annihilates the degree-six Jacobian generators

The polynomial, negative twist, conormal connecting map, ordered Čech row,
four-face quotient, and trace are the original ones. The proof evaluates an
actual ordered cocycle representing delta2, uses the proved gradient boundary,
and applies the proved equality of the two genuine sheaf multiplication
maps. No adjointness, pairing, or cohomology correspondence is an input.

This supplies annihilation of the homogeneous Jacobian generators. The
subsequent descent to the actual graded Jacobian quotient, equivariance,
injectivity, and numerical dimension bound are separate obligations.
-/

noncomputable section

namespace CycleQ2NativeConormalJacobianAnnihilation

open AlgebraicGeometry CategoryTheory MvPolynomial
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2GeometricHodgeThreefold
  (threefold vertexCoefficient equation equation_homogeneous quotient quotient_mem_grade)
open CycleQ2HodgeThreefoldTwist (twist chartFrame multiply multiply_frame)
open CycleQ2HodgeTwistRatios (normalized)
open CycleQ2HodgeTwistAnchor (torus torus_le)
open CycleQ2HodgeEulerSheaf (partialValue partial_mem)
open CycleQ2HodgeCotangentEulerSheaf (normalComponent)
open CycleQ2NativeConormalCech
open CycleQ2SmoothConormalCech (delta2 gradient_after_delta2)
open CycleQ2NativeOrderedTopComparison
open CycleQ2NativeTwistCoordinatesLinear
open CycleQ2NativeNegativeTwistPairing

variable {K : Type} [Field K] (φ : CoeffRing →+* K)
    (h : IsUnit (φ vertexCoefficient))

theorem partial_homogeneous (j : Fin 5) :
    (pderiv j (equation φ)).IsWeightedHomogeneous geometricWeight
      (6 - geometricWeight j) :=
  (equation_homogeneous φ).pderiv
    (Nat.sub_add_cancel (by fin_cases j <;> decide))

/-- The multiplier has the actual complementary weighted degree. -/
theorem jacobianProduct_homogeneous (j : Fin 5)
    (P : MvPolynomial (Fin 5) K) (hP : P.IsWeightedHomogeneous geometricWeight (geometricWeight j)) :
    (P * pderiv j (equation φ)).IsWeightedHomogeneous geometricWeight 6 := by
  have hdeg : geometricWeight j + (6 - geometricWeight j) = 6 := by
    fin_cases j <;> decide
  simpa only [hdeg] using hP.mul (partial_homogeneous φ j)

/-- Adjointness for the original trace, obtained by applying it to the
proved equality of the original sheaf multiplication maps. -/
theorem pairedNativeSection_gradient (j : Fin 5)
    (P : MvPolynomial (Fin 5) K) (hP : P.IsWeightedHomogeneous geometricWeight (geometricWeight j))
    (s : Γ(twist φ (-6), torus φ)) :
    pairedNativeSection φ h (quotient φ (P * pderiv j (equation φ)))
        (quotient_mem_grade φ _ (jacobianProduct_homogeneous φ j P hP)) s =
      pairedNativeSection φ h (quotient φ P) (quotient_mem_grade φ P hP)
        ((normalComponent φ j).app (torus φ) s) := by
  exact congrArg (nativeTraceLinear φ h)
    (CycleQ2NativeNegativeGradientAdjointness.multiply_jacobianProduct_apply
      φ (torus φ) j P hP s)

variable [CharZero K]
    (hg : ∀ i : Fin 4, Ideal.span (Set.range (fun j : Fin 4 =>
      CycleQ2HodgeEuler.chartMap φ i
        (MvPolynomial.pderiv j (CycleQ2HodgeEuler.F φ i)))) = ⊤)

/-- Every degree-six homogeneous Jacobian generator pairs to zero with
the original native class of the actual conormal connecting image. -/
theorem nativePairing_jacobianProduct_delta2 (j : Fin 5)
    (P : MvPolynomial (Fin 5) K) (hP : P.IsWeightedHomogeneous geometricWeight (geometricWeight j))
    (x : (oneFormComplex φ).H 2) :
    nativeNegativeTwistPairing φ h (quotient φ (P * pderiv j (equation φ)))
        (quotient_mem_grade φ _ (jacobianProduct_homogeneous φ j P hP))
        (topCohomology φ h (-6) ((delta2 φ hg) x)) = 0 := by
  obtain ⟨c, hc⟩ := ((negativeComplex φ).boundariesInCycles 3).mkQ_surjective
    ((delta2 φ hg) x)
  have hcc : (negativeComplex φ).d 3 c.val = 0 := c.property
  have hc' : (negativeComplex φ).mkH 3 c.val hcc = (delta2 φ hg) x := hc
  have hclosed : moduleDiff φ (twist φ (-(geometricWeight j : ℤ))) 3
      (moduleHomCochain φ (normalComponent φ j) 3 c.val) = 0 :=
    ((moduleHomChain φ (normalComponent φ j)).comm_apply 3 c.val).trans
      ((congrArg ((moduleHomChain φ (normalComponent φ j)).f (3 + 1)) hcc).trans
        ((moduleHomChain φ (normalComponent φ j)).f (3 + 1)).map_zero)
  have hmap := CycleQ2KComplexClassFormulas.mapH_mkH_of_eq
    (moduleHomChain φ (normalComponent φ j)) 3 c.val hcc
    (moduleHomCochain φ (normalComponent φ j) 3 c.val) hclosed rfl
  have hg0' : (moduleComplex φ (twist φ (-(geometricWeight j : ℤ)))).mkH 3
      (moduleHomCochain φ (normalComponent φ j) 3 c.val) hclosed = 0 :=
    hmap.symm.trans ((congrArg ((moduleHomChain φ (normalComponent φ j)).mapH 3) hc').trans
      (gradient_after_delta2 φ hg j x))
  have ht := congrArg (topCohomology φ h (-(geometricWeight j : ℤ))) hg0'
  have hq : (nativeBoundarySubmodule φ h (-(geometricWeight j : ℤ))).mkQ
      (topEvaluation φ (-(geometricWeight j : ℤ))
        (moduleHomCochain φ (normalComponent φ j) 3 c.val)) = 0 :=
    (topCohomology_mkH φ h (-(geometricWeight j : ℤ))
      (moduleHomCochain φ (normalComponent φ j) 3 c.val) hclosed).symm.trans
        (ht.trans (topCohomology φ h (-(geometricWeight j : ℤ))).map_zero)
  have hq' : (nativeBoundarySubmodule φ h (-(geometricWeight j : ℤ))).mkQ
      ((normalComponent φ j).app (torus φ) (topEvaluation φ (-6) c.val)) = 0 :=
    (congrArg (nativeBoundarySubmodule φ h (-(geometricWeight j : ℤ))).mkQ
      (topEvaluation_moduleHom φ (-6) (normalComponent φ j) c.val)).symm.trans hq
  have hb : (normalComponent φ j).app (torus φ) (topEvaluation φ (-6) c.val) ∈
      nativeBoundarySubmodule φ h (-(geometricWeight j : ℤ)) :=
    (Submodule.Quotient.mk_eq_zero _).mp hq'
  have heval : topCohomology φ h (-6) ((delta2 φ hg) x) =
      (nativeBoundarySubmodule φ h (-6)).mkQ (topEvaluation φ (-6) c.val) :=
    (congrArg (topCohomology φ h (-6)) hc'.symm).trans
      (topCohomology_mkH φ h (-6) c.val hcc)
  refine (congrArg (nativeNegativeTwistPairing φ h
    (quotient φ (P * pderiv j (equation φ)))
    (quotient_mem_grade φ _ (jacobianProduct_homogeneous φ j P hP))) heval).trans ?_
  change pairedNativeSection φ h (quotient φ (P * pderiv j (equation φ)))
      (quotient_mem_grade φ _ (jacobianProduct_homogeneous φ j P hP))
      (topEvaluation φ (-6) c.val) = 0
  exact (pairedNativeSection_gradient φ h j P hP (topEvaluation φ (-6) c.val)).trans
    (pairedNativeSection_boundary φ h (quotient φ P)
      (quotient_mem_grade φ P hP) _ hb)

/-- The same annihilation, expressed in the actual bilinear homogeneous
pairing used for descent to the degree-six Jacobian quotient. -/
theorem homogeneousPairing_jacobianProduct_delta2 (j : Fin 5)
    (P : MvPolynomial (Fin 5) K) (hP : P.IsWeightedHomogeneous geometricWeight (geometricWeight j))
    (x : (oneFormComplex φ).H 2) :
    homogeneousPairing φ h 6
        ⟨P * pderiv j (equation φ), jacobianProduct_homogeneous φ j P hP⟩
        (topCohomology φ h (-6) ((delta2 φ hg) x)) = 0 :=
  nativePairing_jacobianProduct_delta2 φ h hg j P hP x

end CycleQ2NativeConormalJacobianAnnihilation

end

/-!
## Transport the original fixed one-form kernel

The complex and action are identified before choosing a cohomological
degree. This retains the original ordinary and public column carriers.
-/
noncomputable section
namespace CycleQ2NativeOneKernelTransport

open AlgebraicGeometry CategoryTheory
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold vertexCoefficient)
open CycleQ2NativeConormalEquivariance (oneChain)
open CycleQ2NativeFixedDeRham (FixedColumn)

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)
  (h : IsUnit (φ vertexCoefficient)) (z : K) (hz : z ^ 3 = 1)

omit [CharZero K] in
/-- Equality of the original complexes, before taking any cohomology. -/
theorem complex_eq : CycleQ2NativeConormalCech.oneFormComplex φ =
    cechCohomComplex (CycleQ2GeometricHodgeThreefold.toBase φ)
      (CycleQ2NativeFixedDeRham.coordinateCover φ h).open_ 1 := rfl

/-- Equality of the actual ordinary chain action with the public action. -/
theorem action_heq : HEq (oneChain φ h z hz)
    (CycleQ2CechColumnPullback.columnAction
      (K := K) (X := threefold φ) (s := CycleQ2GeometricHodgeThreefold.toBase φ)
      (g := (CycleQ2GenericOrbitAction.modelIso φ z hz).hom)
      (CycleQ2GenericOrbitAction.model_over φ z hz)
      (CycleQ2NativeFixedDeRham.coordinateCover φ h)
      (CycleQ2NativeFixedDeRham.coordinateCover_stable φ h z hz) 1) := HEq.rfl

/-- Transport a bound while retaining the literal native fixed kernel. -/
theorem finite_finrank_le (q : ℤ) (n : ℕ)
    (hb : Module.Finite K (LinearMap.ker ((oneChain φ h z hz).mapH q - LinearMap.id)) ∧
      Module.finrank K (LinearMap.ker ((oneChain φ h z hz).mapH q - LinearMap.id)) ≤ n) :
    Module.Finite K (FixedColumn φ h z hz 1 q) ∧
      Module.finrank K (FixedColumn φ h z hz 1 q) ≤ n := by
  exact CycleQ2CechColumnArbitraryKernelBound.finite_finrank_le
    (K := K) (X := threefold φ) (s := CycleQ2GeometricHodgeThreefold.toBase φ)
    (g := (CycleQ2GenericOrbitAction.modelIso φ z hz).hom)
    (CycleQ2GenericOrbitAction.model_over φ z hz)
    (CycleQ2NativeFixedDeRham.coordinateCover φ h)
    (CycleQ2NativeFixedDeRham.coordinateCover_stable φ h z hz) 1
    (CycleQ2NativeConormalCech.oneFormComplex φ) (complex_eq φ h)
    (oneChain φ h z hz) (action_heq φ h z hz) q n hb

end CycleQ2NativeOneKernelTransport

end

/-!
## The actual conormal comparison intertwines the original top-quotient action

The top cochain comparison is evaluation on the original ordered full
overlap. Its restriction square is the actual twist restriction square.
Together with naturality of delta2 this gives an injective equivariant map
from the original one-form H² to the original negative-sixth top quotient.
-/
noncomputable section
namespace CycleQ2NativeOrderedTopEquivariance

open AlgebraicGeometry CategoryTheory
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold coordinateOpen vertexCoefficient)
open CycleQ2HodgeThreefoldTwist (twist)
open CycleQ2HodgeTwistAnchor (torus torus_le)
open CycleQ2NativeConormalCech
open CycleQ2NativeTwistCoordinatesLinear
open CycleQ2NativeOrderedTopComparison
open CycleQ2NativeTwistCechAction (twistCochain twistChain tupleSet tupleSet_first transported_restrict)
open CycleQ2NativeSixTwistPairingEquivariance (negativeLinear negativeQuotientPull negativeQuotientPull_mk)
open CycleQ2NativeConormalEquivariance (oneChain delta2_equivariant)

attribute [local instance] CycleQ2SharedNativeConormalFaces.structuralModule

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)
    (h : IsUnit (φ vertexCoefficient)) (z : K) (hz : z ^ 3 = 1)

omit [CharZero K] in
/-- The full ordered top evaluation commutes with the original negative-sixth action. -/
theorem topEvaluation_twist (c : moduleCochains φ (twist φ (-6)) 3) :
    topEvaluation φ (-6) (twistCochain φ z hz (-6) 3 c) =
      negativeLinear φ z hz (topEvaluation φ (-6) c) := by
  let α : Fin 4 → Fin 4 := ![0,1,2,3]
  have ht := transported_restrict φ z hz (-6) (tupleSet α) Finset.univ
    (Finset.subset_univ _) (α 0) 0 (tupleSet_first α) (Finset.mem_univ 0)
    (opensInter (coordinateOpen φ) α) (torus φ)
    (CycleQ2NativeTwistCechAction.tupleOpen_eq_face φ α) rfl
    (show torus φ ≤ opensInter (coordinateOpen φ) α from
      le_iInf fun j => torus_le φ (α j)) (c α)
  exact ht.trans (CycleQ2NativeSixTwistAction.twistPull_neg_six φ z hz
    Finset.univ 0 (Finset.mem_univ 0) _)

omit [CharZero K] in
/-- The comparison on actual H³ has the same action as the original four-face quotient. -/
theorem topCohomology_equivariant (x : (negativeComplex φ).H 3) :
    topCohomology φ h (-6) ((twistChain φ z hz (-6)).mapH 3 x) =
      negativeQuotientPull φ z hz h (topCohomology φ h (-6) x) := by
  induction x using Submodule.Quotient.induction_on with
  | H c =>
    have hc : (negativeComplex φ).d 3 c.val = 0 := c.property
    change topCohomology φ h (-6)
        ((twistChain φ z hz (-6)).mapH 3 ((negativeComplex φ).mkH 3 c.val hc)) = _
    refine (congrArg (topCohomology φ h (-6))
      (KChainMap.mapH_mkH (twistChain φ z hz (-6)) 3 c.val hc)).trans ?_
    have hc' : moduleDiff φ (twist φ (-6)) 3
        ((twistChain φ z hz (-6)).f 3 c.val) = 0 :=
      ((twistChain φ z hz (-6)).comm_apply 3 c.val).trans
        ((congrArg ((twistChain φ z hz (-6)).f (3 + 1)) hc).trans
          ((twistChain φ z hz (-6)).f (3 + 1)).map_zero)
    refine (topCohomology_mkH φ h (-6) ((twistChain φ z hz (-6)).f 3 c.val) hc').trans ?_
    change (nativeBoundarySubmodule φ h (-6)).mkQ
        (topEvaluation φ (-6) (twistCochain φ z hz (-6) 3 c.val)) =
      negativeQuotientPull φ z hz h
        ((nativeBoundarySubmodule φ h (-6)).mkQ (topEvaluation φ (-6) c.val))
    exact (congrArg (nativeBoundarySubmodule φ h (-6)).mkQ
      (topEvaluation_twist φ z hz c.val)).trans
        (negativeQuotientPull_mk φ z hz h (topEvaluation φ (-6) c.val)).symm

variable
    (hg : ∀ i : Fin 4, Ideal.span (Set.range (fun j : Fin 4 =>
      CycleQ2HodgeEuler.chartMap φ i
        (MvPolynomial.pderiv j (CycleQ2HodgeEuler.F φ i)))) = ⊤)

/-- The original injective conormal-to-native comparison. -/
def conormalToNative : (oneFormComplex φ).H 2 →ₗ[K] NativeTopLinearQuotient φ h (-6) :=
  (topCohomology φ h (-6)).comp (CycleQ2SmoothConormalCech.delta2 φ hg)

theorem conormalToNative_injective : Function.Injective (conormalToNative φ h hg) :=
  (topCohomology_injective φ h (-6)).comp
    (CycleQ2SmoothConormalCech.delta2_injective φ hg h)

/-- Equivariance is a theorem about the original public one-form column action. -/
theorem conormalToNative_equivariant (x : (oneFormComplex φ).H 2) :
    conormalToNative φ h hg ((oneChain φ h z hz).mapH 2 x) =
      negativeQuotientPull φ z hz h (conormalToNative φ h hg x) := by
  change topCohomology φ h (-6)
      (CycleQ2SmoothConormalCech.delta2 φ hg ((oneChain φ h z hz).mapH 2 x)) = _
  rw [delta2_equivariant, topCohomology_equivariant]
  rfl

theorem conormalToNative_fixed (x : (oneFormComplex φ).H 2)
    (hx : (oneChain φ h z hz).mapH 2 x = x) :
    negativeQuotientPull φ z hz h (conormalToNative φ h hg x) =
      conormalToNative φ h hg x := by
  rw [← conormalToNative_equivariant, hx]

end CycleQ2NativeOrderedTopEquivariance

end

/-!
## Thirty-three coordinates for the actual fixed one-form H² column

The original conormal boundary injects into the actual negative-sixth top
quotient. Its genuine trace pairing separates classes and has the proved
character covariance. Restriction to the original character-one polynomial
space stays injective, while the original gradient products vanish. The
original universal frame then gives the thirty-three scalar coordinates.
-/
noncomputable section
namespace CycleQ2NativeNegativeFixedBound

open AlgebraicGeometry CategoryTheory MvPolynomial
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold vertexCoefficient)
open CycleQ2GenericOrbitAction (model_over)
open CycleQ2GeometricIncidenceProj (geometricWeight homogeneous_of_character)
open CycleQ2IncidenceNormalForm (fullGrading)
open CycleQ2NativeHomogeneousSectionLinear (PolynomialSpace)
open CycleQ2NativeTwistPolynomialAction (polynomialLinear)
open CycleQ2NativeFixedDeRham (FixedColumn coordinateCover coordinateCover_stable)
open CycleQ2NativeConormalEquivariance (oneChain)
open CycleQ2NativeOrderedTopEquivariance
  (conormalToNative conormalToNative_injective conormalToNative_fixed)
open CycleQ2NativeNegativeTwistPairing (pairingIntoHomogeneousDual)
open CycleQ2NativeGlobalTwistMonomials (pairingIntoHomogeneousDual_injective)
open CycleQ2NativeSixTwistPairingEquivariance (homogeneousPairing_fixed_covariant)
open CycleQ2GenericCharacterDualRestriction (restrictPairing restrictPairing_injective)
open CycleQ2GenericFixedPolynomialImage (characterInclusion)
open CycleQ2GenericJacobianFrameImage
  (Source gradientPolynomial framePolynomial framePolynomial_nonstandard)

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)
    (h : IsUnit (φ vertexCoefficient)) (z : K) (hz : z ^ 3 = 1)
    (hg : ∀ i : Fin 4, Ideal.span (Set.range (fun j : Fin 4 =>
      CycleQ2HodgeEuler.chartMap φ i (pderiv j (CycleQ2HodgeEuler.F φ i)))) = ⊤)

local instance modelSeparated : (threefold φ).IsSeparated := by
  change (Proj _).IsSeparated
  infer_instance

/-- The actual fixed kernel on the original ordinary one-form complex. -/
abbrev FixedOne := LinearMap.ker ((oneChain φ h z hz).mapH 2 - LinearMap.id)

/-- The literal fixed column maps by its actual conormal boundary and trace. -/
def fixedPairing : FixedOne φ h z hz →ₗ[K]
    Module.Dual K (PolynomialSpace (K := K) 6) :=
  (pairingIntoHomogeneousDual φ h 6).comp
    ((conormalToNative φ h hg).comp (FixedOne φ h z hz).subtype)

theorem fixedPairing_injective : Function.Injective (fixedPairing φ h z hz hg) :=
  (pairingIntoHomogeneousDual_injective φ h 6).comp
    ((conormalToNative_injective φ h hg).comp Subtype.val_injective)

/-- Covariance is inherited from the original one-form action and original trace. -/
theorem fixedPairing_covariant (x : FixedOne φ h z hz)
    (p : PolynomialSpace (K := K) 6) :
    fixedPairing φ h z hz hg x (polynomialLinear z 6 p) =
      z • fixedPairing φ h z hz hg x p := by
  apply homogeneousPairing_fixed_covariant φ z hz h p (conormalToNative φ h hg x.val)
  apply conormalToNative_fixed φ h z hz hg x.val
  have hx : (oneChain φ h z hz).mapH 2 x.val - x.val = 0 := x.property
  exact sub_eq_zero.mp hx

/-- The original homogeneous gradient products vanish in this actual pairing. -/
theorem fixedPairing_gradient (x : FixedOne φ h z hz) (j : Fin 5)
    (P : MvPolynomial (Fin 5) K)
    (hP : P.IsWeightedHomogeneous fullGrading
      ((fullGrading j).1, (1 : ZMod 3) + (fullGrading j).2)) :
    fixedPairing φ h z hz hg x (characterInclusion (gradientPolynomial φ j P hP)) = 0 := by
  have hw : (fullGrading j).1 = geometricWeight j := by fin_cases j <;> rfl
  have hP' : P.IsWeightedHomogeneous geometricWeight (geometricWeight j) := by
    simpa only [hw] using homogeneous_of_character hP
  exact CycleQ2NativeConormalJacobianAnnihilation.homogeneousPairing_jacobianProduct_delta2
    φ h hg j P hP' x.val

/-- The same actual trace functional restricted to the original character-one submodule. -/
def characterPairing : FixedOne φ h z hz →ₗ[K] Module.Dual K (Source (K := K)) :=
  restrictPairing (fixedPairing φ h z hz hg)

theorem characterPairing_injective (hz1 : z ≠ 1) :
    Function.Injective (characterPairing φ h z hz hg) :=
  restrictPairing_injective z hz hz1 (fixedPairing φ h z hz hg)
    (fixedPairing_covariant φ h z hz hg) (fixedPairing_injective φ h z hz hg)

include hg in
/-- The actual ordinary fixed one-form kernel has at most the thirty-three
standard-monomial trace coordinates whenever the original frame is invertible. -/
theorem finite_finrank_le_native (hz1 : z ≠ 1)
    (hd : IsUnit (φ (CycleQ2HiggsJacobianFrames.frameDet 6 1))) :
    Module.Finite K (FixedOne φ h z hz) ∧
      Module.finrank K (FixedOne φ h z hz) ≤ 33 := by
  apply CycleQ2GenericJacobianFrameImage.dual_finite_finrank_le
    φ hd (characterPairing φ h z hz hg)
  · intro x e he
    change fixedPairing φ h z hz hg x (characterInclusion (framePolynomial φ e)) = 0
    rw [framePolynomial_nonstandard φ e he]
    exact fixedPairing_gradient φ h z hz hg x _ _ _
  · exact characterPairing_injective φ h z hz hg hz1

end CycleQ2NativeNegativeFixedBound

end

/-!
## The negative fixed-column bound on the public carrier

The actual conormal/trace injection and its thirty-three coordinates are
proved in the raw module. This wrapper records the original public column.
-/
noncomputable section
namespace CycleQ2NativeNegativeFixedBound

open AlgebraicGeometry CategoryTheory MvPolynomial
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (vertexCoefficient)
open CycleQ2GenericOrbitAction (model_over)
open CycleQ2NativeFixedDeRham (FixedColumn coordinateCover coordinateCover_stable)

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)
    (h : IsUnit (φ vertexCoefficient)) (z : K) (hz : z ^ 3 = 1)
    (hg : ∀ i : Fin 4, Ideal.span (Set.range (fun j : Fin 4 =>
      CycleQ2HodgeEuler.chartMap φ i (pderiv j (CycleQ2HodgeEuler.F φ i)))) = ⊤)

include hg in
/-- The checked generic column equivalence transports the bound to the literal
public fixed-column carrier without expanding the geometric section complex. -/
theorem finite_finrank_le (hz1 : z ≠ 1)
    (hd : IsUnit (φ (CycleQ2HiggsJacobianFrames.frameDet 6 1))) :
    Module.Finite K (FixedColumn φ h z hz 1 2) ∧
      Module.finrank K (FixedColumn φ h z hz 1 2) ≤ 33 := by
  exact CycleQ2NativeOneKernelTransport.finite_finrank_le φ h z hz 2 33
    (finite_finrank_le_native φ h z hz hg hz1 hd)

end CycleQ2NativeNegativeFixedBound

end

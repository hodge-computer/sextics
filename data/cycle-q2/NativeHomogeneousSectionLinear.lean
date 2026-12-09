import Proposal.WeightedPolynomialCyclicAction
import Proposal.NativePositiveHomogeneousNormal
import Proposal.NativeModuleCech
import Proposal.GeometricWeightedChartSectionAlgebra

/-! Actual homogeneous polynomial sections are linear for the structural
coefficient field. Linearity is read in the original atlas components and
original polynomial-evaluation algebra, rather than transported from a
chosen vector-space presentation. -/
set_option autoImplicit false
noncomputable section

namespace CycleQ2NativeHomogeneousSectionLinear
open AlgebraicGeometry CategoryTheory MvPolynomial
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2GeometricHodgeThreefold (threefold toBase coordinateOpen quotient quotient_mem_grade)
open CycleQ2HodgeThreefoldTwist (twist cocycle homogeneousSection)
open CycleQ2HodgeAtlasLine (component component_injective component_add component_smul)
open CycleQ2NativePositiveHomogeneousNormal (homogeneousSection_component)
open CycleQ2SmoothRelativeFrames (sectionCoefficients)
open CycleQ2WeightedChartTransition (evaluate evaluateAlg evaluate_eq_normalized)

attribute [local instance] CycleQ2SharedNativeConormalFaces.structuralModule

variable {K : Type} [Field K] (φ : CoeffRing →+* K)


def polynomialSection (n : ℕ) (V : (threefold φ).Opens) (p : PolynomialSpace (K := K) n) :
    Γ(twist φ (n : ℤ),V) :=
  homogeneousSection φ (quotient φ p.val) (quotient_mem_grade φ p.val p.property) V

theorem polynomialSection_component (n : ℕ) (V : (threefold φ).Opens)
    (p : PolynomialSpace (K := K) n) (i : Fin 4) :
    component (cocycle φ n) i V (polynomialSection φ n V p) =
      evaluate φ i (V ⊓ coordinateOpen φ i) inf_le_right p.val :=
  (homogeneousSection_component φ (quotient φ p.val)
    (quotient_mem_grade φ p.val p.property) i V).trans
      (evaluate_eq_normalized φ i (V ⊓ coordinateOpen φ i) inf_le_right p.val p.property).symm

/-- Original polynomial-to-section map, with genuine structural K scalars. -/
def sectionLinear (n : ℕ) (V : (threefold φ).Opens) :
    PolynomialSpace (K := K) n →ₗ[K] Γ(twist φ (n : ℤ),V) where
  toFun := polynomialSection φ n V
  map_add' p q := by
    apply component_injective (cocycle φ n) V
    intro i
    exact (polynomialSection_component φ n V (p + q) i).trans
      ((map_add (evaluate φ i (V ⊓ coordinateOpen φ i) inf_le_right) p.val q.val).trans
        ((congrArg₂ (fun x y : Γ(threefold φ,V ⊓ coordinateOpen φ i) => x + y)
          (polynomialSection_component φ n V p i).symm
          (polynomialSection_component φ n V q i).symm).trans
            (component_add (cocycle φ n) i V _ _).symm))
  map_smul' a p := by
    apply component_injective (cocycle φ n) V
    intro i
    let W := V ⊓ coordinateOpen φ i
    letI : Algebra K Γ(threefold φ,V) := (sectionCoefficients (toBase φ) V).toAlgebra
    letI : Algebra K Γ(threefold φ,W) := (sectionCoefficients (toBase φ) W).toAlgebra
    have hc : (threefold φ).presheaf.map (homOfLE (show W ≤ V from inf_le_left)).op
        (sectionCoefficients (toBase φ) V a) = sectionCoefficients (toBase φ) W a :=
      (CycleQ2RelativeAffineOverlap.restrict (toBase φ) (show W ≤ V from inf_le_left)).commutes a
    have he : evaluate φ i W inf_le_right ((a • p).val) =
        sectionCoefficients (toBase φ) W a * evaluate φ i W inf_le_right p.val :=
      map_smul (evaluateAlg φ i W inf_le_right) a p.val
    have hs : component (cocycle φ n) i V (a • polynomialSection φ n V p) =
        sectionCoefficients (toBase φ) W a *
          component (cocycle φ n) i V (polynomialSection φ n V p) :=
      (component_smul (cocycle φ n) i V (sectionCoefficients (toBase φ) V a) _).trans
        (congrArg (fun r : Γ(threefold φ,W) =>
          r * component (cocycle φ n) i V (polynomialSection φ n V p)) hc)
    exact (polynomialSection_component φ n V (a • p) i).trans
      (he.trans ((congrArg (fun x : Γ(threefold φ,W) => sectionCoefficients (toBase φ) W a * x)
        (polynomialSection_component φ n V p i).symm).trans hs.symm))

end CycleQ2NativeHomogeneousSectionLinear

#print axioms CycleQ2NativeHomogeneousSectionLinear.sectionLinear

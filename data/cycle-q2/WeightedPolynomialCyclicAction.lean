import Proposal.GeometricWeightedSexticAction

/-! Exact weighted polynomial carrier and the original diagonal cyclic
substitution, isolated from native section-action proofs. Public names
and original grading/coefficient actions are retained. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2NativeHomogeneousSectionLinear
open MvPolynomial
open CycleQ2GeometricIncidenceProj (geometricWeight)
variable {K : Type} [Field K]
abbrev PolynomialSpace (n : ℕ) := weightedHomogeneousSubmodule K geometricWeight n
end CycleQ2NativeHomogeneousSectionLinear

namespace CycleQ2NativeTwistPolynomialAction
open MvPolynomial
open CycleQ2NativeHomogeneousSectionLinear (PolynomialSpace)
open CycleQ2SeedCyclicAction (polynomialAction)
open CycleQ2GenericOrbitAction (acts_on_grade polynomial_cube)
variable {K : Type} [Field K] (z : K) (hz : z ^ 3 = 1)

/-- The original polynomial action on the actual weighted degree-n submodule. -/
def polynomialLinear (n : ℕ) : Module.End K (PolynomialSpace (K := K) n) where
  toFun p := ⟨polynomialAction z p.val, acts_on_grade z p.property⟩
  map_add' p q := Subtype.ext (map_add (polynomialAction z) p.val q.val)
  map_smul' a p := Subtype.ext (map_smul (polynomialAction z) a p.val)

@[simp] theorem polynomialLinear_val (n : ℕ) (p : PolynomialSpace (K := K) n) :
    (polynomialLinear z n p).val = polynomialAction z p.val := rfl

include hz in
theorem polynomialLinear_cube (n : ℕ) (p : PolynomialSpace (K := K) n) :
    polynomialLinear z n (polynomialLinear z n (polynomialLinear z n p)) = p :=
  Subtype.ext (polynomial_cube z hz p.val)


end CycleQ2NativeTwistPolynomialAction

#print axioms CycleQ2NativeTwistPolynomialAction.polynomialLinear_cube

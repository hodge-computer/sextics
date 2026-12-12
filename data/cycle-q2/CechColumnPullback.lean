import Proposal.CechFixedH3Dimension

/-! The exact public Čech-de Rham column action, exposed on the original
ordinary Čech cohomology complex before specializing the scheme. This
isolates a large definitional carrier comparison from geometric instances.
Prepared with OpenAI ChatGPT assistance. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2CechColumnPullback
open AlgebraicGeometry CategoryTheory
open HodgeComputer.CechDeRham
universe u
variable {K : Type u} [Field K] [CharZero K] {X : Scheme.{u}} [X.IsSeparated]
    {s : X ⟶ Spec (CommRingCat.of K)} {g : X ⟶ X}
    (hs : g ≫ s = s) (U : FinAffineCover X)
    (hU : ∀ i, U.open_ i ≤ g ⁻¹ᵁ U.open_ i)

def columnAction (p : ℕ) :
    KChainMap (cechCohomComplex s U.open_ p) (cechCohomComplex s U.open_ p) :=
  (CycleQ2CechFixedH3Dimension.action hs U hU).columnMap p

omit [CharZero K] [X.IsSeparated] in
@[simp] theorem columnAction_ofNat (p q : ℕ)
    (c : (cechCohomComplex s U.open_ p).obj (Int.ofNat q))
    (α : Fin (q + 1) → Fin U.m) :
    (columnAction hs U hU p).f (Int.ofNat q) c α =
      deRhamMap (secPullback hs
        (CycleQ2RelativeHodgePullback.inter_le U.open_ U.open_ id hU α)) p (c α) := rfl

/-- The literal fixed kernel on the original ordinary column is the
public fixed-column carrier, before specializing any geometric scheme. -/
def fixedEquiv (p : ℕ) (q : ℤ) :
    LinearMap.ker ((columnAction hs U hU p).mapH q - LinearMap.id) ≃ₗ[K]
      CycleQ2CechFixedH3Dimension.FixedColumn hs U hU p q :=
  LinearEquiv.refl K _

@[simp] theorem fixedEquiv_apply_val (p : ℕ) (q : ℤ)
    (x : LinearMap.ker ((columnAction hs U hU p).mapH q - LinearMap.id)) :
    (fixedEquiv hs U hU p q x).val = x.val := rfl

@[simp] theorem fixedEquiv_symm_apply_val (p : ℕ) (q : ℤ)
    (x : CycleQ2CechFixedH3Dimension.FixedColumn hs U hU p q) :
    ((fixedEquiv hs U hU p q).symm x).val = x.val := rfl

end CycleQ2CechColumnPullback
#print axioms CycleQ2CechColumnPullback.columnAction
#print axioms CycleQ2CechColumnPullback.fixedEquiv

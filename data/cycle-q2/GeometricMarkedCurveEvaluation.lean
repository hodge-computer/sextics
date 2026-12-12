import Proposal.GeometricCechRegularOneForms
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Extending a marked evaluation from regular forms to de Rham cohomology -/

noncomputable section
namespace CycleQ2CechRegularOneForms
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) (hX : Nonempty (FinAffineCover X)) (U : FinAffineCover X)

/-- Closed regular one-forms on the chosen affine cover. -/
def closedRegularForms : Submodule K (cechObj sX U.open_ 1 0) :=
  LinearMap.ker (cechDiff sX U.open_ 1 0) ⊓ LinearMap.ker (cechDeRhamDH sX U 1 0)

private def regularCycles : closedRegularForms sX U →ₗ[K] (cechDeRhamComplex sX U).cycles 1 where
  toFun ω := ⟨regularCochain sX U ω, regularCochain_closed sX U ω ω.2.1 ω.2.2⟩
  map_add' x y := by
    apply Subtype.ext
    funext p q h
    change (cechDeRhamBicomplex sX U).totSingle (rfl : 1 + 0 = 1) (x.val + y.val) p q h =
      regularCochain sX U x p q h + regularCochain sX U y p q h
    by_cases hp : p = 1 <;> by_cases hq : q = 0 <;> subst_vars <;>
      simp [regularCochain, KBicomplex.totSingle, *]
    rfl
  map_smul' a x := by
    apply Subtype.ext
    funext p q h
    change (cechDeRhamBicomplex sX U).totSingle (rfl : 1 + 0 = 1) (a • x.val) p q h = a • regularCochain sX U x p q h
    by_cases hp : p = 1 <;> by_cases hq : q = 0 <;> subst_vars <;>
      simp [regularCochain, KBicomplex.totSingle, *]
    rfl

/-- Include closed regular forms into the common, cover-independent de Rham group. -/
def regularClassMap : closedRegularForms sX U →ₗ[K] H_dR sX hX 1 :=
  (H_dR_equiv sX hX U 1).toLinearMap.comp
    (((cechDeRhamComplex sX U).boundariesInCycles 1).mkQ.comp (regularCycles sX U))

/-- A functional defined on regular one-forms, such as a tangent evaluation,
extends to the full space used to contract the curve factor of the graph. -/
theorem exists_extension_to_deRham [CharZero K] [IsIntegral X] [IsProper sX]
    (ev : closedRegularForms sX U →ₗ[K] K) :
    ∃ l : H_dR sX hX 1 →ₗ[K] K, ∀ ω, l (regularClassMap sX hX U ω) = ev ω := by
  have hi : Function.Injective (regularClassMap sX hX U) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro ω hw
    apply Subtype.ext
    by_contra hn
    exact regularClass_ne_zero sX U hX ω ω.2.1 ω.2.2 hn hw
  obtain ⟨l, hl⟩ := LinearMap.dualMap_surjective_of_injective hi ev
  exact ⟨l, LinearMap.congr_fun hl⟩

end CycleQ2CechRegularOneForms
end
#print axioms CycleQ2CechRegularOneForms.exists_extension_to_deRham

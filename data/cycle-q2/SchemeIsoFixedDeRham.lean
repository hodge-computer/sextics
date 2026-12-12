import Proposal.KComplexPointwiseEquiv
import HodgeComputer.Constructions.CechDeRham.Complex

/-!
# Fixed de Rham cohomology under an actual scheme isomorphism

The equivalence uses the original public pullback maps in both directions.
An actual intertwining identity of scheme morphisms transports the literal
fixed kernel, with no assumption about dimensions or a chosen presentation.

Prepared with OpenAI ChatGPT assistance. Development elaboration and
independent kernel replay are recorded separately from full verification.
-/

set_option autoImplicit false

noncomputable section
namespace CycleQ2SchemeIsoFixedDeRham

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham Module

universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}} [X.IsSeparated] [Y.IsSeparated]
  {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
  (e : X ≅ Y) (he : e.hom ≫ sY = sX)
  (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))

include he in
omit [X.IsSeparated] [Y.IsSeparated] in
theorem inverse_over : e.inv ≫ sX = sY := by
  rw [← he, e.inv_hom_id_assoc]

theorem pullback_congr {f g : X ⟶ Y} (hfg : f = g)
    (hf : f ≫ sY = sX) (hg : g ≫ sY = sX) (n : ℤ) :
    H_dR_pullback hf hX hY n = H_dR_pullback hg hX hY n := by
  subst g
  rfl

/-- The forward map is exactly pullback by the given isomorphism. -/
def cohomologyEquiv (n : ℤ) : H_dR sY hY n ≃ₗ[K] H_dR sX hX n :=
  { H_dR_pullback he hX hY n with
    invFun := H_dR_pullback (inverse_over e he) hY hX n
    left_inv x := by
      change H_dR_pullback (inverse_over e he) hY hX n (H_dR_pullback he hX hY n x) = x
      rw [← LinearMap.comp_apply, ← H_dR_pullback_comp]
      simp only [Iso.inv_hom_id, H_dR_pullback_id, LinearMap.id_apply]
    right_inv x := by
      change H_dR_pullback he hX hY n (H_dR_pullback (inverse_over e he) hY hX n x) = x
      rw [← LinearMap.comp_apply, ← H_dR_pullback_comp]
      simp only [Iso.hom_inv_id, H_dR_pullback_id, LinearMap.id_apply] }

@[simp] theorem cohomologyEquiv_apply (n : ℤ) (x : H_dR sY hY n) :
    cohomologyEquiv e he hX hY n x = H_dR_pullback he hX hY n x := rfl

variable {τX : X ⟶ X} {τY : Y ⟶ Y}
  (hτX : τX ≫ sX = sX) (hτY : τY ≫ sY = sY)
  (hτ : e.hom ≫ τY = τX ≫ e.hom)

include hτ in
theorem cohomologyEquiv_intertwines (n : ℤ) (x : H_dR sY hY n) :
    cohomologyEquiv e he hX hY n (H_dR_pullback hτY hY hY n x) =
      H_dR_pullback hτX hX hX n (cohomologyEquiv e he hX hY n x) := by
  simp only [cohomologyEquiv_apply]
  rw [← LinearMap.comp_apply, ← H_dR_pullback_comp,
    ← LinearMap.comp_apply, ← H_dR_pullback_comp]
  congr 1
  exact pullback_congr hX hY hτ _ _ n

/-- The fixed spaces are the exact kernels of the original pullback minus identity. -/
def fixedCohomologyEquiv (n : ℤ) :
    LinearMap.ker (H_dR_pullback hτY hY hY n - LinearMap.id) ≃ₗ[K]
      LinearMap.ker (H_dR_pullback hτX hX hX n - LinearMap.id) :=
  CycleQ2KComplexPointwiseEquiv.fixedKernelEquiv (cohomologyEquiv e he hX hY n)
    (H_dR_pullback hτY hY hY n) (H_dR_pullback hτX hX hX n)
    (cohomologyEquiv_intertwines e he hX hY hτX hτY hτ n)

include he hτ in
theorem finite_dimension_transfer (n : ℤ)
    [Module.Finite K (LinearMap.ker (H_dR_pullback hτX hX hX n - LinearMap.id))]
    (b : ℕ) (hb : finrank K (LinearMap.ker (H_dR_pullback hτX hX hX n - LinearMap.id)) ≤ b) :
    Module.Finite K (LinearMap.ker (H_dR_pullback hτY hY hY n - LinearMap.id)) ∧
      finrank K (LinearMap.ker (H_dR_pullback hτY hY hY n - LinearMap.id)) ≤ b := by
  let E := fixedCohomologyEquiv e he hX hY hτX hτY hτ n
  exact ⟨Module.Finite.of_surjective E.symm.toLinearMap E.symm.surjective,
    E.finrank_eq.trans_le hb⟩

end CycleQ2SchemeIsoFixedDeRham
end

#print axioms CycleQ2SchemeIsoFixedDeRham.cohomologyEquiv
#print axioms CycleQ2SchemeIsoFixedDeRham.fixedCohomologyEquiv
#print axioms CycleQ2SchemeIsoFixedDeRham.finite_dimension_transfer

import Proposal.SchemeIsoFixedDeRham

/-! Transfer the entire finite-rank proposition before specializing the
schemes, degree, or coefficient field. Prepared with OpenAI ChatGPT assistance. -/
set_option autoImplicit false
noncomputable section
namespace CycleQ2SchemeIsoFixedBound
open AlgebraicGeometry CategoryTheory Module
open HodgeComputer.CechDeRham
universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}} [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    (e : X ≅ Y) (he : e.hom ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    {τX : X ⟶ X} {τY : Y ⟶ Y}
    (hτX : τX ≫ sX = sX) (hτY : τY ≫ sY = sY)
    (hτ : e.hom ≫ τY = τX ≫ e.hom)

include he hτ in
theorem transfer (n : ℤ) (b : ℕ)
    (hb : Module.Finite K (LinearMap.ker (H_dR_pullback hτX hX hX n - LinearMap.id)) ∧
      finrank K (LinearMap.ker (H_dR_pullback hτX hX hX n - LinearMap.id)) ≤ b) :
    Module.Finite K (LinearMap.ker (H_dR_pullback hτY hY hY n - LinearMap.id)) ∧
      finrank K (LinearMap.ker (H_dR_pullback hτY hY hY n - LinearMap.id)) ≤ b := by
  let := hb.1
  exact CycleQ2SchemeIsoFixedDeRham.finite_dimension_transfer
    e he hX hY hτX hτY hτ n b hb.2

end CycleQ2SchemeIsoFixedBound
end

#print axioms CycleQ2SchemeIsoFixedBound.transfer

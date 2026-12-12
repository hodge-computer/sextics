import Proposal.SchemeIsoFixedDeRham
import Proposal.NativeFixedWeightedH3

/-!
# Transport of the fixed-space bound across an equivariant isomorphism

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-! Transfer the entire finite-rank proposition before specializing the
schemes, degree, or coefficient field. Prepared with OpenAI ChatGPT assistance. -/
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

/-!
## Transport the actual four-column bound before specializing the field

The four geometric column proofs and the fixed-kernel comparison are
composed over an arbitrary coefficient field. The result only asks for
the original geometric certificates and the actual equivariant scheme
isomorphism. Prepared with OpenAI ChatGPT assistance.
-/

noncomputable section
namespace CycleQ2NativeWeightedFixedH3Transport

open AlgebraicGeometry CategoryTheory MvPolynomial Module
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold toBase vertexCoefficient)
open CycleQ2GenericOrbitAction (modelIso model_over)

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)
    (h : IsUnit (φ vertexCoefficient))
    (hg : ∀ i : Fin 4, Ideal.span (Set.range (fun j : Fin 4 =>
      CycleQ2HodgeEuler.chartMap φ i (pderiv j (CycleQ2HodgeEuler.F φ i)))) = ⊤)
    (z : K) (hz : z ^ 3 = 1) (hz1 : z ≠ 1)
    (hd : IsUnit (φ (CycleQ2HiggsJacobianFrames.frameDet 6 1)))

local instance modelSeparated : (threefold φ).IsSeparated := by
  change (Proj _).IsSeparated
  infer_instance

variable {T : Scheme} [T.IsSeparated]
    (sT : T ⟶ Spec (CommRingCat.of K)) (e : threefold φ ≅ T)
    (he : e.hom ≫ sT = toBase φ) {τ : T ⟶ T}
    (hτ : τ ≫ sT = sT)
    (heτ : e.hom ≫ τ = (modelIso φ z hz).hom ≫ e.hom)

include h hg hz1 hd he heτ in
/-- The literal fixed de Rham kernel on the target of an equivariant
isomorphism has the bound supplied by the four original columns. -/
theorem finite_finrank_le
    (coverM : Nonempty (FinAffineCover (threefold φ)))
    (coverT : Nonempty (FinAffineCover T)) :
    Module.Finite K (LinearMap.ker
      (H_dR_pullback hτ coverT coverT 3 - LinearMap.id)) ∧
      finrank K (LinearMap.ker
        (H_dR_pullback hτ coverT coverT 3 - LinearMap.id)) ≤ 66 :=
  CycleQ2SchemeIsoFixedBound.transfer e he coverM coverT
    (model_over φ z hz) hτ heτ 3 66
    (CycleQ2NativeFixedWeightedH3.finite_finrank_le
      φ h hg z hz hz1 hd coverM)

end CycleQ2NativeWeightedFixedH3Transport
end

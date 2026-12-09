import Proposal.NativeFixedWeightedH3
import Proposal.SchemeIsoFixedBound

/-!
# Transport the actual four-column bound before specializing the field

The four geometric column proofs and the fixed-kernel comparison are
composed over an arbitrary coefficient field. The result only asks for
the original geometric certificates and the actual equivariant scheme
isomorphism. Prepared with OpenAI ChatGPT assistance.
-/

set_option autoImplicit false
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

#print axioms CycleQ2NativeWeightedFixedH3Transport.finite_finrank_le

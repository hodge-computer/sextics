import Proposal.GeometricMovingConormalQuotient
import Proposal.PencilMarkedCurveDivisorResidue

/-! The moving residue construction's quotient differential is bijective on
each actual pivot and minor chart, with the Cartier differential in the first
slot. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
noncomputable section
namespace CycleQ2PencilMarkedCurveNativeAdjunction
open CycleQ2PencilMarkedCurveJacobianFrame CycleQ2PencilMarkedCurveMinorOpens
  CycleQ2PencilMarkedCurveDivisorChart CycleQ2PencilMarkedCurveDivisorForms
  CycleQ2PencilMarkedCurveDivisorResidue CycleQ2GeometricAffineOverlap
  CycleQ2LiteralMovingResidueAdjunction

variable {R : Type} [CommRing R] [Algebra ℂ R] (s : R)
private def wedge : Ω[R⁄ℂ] →ₗ[R] ⋀[R]^2 Ω[R⁄ℂ] := by
  let a := KaehlerDifferential.D ℂ R s
  let F := exteriorPower.ιMulti R 2 (M := Ω[R⁄ℂ])
  have upd (b : Ω[R⁄ℂ]) : Function.update ![a,b] 1 = fun c => ![a,c] := by
    funext c j
    fin_cases j <;> rfl
  exact { toFun := fun b => F ![a,b]
          map_add' x y := by simpa only [upd x] using F.map_update_add ![a,x] 1 x y
          map_smul' c x := by
            change F ![a,c • x] = c • F ![a,x]
            simpa only [upd x] using F.map_update_smul ![a,x] 1 c x }

private def deriv := (wedge s).compDer (KaehlerDifferential.D ℂ R)
private theorem normal_zero : deriv s s = 0 :=
  (exteriorPower.ιMulti R 2).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)

variable (t : Fin 3 → ℂ) (i : Fin 4) (p : CycleQ2SegreCech.Chart) (q : Fin 3 ↪ Option (Fin 3))
abbrev native := quotientDifferential (equation t i p q) (deriv (equation t i p q)) (normal_zero (equation t i p q))

private def closedEquiv : (P t i p q ⧸ principal t i p q) ≃ₐ[ℂ] Ring t i p q :=
  { curveIso t i p q with commutes' c := (projectionAlg t i p q).commutes c }

private abbrev fromCurve := differentialEquiv (closedEquiv t i p q).symm

theorem native_agrees (k : FreeIndex q) (ω : Ω[Ring t i p q⁄ℂ]) :
    native t i p q (fromCurve t i p q ω) = residueIso t i p q k ω := by
  let e := closedEquiv t i p q
  let F := native t i p q
  have h := eq_residueIso t i p q k (F.toAddMonoidHom.comp (differentialEquiv e.symm).toAddMonoidHom)
  apply DFunLike.congr_fun (h ?_ ?_) ω
  · intro r w
    change F (differentialEquiv e.symm (projection t i p q r • w)) = r • F (differentialEquiv e.symm w)
    rw [differentialEquiv_smul,F.map_smul]
    change e.symm (e (Ideal.Quotient.mk _ r)) • _ = _
    rw [e.symm_apply_apply]
    rfl
  · intro x
    change F (differentialEquiv e.symm (KaehlerDifferential.D ℂ _ (e (Ideal.Quotient.mk _ x)))) = _
    let a := Ideal.Quotient.mk (principal t i p q) x
    have he : differentialEquiv e.symm (KaehlerDifferential.D ℂ _ (e a)) =
        KaehlerDifferential.D ℂ _ a :=
      (differentialEquiv_D e.symm (e a)).trans (congrArg (KaehlerDifferential.D ℂ _) (e.symm_apply_apply a))
    exact (congrArg F he).trans (quotientDifferential_D (equation t i p q)
      (deriv (equation t i p q)) (normal_zero (equation t i p q)) x)

theorem native_bijective : Function.Bijective (native t i p q) := by
  obtain ⟨k,_⟩ := free_unique q
  have h : Function.Bijective (native t i p q ∘ fromCurve t i p q) := by
    rw [show native t i p q ∘ fromCurve t i p q = residueIso t i p q k from funext (native_agrees t i p q k)]
    exact (residueIso t i p q k).bijective
  exact ⟨h.injective.of_comp_right (fromCurve t i p q).surjective,h.surjective.of_comp⟩

end CycleQ2PencilMarkedCurveNativeAdjunction
#print axioms CycleQ2PencilMarkedCurveNativeAdjunction.native_bijective

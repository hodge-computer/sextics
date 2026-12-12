import Proposal.GeometricIncidenceTimeCurve
import Proposal.GeometricMarkedTimeDifferential

noncomputable section

namespace CycleQ2MarkedTimeDifferential

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open CycleQ2IncidenceMonomials CycleQ2IncidenceNormalForm CycleQ2IncidenceEtaleParameter
open CycleQ2IncidenceTimeCurve
open scoped TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra

local notation "MonicCoeffs" => MvPolynomial FullSexticTailIndex ℂ

/-- The coefficient map fixes the leading coefficient of `w³` to one. -/
private abbrev monicSliceMap : Spec (CommRingCat.of MonicCoeffs) ⟶ sexticBase :=
  Spec.map (CommRingCat.ofHom (eval₂Hom C (fun e : FullInvariantIndex 6 =>
    if h : (e.val 4).val < 3 then X ⟨e,h⟩ else 1) :
    CycleQ2IncidenceTimeCurve.SexticRing →+* MonicCoeffs))

/-- A one-form detected by a marked tangent on the monic incidence time chart
remains nonzero on the fiber over the generic monic coefficients. -/
theorem marked_monic_generic (V : parameterScheme.Opens)
    (U : (pullback monicSliceMap (V.ι ≫ parameterToSextics)).Opens) (hU : IsAffineOpen U) :
    let A := Γ(pullback monicSliceMap (V.ι ≫ parameterToSextics), U)
    letI := chartAlgebra (pullback.fst monicSliceMap (V.ι ≫ parameterToSextics)) U
    let K := FractionRing MonicCoeffs
    ∀ {M : Type} [AddCommGroup M] [Module A M] [Module MonicCoeffs M] [IsScalarTower MonicCoeffs A M]
      (v : Derivation MonicCoeffs A M) (ω : Ω[A⁄MonicCoeffs]),
      v.liftKaehlerDifferential ω ≠ 0 →
      KaehlerDifferential.map MonicCoeffs K A (A ⊗[MonicCoeffs] K) ω ≠ 0 := by
  have : Smooth parameterToSextics := parameterToSextics_smooth_relative_one.smooth
  dsimp only
  intro M _ _ _ _ v ω h
  exact marked_time_generic parameterToSextics monicSliceMap V U hU v ω h

end CycleQ2MarkedTimeDifferential

#print axioms CycleQ2MarkedTimeDifferential.marked_monic_generic

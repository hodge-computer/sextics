import HodgeComputer.Constructions.FermatCover.ConicEmbedding
import HodgeComputer.Constructions.FermatCover.ConicSourceDerivations
import HodgeComputer.Constructions.FermatCover.QuotientDerivatives
import HodgeComputer.Constructions.ResidueCalculus.FiniteTrace
import HodgeComputer.Constructions.ResidueCalculus.PolynomialFamilyBridge

/-!
The moving-conic family supplies a residue primitive on the weighted quotient
for any polynomial source `A` and any `ConicSeed c`, descending to the quotient
function field via normalized trace.

Adapted from `fqlx`'s accepted Fermat-cover construction (with OpenAI ChatGPT
assistance) and `DiamondJM`'s paired-coupling specialization (with Claude Code
assistance).
-/

noncomputable section

namespace FermatCover.Conic

open Polynomial ResidueCalculus FermatCover.Seed
open scoped BigOperators

private theorem map_residue_source {K L : Type*} [Field K] [Field L]
    (φ : K →+* L) (a b c d : K) :
    φ (-(a / b - c * d / b ^ 2)) = -(φ a / φ b - φ c * φ d / (φ b) ^ 2) := by
  simp only [map_neg, map_sub, map_div₀, map_mul, map_pow]

attribute [local instance] fermatCurve_adjoinRoot_isDomain fermat_base_charZero
attribute [local instance] endpoint_adjoinRoot_isDomain endpoint_charZero
attribute [local instance] quotient_adjoinRoot_isDomain quotient_charZero

local instance (c : Coupling) : Algebra ℤ (ConicTargetField c) := Ring.toIntAlgebra _
local instance {c : Coupling} (p : ConicSeed c) : Algebra ℤ (ConicFunctionField p) :=
  Ring.toIntAlgebra _

def conicTargetDerivation {c : Coupling} (p : ConicSeed c) (j : Fin 4) :
    Derivation ℤ (ConicFunctionField p) (ConicFunctionField p) :=
  extendFiniteDerivation (L := ConicFunctionField p)
    (quotientTangent genericAlpha (genericCouplingSecond c) j)

theorem conicTargetDerivation_apply {c : Coupling} (p : ConicSeed c) (j : Fin 4)
    (x : ConicTargetField c) :
    conicTargetDerivation p j (algebraMap (ConicTargetField c) (ConicFunctionField p) x) =
      algebraMap (ConicTargetField c) (ConicFunctionField p)
        (quotientTangent genericAlpha (genericCouplingSecond c) j x) :=
  extendFiniteDerivation_apply _ x

theorem conic_finiteQuotientEvaluation {c : Coupling} (p : ConicSeed c)
    (f : MvPolynomial (Fin 5) FermatBaseField) :
    finiteQuotientEvaluation (K := ConicTargetField c) (L := ConicFunctionField p)
      (quotientProjection genericAlpha (genericCouplingSecond c)) f = conicFieldEval p f :=
  conicTargetFieldMap_residue p f

theorem conicFieldEval_polynomial {c : Coupling} (p : ConicSeed c)
    (f : MvPolynomial (Fin 5) FermatBaseField) :
    conicFieldEval p f =
      algebraMap (Polynomial (ConicCoefficientField p)) (ConicFunctionField p)
        (MvPolynomial.eval₂Hom
          (Polynomial.C.comp (algebraMap FermatBaseField (ConicCoefficientField p)))
          (conicCurve p) f) := by
  have h :
      (algebraMap (Polynomial (ConicCoefficientField p)) (ConicFunctionField p)).comp
        (MvPolynomial.eval₂Hom
          (Polynomial.C.comp (algebraMap FermatBaseField (ConicCoefficientField p)))
          (conicCurve p)) = conicFieldEval p := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, conicFieldEval]
      rfl
    · intro i
      simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', conicFieldEval,
        conicFieldCoordinate]
  exact (congrArg (fun φ : MvPolynomial (Fin 5) FermatBaseField →+*
    ConicFunctionField p => φ f) h).symm

theorem conic_gradient_evaluation {c : Coupling} (p : ConicSeed c) (j : Fin 5) :
    conicFieldEval p
        (MvPolynomial.pderiv j (weightedHypersurface genericAlpha (genericCouplingSecond c))) =
      algebraMap (Polynomial (ConicCoefficientField p)) (ConicFunctionField p)
        (gradient (C (conicAlpha p)) (C (conicSecond p)) (conicCurve p) j) := by
  rw [conicFieldEval_polynomial]
  change algebraMap (Polynomial (ConicCoefficientField p)) (ConicFunctionField p)
    (MvPolynomial.eval₂Hom
      (Polynomial.C.comp (algebraMap FermatBaseField (ConicCoefficientField p)))
      (conicCurve p)
      (integerPartial j (weightedHypersurface genericAlpha (genericCouplingSecond c)))) = _
  rw [weightedHypersurface_integerPartial_eval₂]
  change algebraMap (Polynomial (ConicCoefficientField p)) (ConicFunctionField p)
    (gradient (C (algebraMap FermatBaseField (ConicCoefficientField p) genericAlpha))
      (C (algebraMap FermatBaseField (ConicCoefficientField p) (genericCouplingSecond c)))
      (conicCurve p) j) = _
  simp only [genericAlpha, genericCouplingSecond]
  rw [← conicAlpha_base, ← conicSecond_base]

theorem conic_gradient_normal_pairing {c : Coupling} (p : ConicSeed c) :
    (∑ j, conicFieldEval p
        (MvPolynomial.pderiv j (weightedHypersurface genericAlpha (genericCouplingSecond c))) *
      algebraMap (Polynomial (ConicCoefficientField p)) (ConicFunctionField p)
        (conicNormal p j)) = 1 := by
  have h := congrArg
    (algebraMap (Polynomial (ConicCoefficientField p)) (ConicFunctionField p))
    (conicNormal_pairing p)
  simpa only [polynomialPairing, map_sum, map_mul, map_one,
    conic_gradient_evaluation] using h

theorem conic_target_residue_solution {c : Coupling} (p : ConicSeed c)
    (A : MvPolynomial (Fin 5) FermatBaseField) :
    ∃ w : Fin 4 → ConicTargetField c,
      residueDivergence (quotientTangent genericAlpha (genericCouplingSecond c))
        (quotientResidueMap genericAlpha (genericCouplingSecond c)
          (MvPolynomial.pderiv 0
            (weightedHypersurface genericAlpha (genericCouplingSecond c)))) w =
      -(quotientResidueMap genericAlpha (genericCouplingSecond c) (MvPolynomial.pderiv 0 A) /
          quotientResidueMap genericAlpha (genericCouplingSecond c)
            (MvPolynomial.pderiv 0
              (weightedHypersurface genericAlpha (genericCouplingSecond c))) -
        quotientResidueMap genericAlpha (genericCouplingSecond c) A *
          quotientResidueMap genericAlpha (genericCouplingSecond c)
            (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0
              (weightedHypersurface genericAlpha (genericCouplingSecond c)))) /
          (quotientResidueMap genericAlpha (genericCouplingSecond c)
            (MvPolynomial.pderiv 0
              (weightedHypersurface genericAlpha (genericCouplingSecond c)))) ^ 2) := by
  let π := quotientProjection genericAlpha (genericCouplingSecond c)
  let f := weightedHypersurface genericAlpha (genericCouplingSecond c)
  let ρ := finiteQuotientEvaluation (K := ConicTargetField c) (L := ConicFunctionField p) π
  let χ := algebraMap (ConicCoefficientField p) (ConicFunctionField p)
  let ψ : Fin 5 → ConicFunctionField p := fun j =>
    algebraMap (Polynomial (ConicCoefficientField p)) (ConicFunctionField p) (conicNormal p j)
  have hρ (a : MvPolynomial (Fin 5) FermatBaseField) : ρ a = conicFieldEval p a :=
    conic_finiteQuotientEvaluation p a
  have hρbase (r : FermatBaseField) : ρ (MvPolynomial.C r) =
      algebraMap FermatBaseField (ConicFunctionField p) r := by
    rw [hρ]
    simp [conicFieldEval]
  have hρX (i : Fin 5) : ρ (MvPolynomial.X i) = conicFieldCoordinate p i := by
    rw [hρ]
    simp [conicFieldEval]
  have hf : ρ f = 0 := by
    change algebraMap (ConicTargetField c) (ConicFunctionField p)
      (quotientResidueMap genericAlpha (genericCouplingSecond c) f) = 0
    rw [(quotientResidueMap_kernel genericAlpha (genericCouplingSecond c) f).mpr (dvd_refl _),
      map_zero]
  have hg0 : ρ (MvPolynomial.pderiv 0 f) ≠ 0 := by
    change algebraMap (ConicTargetField c) (ConicFunctionField p)
      (quotientResidueMap genericAlpha (genericCouplingSecond c) (integerPartial 0 f)) ≠ 0
    exact (_root_.map_ne_zero (algebraMap (ConicTargetField c) (ConicFunctionField p))).2
      (quotient_normal_ne_zero genericAlpha (genericCouplingSecond c))
  have hE (j : Fin 4) (a : MvPolynomial (Fin 5) FermatBaseField) :
      conicTargetDerivation p j (ρ a) = ρ (MvPolynomial.pderiv j.succ a) -
        ρ (MvPolynomial.pderiv j.succ f) / ρ (MvPolynomial.pderiv 0 f) *
          ρ (MvPolynomial.pderiv 0 a) := by
    change conicTargetDerivation p j (algebraMap (ConicTargetField c) (ConicFunctionField p)
      (quotientResidueMap genericAlpha (genericCouplingSecond c) a)) = _
    rw [conicTargetDerivation_apply, quotientTangent_apply]
    simp only [map_sub, map_div₀, map_mul, integerPartial_apply]
    rfl
  have hfamily : ∃ w : Fin 4 → ConicFunctionField p,
      residueDivergence (conicTargetDerivation p) (ρ (MvPolynomial.pderiv 0 f)) w =
        -(ρ (MvPolynomial.pderiv 0 A) / ρ (MvPolynomial.pderiv 0 f) -
          ρ A * ρ (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 f)) /
            (ρ (MvPolynomial.pderiv 0 f)) ^ 2) := by
    apply residue_solution_from_polynomial_curve (K := ConicTargetField c)
      π (quotientProjection_surjective genericAlpha (genericCouplingSecond c)) f A
      (conicSourceDerivation p) (conicTargetDerivation p)
      (conicEvaluationMatrix p) ψ χ (curveTime (E := ConicCoefficientField p)) 0
    · exact conicSourceDerivation_time_constant p
    · simp
    · exact hf
    · exact hg0
    · exact conicEvaluationMatrix_det_ne_zero p
    · exact conicEvaluationMatrix_normal p
    · intro k i
      rw [hρX]
      exact conicEvaluationMatrix_tangent p k i
    · simpa only [π, f, ψ, conic_finiteQuotientEvaluation] using
        conic_gradient_normal_pairing p
    · intro i r
      rw [hρbase]
      exact conicSourceDerivation_base p i r
    · exact conicSourceDerivations_commute p
    · exact hE
    · intro r
      rw [hρbase]
      exact conicCoefficient_polynomial p (algebraMap FermatBaseField (ConicCoefficientField p) r)
    · intro i
      rw [hρX]
      exact conicCurve_polynomial p i
    · exact conicNormal_polynomial p
    · exact conicSourceDerivation_eval_range p
  apply residue_solution_descends_finite
    (quotientTangent genericAlpha (genericCouplingSecond c)) (conicTargetDerivation p)
    (conicTargetDerivation_apply p)
  obtain ⟨w, hw⟩ := hfamily
  refine ⟨w, ?_⟩
  have hρmap (a : MvPolynomial (Fin 5) FermatBaseField) :
      ρ a = algebraMap (ConicTargetField c) (ConicFunctionField p)
        (quotientResidueMap genericAlpha (genericCouplingSecond c) a) := rfl
  simp_rw [hρmap] at hw
  rw [map_residue_source]
  exact hw

end FermatCover.Conic
end

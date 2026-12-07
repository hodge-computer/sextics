import Proposal.GeometricMovingCurveDivisor
import Proposal.GeometricDiagonalResidue

/-! On the complex normal chart the regular three-form is the weighted
triple-pole vertex divided by four. In particular it is closed before
restricting to the complement of the moving surface. -/

set_option maxHeartbeats 400000
noncomputable section
namespace CycleQ2MovingCurveResidue

open HodgeComputer.CechDeRham MvPolynomial KaehlerDifferential
open CycleQ2PencilFiberBoundary (F)
open CycleQ2ProtectedWeightedResidue (E)
open CycleQ2ProtectedPencilVertex (homogeneousCoords value normalInverse)
open CycleQ2ProtectedPencilSmooth (parameter)
open CycleQ2ProtectedPencilQuotient (equation numerator)
open CycleQ2ProtectedWeightedSupport (coord inverseNormal residueCoefficient)
open CycleQ2MovingCurveDivisor (normalChart chartElement chartProjection regularResidue)
open CycleQ2TriplePoleVertex (poleThreeVertex vertexCoefficient)
open CycleQ2DoublePoleWeights (sexticWeight)
attribute [local instance 2100] Algebra.toSMul

open CycleQ2DiagonalResidue (diagonal moved ev_move first_factor chart_factor)

private def scale (r : ℂ) : Fin 5 → ℂ := ![1,1,r^2,r,r^2]

private theorem characters (z r : ℂ) (hr : r^3 = 1) :
    diagonal (scale r) (equation z) = equation z ∧
    diagonal (scale r) (numerator z) = C r * numerator z := by
  have h (n : ℕ) : (C r : MvPolynomial (Fin 5) ℂ) ^ (3*n) = 1 := by
    rw [← map_pow, pow_mul, hr, one_pow, map_one]
  have h₃ : (C r : MvPolynomial (Fin 5) ℂ)^3 = 1 := h 1
  have h₆ : (C r : MvPolynomial (Fin 5) ℂ)^6 = 1 := h 2
  have h₁₂ : (C r : MvPolynomial (Fin 5) ℂ)^12 = 1 := h 4
  have h₁₀ : (C r : MvPolynomial (Fin 5) ℂ)^10 = C r := by rw [pow_succ, h 3, one_mul]
  constructor <;> simp [diagonal, scale, equation, numerator] <;> ring_nf <;> simp [h₃, h₆, h₁₂, h₁₀]
  ring

private theorem deriv_character {t : Fin 5 → ℂ} (ht : t 1 = 1)
    {q : MvPolynomial (Fin 5) ℂ} {b : ℂ} (hq : diagonal t q = C b * q) :
    diagonal t (pderiv 1 q) = C b * pderiv 1 q := by
  simpa only [ht, map_one, one_mul] using first_factor t 1 q b hq

/-- The three-form evaluated at a rotated tuple equals the original form on
the normal chart. The normal coordinate and the inverse normal derivative
have weight zero, and the other three differentials supply the determinant. -/
theorem vertex_at_translate {A : Type} [CommRing A] [Algebra ℂ A]
    (z r : ℂ) (hr : r^3 = 1) (x u : Fin 5 → A) :
    poleThreeVertex sexticWeight (aeval (moved (scale r) x)) (equation z) (numerator z) u 1 =
    poleThreeVertex sexticWeight (aeval x) (equation z) (numerator z) u 1 := by
  have ht : scale r 1 = 1 := rfl
  obtain ⟨hf,hp⟩ := characters z r hr
  have hf₀ : diagonal (scale r) (equation z) = C 1 * equation z := by simpa using hf
  have hf₂ := deriv_character ht (deriv_character ht hf₀)
  have hp₁ := deriv_character ht hp
  have ev {q : MvPolynomial (Fin 5) ℂ} {b : ℂ} (hq : diagonal (scale r) q = C b * q) :
      aeval (moved (scale r) x) q = algebraMap ℂ A b * aeval x q := by
    rw [ev_move, hq, map_mul, aeval_C]
  unfold poleThreeVertex
  simp only [vertexCoefficient, aeval_X, ev hp, ev hp₁, ev (deriv_character ht hp₁),
    ev hf₂, ev (deriv_character ht hf₂), map_one, one_mul]
  change _ • CycleQ2WeightedHorizontal.chartForm ℂ sexticWeight (moved (scale r) x) 0 [2,3,4] =
    _ • CycleQ2WeightedHorizontal.chartForm ℂ sexticWeight x 0 [2,3,4]
  rw [chart_factor, smul_smul]
  congr 1
  have h₆ : (algebraMap ℂ A r)^6 = 1 := by rw [← map_pow, show 6 = 3*2 by decide, pow_mul, hr, one_pow, map_one]
  simp [scale]
  ring_nf
  simp [h₆]

section Chart
variable (M : Type) [Field M] [Algebra E M] [Algebra ℂ M]

private def x : Fin 5 → normalChart M :=
  ![1,chartElement M (coord 0),chartProjection M 1,chartProjection M 2,chartProjection M 0]

private theorem eval_from_pencil (a : F →+* ℂ)
    (ha : (algebraMap ℂ M).comp a = (algebraMap E M).comp (algebraMap F E))
    (q : MvPolynomial (Fin 5) F) :
    (normalChart M).val (aeval (x M) (MvPolynomial.map a q)) = algebraMap E M (value q) := by
  rw [MvPolynomial.comp_aeval_apply]
  have hx : (fun i => (normalChart M).val (x M i)) = (algebraMap E M) ∘ homogeneousCoords := by
    funext i; fin_cases i <;> first | rfl | exact (map_one _).symm
  rw [hx]
  change eval₂Hom _ _ (MvPolynomial.map a q) = _
  rw [eval₂Hom_map_hom, ha]
  exact (MvPolynomial.map_eval₂Hom (algebraMap F E) homogeneousCoords (algebraMap E M) q).symm

private def invNormal (_ : Fin 5) : normalChart M := chartElement M inverseNormal

private theorem normal_at_point (i : Fin 5) :
    (normalChart M).val (invNormal M i) = algebraMap E M (normalInverse i) := rfl

private theorem chart_volume :
    CycleQ2WeightedHorizontal.chartForm ℂ sexticWeight (x M) 0 [2,3,4] =
      exteriorPower.ιMulti (normalChart M) 3
        (fun i => D ℂ (normalChart M) (chartProjection M i)) := by
  rw [CycleQ2FirstSpatialVertex.free_volume _ rfl]
  let alt := exteriorPower.ιMulti (normalChart M) 3 (M := Ω[(normalChart M)⁄ℂ])
  let v := fun i => D ℂ (normalChart M) (chartProjection M i)
  have he : (fun j : Fin 3 => D ℂ (normalChart M) (x M j.succ.succ)) =
      (v ∘ Equiv.swap (0 : Fin 3) 1) ∘ Equiv.swap 1 2 := by
    funext j; fin_cases j <;> rfl
  rw [he]
  change alt ((v ∘ Equiv.swap 0 1) ∘ Equiv.swap 1 2) = alt v
  rw [alt.map_swap _ (by decide : (1 : Fin 3) ≠ 2), alt.map_swap _ (by decide : (0 : Fin 3) ≠ 1),
    neg_neg]

/-- The cocycle on the normal patch with coefficients mapped to the chosen complex fiber. -/
def chartVertex (a : F →+* ℂ) :=
  poleThreeVertex sexticWeight (aeval (x M)) (MvPolynomial.map a (equation parameter))
    (MvPolynomial.map a (numerator parameter)) (invNormal M) 1

theorem chartVertex_closed (a : F →+* ℂ)
    (ha : (algebraMap ℂ M).comp a = (algebraMap E M).comp (algebraMap F E)) :
    deRhamDiff ℂ (normalChart M) 3 (chartVertex M a) = 0 := by
  apply CycleQ2TriplePoleVertex.poleThreeVertex_closed _ _ _ _ _ 1 0 (by decide)
  · rw [aeval_X]; rfl
  · apply (show Function.Injective (normalChart M).val from Subtype.val_injective)
    rw [eval_from_pencil M a ha, CycleQ2ProtectedPencilVertex.equation_vanishes, map_zero, map_zero]
  · apply (show Function.Injective (normalChart M).val from Subtype.val_injective)
    rw [map_mul, normal_at_point, pderiv_map, eval_from_pencil M a ha, ← map_mul,
      CycleQ2ProtectedPencilVertex.inverse_gradient, map_one, map_one]

theorem chartVertex_eq (a : F →+* ℂ)
    (ha : (algebraMap ℂ M).comp a = (algebraMap E M).comp (algebraMap F E)) :
    chartVertex M a = (4 : ℂ) • regularResidue M := by
  let f := equation parameter
  let p := numerator parameter
  let ev : MvPolynomial (Fin 5) ℂ →ₐ[ℂ] normalChart M := aeval (x M)
  let b := MvPolynomial.map a p
  let d := MvPolynomial.map a f
  have hc : vertexCoefficient (ev b) (fun i => ev (pderiv i b)) (invNormal M)
      (fun i j => ev (pderiv i (pderiv j b))) (fun i j => ev (pderiv i (pderiv j d)))
      (fun i j k => ev (pderiv i (pderiv j (pderiv k d)))) 1 = 4 * chartElement M residueCoefficient := by
    apply (show Function.Injective (normalChart M).val from Subtype.val_injective)
    have h := congrArg (algebraMap E M) CycleQ2ProtectedPencilVertex.vertexCoefficient_eq
    simp only [vertexCoefficient, map_mul, map_sub, map_add, map_pow, map_ofNat] at h
    simp only [vertexCoefficient, ev, b, d, p, f, pderiv_map, map_mul, map_sub, map_add, map_pow,
      map_ofNat, eval_from_pencil M a ha, normal_at_point]
    exact h.trans (congrArg (fun t => (4 : M) * algebraMap E M t)
      CycleQ2ProtectedWeightedSupport.generic_residueCoefficient.symm)
  unfold chartVertex poleThreeVertex
  simp only [aeval_X]
  rw [hc]
  change _ • CycleQ2WeightedHorizontal.chartForm ℂ sexticWeight (x M) 0 [2,3,4] = _
  rw [chart_volume, regularResidue, ← smul_assoc]
  congr 1
  simp [Algebra.smul_def, map_ofNat]

theorem closed_of_compatible_constants (a : F →+* ℂ)
    (ha : (algebraMap ℂ M).comp a = (algebraMap E M).comp (algebraMap F E)) :
    deRhamDiff ℂ (normalChart M) 3 (regularResidue M) = 0 := by
  have h := chartVertex_closed M a ha
  rw [chartVertex_eq M a ha, map_smul] at h
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

end Chart

theorem regularResidue_closed (z : ℂ) (hz : Transcendental ℚ z) :
    letI : Algebra ℂ (AlgebraicClosure E) := (CycleQ2PencilAlgebraicDescent.complexScalars z hz).toAlgebra
    deRhamDiff ℂ (normalChart (AlgebraicClosure E)) 3 (regularResidue (AlgebraicClosure E)) = 0 := by
  let : Algebra ℂ (AlgebraicClosure E) := (CycleQ2PencilAlgebraicDescent.complexScalars z hz).toAlgebra
  let a := CycleQ2PencilAlgebraicDescent.complexCoefficients z hz
  have ha : (algebraMap ℂ (AlgebraicClosure E)).comp a =
      (algebraMap E (AlgebraicClosure E)).comp (algebraMap F E) :=
    CycleQ2PencilAlgebraicDescent.scalars_coefficients z hz
  exact closed_of_compatible_constants (AlgebraicClosure E) a ha

/-- Sum of the three normalized chart translates, including the chart factor four. -/
def averagedVertex (M : Type) [Field M] [Algebra E M] [Algebra ℂ M] (z r : ℂ) :
    deRhamModule ℂ (normalChart M) 3 :=
  let V := fun s => poleThreeVertex sexticWeight (aeval (moved (scale s) (x M)))
    (equation z) (numerator z) (invNormal M) 1
  (1/12 : ℂ) • (V 1 + V r + V (r^2))

private theorem normalized_average (M : Type) [Field M] [Algebra E M] [Algebra ℂ M]
    (a : F →+* ℂ) (ha : (algebraMap ℂ M).comp a = (algebraMap E M).comp (algebraMap F E))
    (z r : ℂ) (hr : r^3 = 1)
    (hf : MvPolynomial.map a (equation parameter) = equation z)
    (hp : MvPolynomial.map a (numerator parameter) = numerator z) :
    averagedVertex M z r = regularResidue M := by
  have h := chartVertex_eq M a ha
  unfold chartVertex at h
  rw [hf,hp] at h
  have hr₂ : (r^2)^3 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hr, one_pow]
  unfold averagedVertex
  dsimp only
  rw [vertex_at_translate z 1 (one_pow _) (x M) (invNormal M),
    vertex_at_translate z r hr (x M) (invNormal M),
    vertex_at_translate z (r^2) hr₂ (x M) (invNormal M), h]
  module

/-- On the prescribed complex fiber the protected regular residue is literally
the normalized average of the three translated vertices. -/
theorem averaged_vertex_eq (z : ℂ) (hz : Transcendental ℚ z) (r : ℂ) (hr : r^3 = 1) :
    letI : Algebra ℂ (AlgebraicClosure E) := (CycleQ2PencilAlgebraicDescent.complexScalars z hz).toAlgebra
    averagedVertex (AlgebraicClosure E) z r = regularResidue (AlgebraicClosure E) := by
  let : Algebra ℂ (AlgebraicClosure E) := (CycleQ2PencilAlgebraicDescent.complexScalars z hz).toAlgebra
  exact normalized_average (AlgebraicClosure E) (CycleQ2PencilAlgebraicDescent.complexCoefficients z hz)
    (CycleQ2PencilAlgebraicDescent.scalars_coefficients z hz) z r hr
    (CycleQ2PencilAlgebraicDescent.complex_polynomials z hz).1
    (CycleQ2PencilAlgebraicDescent.complex_polynomials z hz).2

end CycleQ2MovingCurveResidue

#print axioms CycleQ2MovingCurveResidue.regularResidue_closed
#print axioms CycleQ2MovingCurveResidue.averaged_vertex_eq

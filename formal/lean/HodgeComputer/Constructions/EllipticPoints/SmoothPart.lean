import HodgeComputer.Constructions.EllipticPoints.SmoothLift

/-!
# Smoothness over ℂ of every standard affine chart

The ratios generate the degree-zero localization. Lifting a tuple
across a square-zero ideal gives a lift of the induced chart map
because the chosen denominator lifts to a unit.
-/

noncomputable section
namespace EllipticPoints.Projective
open MvPolynomial HomogeneousLocalization

theorem ratio_surjective (i : Index) :
    Function.Surjective (aeval (ratio i) : P →ₐ[ℂ] Part (c i)) := by
  intro u
  obtain ⟨n,s,hs,rfl⟩ := Away.mk_surjective grade (c_mem i) u
  have hs' : s ∈ grade n := by simpa using hs
  obtain ⟨p,hp,he⟩ := hs'
  change q p = s at he
  subst s
  exact ⟨p,ratio_eval i p hp⟩

theorem patch_finite_type (i : Index) : Algebra.FiniteType ℂ (Part (c i)) :=
  Algebra.FiniteType.of_surjective _ (ratio_surjective i)

variable {B : Type} [CommRing B] [Algebra ℂ B] {x : Index → B} {i : Index}

theorem ratio_ext {φ ψ : Part (c i) →ₐ[ℂ] B}
    (h : ∀ j, φ (ratio i j) = ψ (ratio i j)) : φ = ψ := by
  apply AlgHom.ext
  intro v
  obtain ⟨p,rfl⟩ := ratio_surjective i v
  rw [eval_map, eval_map, show φ ∘ ratio i = ψ ∘ ratio i from funext h]

def chartEvaluation (hx : equation x = 0) (hi : IsUnit (x i)) : Part (c i) →ₐ[ℂ] B :=
  (Forms.awayLift (evaluate hx) (c i) (by rw [evaluate_c]; exact hi)).comp (valPart _)

theorem chartEvaluation_ratio (hx : equation x = 0) (hi : IsUnit (x i)) (j : Index) :
    x i * chartEvaluation hx hi (ratio i j) = x j := by
  let L := Forms.awayLift (evaluate hx) (c i) (by rw [evaluate_c]; exact hi)
  have h (k : Index) : L (algebraMap Cone (Localization.Away (c i)) (c k)) = x k :=
    (AlgHom.congr_fun (Forms.awayLift_comp (evaluate hx) (c i)
      (by rw [evaluate_c]; exact hi)) (c k)).trans (evaluate_c hx k)
  have hu := congrArg L (IsLocalization.Away.mul_invSelf (S := Localization.Away (c i)) (c i))
  rw [map_mul, h, map_one] at hu
  change x i * L (valPart _ _) = _
  rw [val_ratio, map_mul, h, mul_left_comm, hu, mul_one]

theorem rescale_chart (hx : equation x = 0) (hi : x i = 1) (j : Index) :
    chartEvaluation hx (show IsUnit (x i) by rw [hi]; exact isUnit_one) (ratio i j) = x j := by
  have h := chartEvaluation_ratio hx (show IsUnit (x i) by rw [hi]; exact isUnit_one) j
  simpa only [hi, one_mul] using h

theorem patch_formally_smooth (i : Index) : Algebra.FormallySmooth ℂ (Part (c i)) := by
  rw [Algebra.FormallySmooth.iff_comp_surjective]
  intro A _ _ L hL φ
  let z := φ ∘ ratio i
  have hi : z i = 1 := by simp only [z, Function.comp_apply, ratio_self, map_one]
  have hz : equation z = 0 := by
    rw [← eval_F, ← eval_map, eval_F, equation_ratio, map_zero]
  obtain ⟨y,hy,hu,hπ⟩ := lift_equation L hL z hi hz
  refine ⟨chartEvaluation hy hu,ratio_ext fun k => ?_⟩
  have h := congrArg (Ideal.Quotient.mkₐ ℂ L) (chartEvaluation_ratio hy hu k)
  rw [map_mul, show Ideal.Quotient.mkₐ ℂ L (y i) = 1 from (congrFun hπ i).trans hi,
    one_mul] at h
  exact h.trans (congrFun hπ k)

theorem patch_smooth (i : Index) : Algebra.Smooth ℂ (Part (c i)) where
  formallySmooth := patch_formally_smooth i
  finitePresentation := Algebra.FinitePresentation.of_finiteType.mp (patch_finite_type i)

end EllipticPoints.Projective

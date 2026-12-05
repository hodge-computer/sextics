import Proposal.GeometricDoublePoleWeights

/-! The normalized three-form on the first spatial derivative chart. -/
noncomputable section
namespace CycleQ2FirstSpatialVertex

open CycleQ2WeightedHorizontal CycleQ2DoublePoleWeights KaehlerDifferential
open HodgeComputer.CechDeRham MvPolynomial

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- On the frame `x₀=1`, the oriented `x₁` vertex has the three free
coordinate differentials `dx₂ ∧ dx₃ ∧ dx₄`, in this order. -/
theorem free_volume (x : Fin 5 → A) (hx : x 0 = 1) :
    chartForm k sexticWeight x 0 [2,3,4] = exteriorPower.ιMulti A 3
      (fun j : Fin 3 => D k A (x j.succ.succ)) := by
  apply Subtype.ext
  change horizontal _ _ _ = ExteriorAlgebra.ιMulti A 3 _
  simp [horizontal, wedge, hx, sexticWeight, ExteriorAlgebra.ιMulti_apply,
    Matrix.vecTail]

/-- With `a F₁ = 1`, the chart density is the first normalized pole
numerator times `a³`. This identity holds before passing to a fraction field. -/
theorem normal_numerator (p p₁ f₁ f₁₁ a : A) (ha : a * f₁ = 1) :
    a^2 * p₁ - p * a^3 * f₁₁ = (f₁ * p₁ - p * f₁₁) * a^3 := by
  calc
    _ = (a * f₁) * (a^2 * p₁) - p * a^3 * f₁₁ := by rw [ha, one_mul]
    _ = _ := by ring

/-- The exact representative of the homogeneous double-pole vertex on its
native spatial chart, with the normalized numerator and free-coordinate volume. -/
theorem vertex_eq (x : Fin 5 → A) (hx : x 0 = 1) (f p : MvPolynomial (Fin 5) k)
    (a : A) (ha : a * aeval x (pderiv 1 f) = 1) :
    vertex x f p 1 a • chartForm k sexticWeight x 0 [2,3,4] =
      ((aeval x (pderiv 1 f) * aeval x (pderiv 1 p) -
        aeval x p * aeval x (pderiv 1 (pderiv 1 f))) * a^3) •
        exteriorPower.ιMulti A 3 (fun j : Fin 3 => D k A (x j.succ.succ)) := by
  rw [free_volume x hx, vertex, normal_numerator _ _ _ _ _ ha]

end CycleQ2FirstSpatialVertex

#print axioms CycleQ2FirstSpatialVertex.vertex_eq

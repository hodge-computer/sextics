import HodgeComputer.Constructions.EllipticPoints.LogNumerators

/-!
# The two logarithmic representatives on the ambient complement

Together the equations below give the Čech total coboundary of the family
of four-forms P ιᵢΩ/(Fᵢ F). Its Čech differential has positive sign in
degree four. The formulas hold in any projective frame, including
nonconstant frame changes in rings of regular functions.
-/

noncomputable section
namespace EllipticPoints.Projective
open Interior MvPolynomial HodgeComputer.CechDeRham

variable {A : Type} [CommRing A] [Algebra ℂ A] {x : Index → A}
  {i j : Index} {a b t u u' a' : A}

theorem omega_scale (t : A) (x : Index → A) :
    omegaForm (t • x) = t ^ 6 • omegaForm x := by
  rw [omegaForm, dx_scale, left₁, (cross_scale t x).horizontal₁, scale₁, omegaForm]
  rfl

theorem invF_scale (hu : aeval x F * u = 1) (hu' : aeval (t • x) F * u' = 1) :
    t^6 * u' = u := by
  rw [eval_scale homogeneous, mul_comm _ (aeval _ _), mul_assoc] at hu'
  exact left_inv_eq_right_inv ((mul_comm _ _).trans hu') hu

theorem doublePole_scale (hu : aeval x F * u = 1) (hu' : aeval (t • x) F * u' = 1) :
    doublePole (t • x) u' = doublePole x u := by
  apply Subtype.ext
  change (aeval (t • x) numerator * (u' * u')) • omegaForm (t • x) =
    (aeval x numerator * (u * u)) • omegaForm x
  rw [omega_scale, smul_smul, eval_scale numerator_homogeneous, ← invF_scale hu hu']
  module

theorem correction_scale (ht : IsUnit t)
    (ha : grad x F i * a = 1) (ha' : grad (t • x) F i * a' = 1)
    (hu : aeval x F * u = 1) (hu' : aeval (t • x) F * u' = 1) :
    correction (t • x) i a' u' = correction x i a u := by
  apply Subtype.ext
  change (aeval (t • x) numerator * a' * u') • vertexBase (t • x) i =
    (aeval x numerator * a * u) • vertexBase x i
  rw [vertexBase, vertexBase, frame₂ _ _ _ ht order (by decide), smul_smul,
    eval_scale numerator_homogeneous, ← invF_scale hu hu', ← inverse_scale ha ha']
  module

/-- The total correction is logarithmic at vertices and on overlaps. -/
theorem ambient_reduction (hu : aeval x F * u = 1)
    (ha : grad x F i * a = 1) (hb : grad x F j * b = 1) :
    (doublePole x u + deRhamDiff ℂ A 4 (correction x i a u)).val =
        a^3 • onComplement (aeval x) u (reducedNum i) ∧
    (correction x j b u - correction x i a u).val =
        (a*b) • onComplement (aeval x) u (overlapNum i j) := by
  rw [reduce_pole ha hu, reduced_on_complement ha, overlap_on_complement ha hb]
  exact ⟨rfl,rfl⟩

theorem ambient_overlap_diff (hu : aeval x F * u = 1)
    (ha : grad x F i * a = 1) (hb : grad x F j * b = 1) :
    deRhamDiff ℂ A 4 (correction x j b u - correction x i a u) =
      singlePole x j b u - singlePole x i a u := by
  rw [map_sub, ← reduce_pole ha hu, ← reduce_pole hb hu]
  abel

end EllipticPoints.Projective

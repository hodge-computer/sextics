import HodgeComputer.Constructions.DoubleOctic.Lift

/-!
# Double octics with a moving numerator

In the coordinates (s, λ, p), let J² = H + s r. The normal component
of the lifted vector is the numerator A. Its derivative contributes
2H ∂ₛA to the twisted divergence. This allows the first-order test
A r + 2G - 2H ∂ₛA = s t without assuming that A comes from the base.
The lift for a numerator constant in the normal direction is the case
where this derivative vanishes.

Extracted from kejace's complementary pencil, extending the squared
Jacobian construction of fqlx. Prepared with OpenAI Codex.
-/

namespace DoubleOctic.MovingLift

open DoubleOctic.Legal DoubleOctic.Pullback DoubleOctic.Lift ResidueCalculus Matrix
  DoubleOctic.Euler DoubleOctic.Grading DoubleOctic.SeedRelation

noncomputable section

variable {K : Type*} [Field K] [CharZero K] {k : Type} [Field k] [CharZero k]
  {B : Type*} [Field B] [CharZero B] [Algebra (Poly k) B] [IsFractionRing (Poly k) B]

/-- Transport the octic field with an arbitrary normal component. -/
theorem moving (D : I → Derivation ℤ K K) (φ : B →+* K)
    (h₀ : ∀ x, D 0 (φ x) = 0)
    (hx : ∀ (j : Fin 4) x, D j.succ.succ (φ x) = φ (dx k B j x))
    (a : K) (H G : Poly k) (hH : Pure (8,0) H) (hn : H ≠ 0) (hg : Pure (8,1) G) :
    ∃ w : Fin 4 → B, let v := velocity a φ w
      let h := φ (algebraMap (Poly k) B H)
      2 * h * fieldDivergence D v - act D v h =
        -(2 * (φ (algebraMap (Poly k) B G) - h * D 0 a)) := by
  obtain ⟨w, hw⟩ := transport D φ h₀ hx 0 (map_zero _) H G hH hn hg
  refine ⟨w, ?_⟩
  dsimp only at hw ⊢
  rw [act, Fin.sum_univ_succ, fieldDivergence, Fin.sum_univ_succ] at hw ⊢
  simp only [velocity, cons_val_zero, cons_val_succ, map_zero, h₀, mul_zero, zero_add] at hw ⊢
  linear_combination hw

variable [Algebra R K] [IsFractionRing R K] {F A : R} {U : I → K}

/-- Produce a pole-one certificate from an invertible chart at the
sextic prime. The two remainder identities compare the squared
Jacobian and the source to first order in the normal coordinate. -/
theorem of_chart (hF : F.IsHomogeneous 6) (hA : A.IsHomogeneous 6) (hf : Prime F)
    (i : I) (hi : ¬ F ∣ MvPolynomial.pderiv i F)
    (hU : U 0 = algebraMap R K F) (hreg : ∀ j, U j ∈ localRing K hf)
    (hj : (jac U).det ≠ 0) (hu : (jac U).det⁻¹ ∈ localRing K hf)
    (φ : B →+* K) (hφ : ∀ x, φ x ∈ localRing K hf)
    (h₀ : ∀ x, coords (dz K) (jac U)⁻¹ 0 (φ x) = 0)
    (hx : ∀ (j : Fin 4) x, coords (dz K) (jac U)⁻¹ j.succ.succ (φ x) = φ (dx k B j x))
    (H G : Poly k) (hH : Pure (8,0) H) (hn : H ≠ 0) (hg : Pure (8,1) G)
    (r t : K) (hr : r ∈ localRing K hf) (ht : t ∈ localRing K hf)
    (hdet : (jac U).det ^ 2 = φ (algebraMap (Poly k) B H) + U 0 * r)
    (hsource : algebraMap R K A * r + 2 * (φ (algebraMap (Poly k) B G) -
        φ (algebraMap (Poly k) B H) * coords (dz K) (jac U)⁻¹ 0 (algebraMap R K A)) =
      U 0 * t) : HodgeComputer.HasCertificate F 1 A := by
  obtain ⟨w, hw⟩ := moving _ φ h₀ hx (algebraMap R K A) H G hH hn hg
  exact finish hF hA hf i hi hU (mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hj))
    (nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hj)) hj (density_regular hf _ hu)
    (inverse_regular hf hreg hu) _ _ r t hr ht hdet hsource _ (velocity_regular hf φ hφ A w) rfl hw

end
end DoubleOctic.MovingLift

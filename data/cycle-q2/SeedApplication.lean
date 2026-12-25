import Proposal.SeedField

/-!
# A dominant family over the passive parameters

The level is generic. The polynomial path lives over a finite extension
of the four-parameter function field and embeds all five spatial variables.
-/

noncomputable section
namespace CycleWeierstrass

open MvPolynomial Algebra

variable {R E : Type} [Field R] [Field E] [Algebra R E]
  [Algebra (InputField R) E] [IsScalarTower R (InputField R) E]
  [Module.Finite (InputField R) E]

omit [Module.Finite (InputField R) E] in
theorem independent_moving (g : System →+* E)
    (hmov : ∀ i, g (moving i) = algebraMap (InputField R) E (variableAt R i)) :
    AlgebraicIndependent R ![g (parameter 0), g (parameter 1), g (parameter 2), g level] := by
  let f := (IsScalarTower.toAlgHom R (InputField R) E).comp
    (IsScalarTower.toAlgHom R (Inputs R) (InputField R))
  have hf : Function.Injective f := (algebraMap (InputField R) E).injective.comp
    (IsFractionRing.injective (Inputs R) (InputField R))
  have he : ![g (parameter 0), g (parameter 1), g (parameter 2), g level] = f ∘ X := by
    funext i
    fin_cases i
    · exact hmov 0
    · exact hmov 1
    · exact hmov 2
    · exact hmov 3
  rw [he]
  exact (algebraicIndependent_X (Fin 4) R).map hf.injOn

theorem parameter_size (R E : Type) [Field R] [Field E] [Algebra R E]
    [Algebra (InputField R) E] [IsScalarTower R (InputField R) E]
    [Module.Finite (InputField R) E] : trdeg R (Polynomial E) ≤ 5 := by
  let : Algebra.IsAlgebraic (Inputs R) (InputField R) :=
    IsLocalization.isAlgebraic (InputField R) (nonZeroDivisors (Inputs R))
  rw [← trdeg_add_eq R E, ← trdeg_add_eq R (InputField R), ← trdeg_add_eq R (Inputs R),
    (show trdeg (Inputs R) (InputField R) = 0 from trdeg_eq_zero),
    (show trdeg (InputField R) E = 0 from trdeg_eq_zero),
    Polynomial.trdeg_of_isDomain, MvPolynomial.trdeg_of_isDomain]
  simp
  norm_num

/-- The polynomial in the ambient coordinate ring, with denominators cleared. -/
def ambientIntegral (v h : R) : MvPolynomial (Fin 5) R :=
  Term.value (C v) (C h) X model

omit [Algebra (InputField R) E] [IsScalarTower R (InputField R) E]
  [Module.Finite (InputField R) E] in
theorem eval_ambientIntegral (g : System →+* E) (hg : ∀ i, g (equations i) = 0)
    (v h : R) (hv : g vParam = algebraMap R E v) (hh : g hParam = algebraMap R E h) :
    aeval (family g) (ambientIntegral v h) = Polynomial.C (20736 * g level) := by
  let ρ := (aeval (family g) : MvPolynomial (Fin 5) R →ₐ[R] Polynomial E).toRingHom
  have h₀ := Term.value_map ρ (C v) (C h) X model
  simp only [ρ, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C, aeval_X,
    Polynomial.algebraMap_apply, ← hv, ← hh] at h₀
  exact h₀.trans (full_equation g hg)

variable [CharZero R]

theorem with_family (e : Passive →+* R) (he : Function.Injective e) {P : Prop}
    (use : ∀ (E : Type) [Field E] [CharZero E] [Algebra R E] [Algebra (InputField R) E]
      [IsScalarTower R (InputField R) E] [Module.Finite (InputField R) E]
      (f : Fin 5 → Polynomial E) (b : E),
      Function.Injective (aeval f : MvPolynomial (Fin 5) R →ₐ[R] Polynomial E) →
      aeval f (ambientIntegral (1 + e (X 0)) (e (X 1))) = Polynomial.C b → P) : P := by
  apply with_lift e he
  intro E _ _ _ _ _ _ g hg hm hmov hv hh
  exact use E (family g) (20736 * g level)
    (family_injective g hg hm _ _ hv hh (independent_moving g hmov) (parameter_size R E))
    (eval_ambientIntegral g hg _ _ hv hh)

end CycleWeierstrass

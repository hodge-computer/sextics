import HodgeComputer.Constructions.EllipticPoints.Expansion
import HodgeComputer.Constructions.EllipticPoints.Skew
import HodgeComputer.Constructions.EllipticPoints.Sign

/-!
# The substituted denominator on the skew pencil

Connecting equation (22), its image under the sign involution, and the
derivative of the leading coefficient in Section 8 to the actual fields.
-/

noncomputable section
namespace EllipticPoints.PolynomialLift
open CyclicCover.Skew Change.Skew Ambient Expansion Skew Polynomial

/-- Write S* over an arbitrary extension of the parameter field, always
using the composite embedding from ℂ through Param. -/
def star (E : Type) [Field E] [Algebra Param E] (U : Poly) : E[X] :=
  let := ((algebraMap Param E).comp (algebraMap ℂ Param)).toAlgebra
  fibre (algebraMap Param E b) (algebraMap Param E c) (algebraMap Param E lam) U

theorem star_K (U : Poly) : star K U =
    fibre (algebraMap Param K b) (algebraMap Param K c) (algebraMap Param K lam) U := by
  rfl

theorem star_degree (E : Type) [Field E] [Algebra Param E] (U : Poly) :
    (star E U).natDegree ≤ U.totalDegree := by
  let := ((algebraMap Param E).comp (algebraMap ℂ Param)).toAlgebra
  exact fibre_degree _ _ _ _ le_rfl

theorem star_map_aux {L E : Type} [Field L] [Field E] [Algebra Param L] [Algebra Param E]
    (φ : L →+* E) (hφ : ∀ a : Param, φ (algebraMap Param L a) = algebraMap Param E a)
    (U : Poly) : (star L U).map φ = star E U := by
  let := ((algebraMap Param E).comp (algebraMap ℂ Param)).toAlgebra
  let := ((algebraMap Param L).comp (algebraMap ℂ Param)).toAlgebra
  have hC (a : ℂ) : φ (algebraMap ℂ L a) = algebraMap ℂ E a := hφ (algebraMap ℂ Param a)
  unfold star
  dsimp only
  rw [fibre_sum, fibre_sum, Polynomial.map_sum]
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    map_mul, map_pow, hφ, hC]

private abbrev intermediateAlgebra {F E : Type} [Field F] [Field E] [Algebra F E]
    (L : IntermediateField F E) : Algebra F L := inferInstance

/-- The usual algebra structure, supplied explicitly for the large concrete fields. -/
abbrev paramAlg (L : IntermediateField Param K) : Algebra Param L := intermediateAlgebra L

attribute [local instance] paramAlg

theorem star_map (L : IntermediateField Param K) (U : Poly) :
    (star L U).map (algebraMap L K) = star K U :=
  star_map_aux (algebraMap L K) L.val.commutes U

theorem uInf_deriv (dK : Fin 3 → Derivation ℚ K K)
    (hd : ∀ i a, dK i (algebraMap Param K a) = algebraMap Param K (d i a))
    (U S : Poly) {n : ℕ} (hu : U.totalDegree ≤ 2 * n + 3) (hs : S.totalDegree ≤ n)
    (i : Fin 3) (hi : i ≠ 2) :
    dK i (uInf (algebraMap Param K b) (algebraMap Param K c) (algebraMap Param K lam) U S n) = 0 := by
  have hc (a : ℂ) : dK i (algebraMap ℂ K a) = 0 := by
    change dK i (algebraMap Param K (algebraMap ℂ Param a)) = 0
    rw [hd, d_const, map_zero]
  have hl : dK i (algebraMap Param K lam) = 0 := by
    rw [hd, d_lam, ite_eq_right hi, map_zero]
  exact uInf_constant (dK i) hc _ _ _ hl U S hu hs

private theorem evaluate {E W : Type} [Field E] [Field W] [Algebra Param E]
    [Algebra Param W] [Algebra E W] [IsScalarTower Param E W] (φ : Base →+* W) (ξ : W)
    (hφ : ∀ a : ℂ, φ (algebraMap ℂ Base a) = algebraMap Param W (algebraMap ℂ Param a))
    (hz : ∀ i, φ (z i) = ![algebraMap Param W b, algebraMap Param W c,
      ξ, algebraMap Param W lam * ξ] i)
    (U : Poly) :
    φ (algebraMap Poly Base U) = (star E U).eval₂ (algebraMap E W) ξ := by
  let ψ : Poly →+* E[X] := MvPolynomial.eval₂Hom
    (C.comp ((algebraMap Param E).comp (algebraMap ℂ Param)))
    ![C (algebraMap Param E b), C (algebraMap Param E c), X, C (algebraMap Param E lam) * X]
  change _ = (ψ U).eval₂ _ _
  induction U using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply ℂ Poly Base,
      hφ, IsScalarTower.algebraMap_apply Param E W]
    rw [MvPolynomial.algebraMap_eq, show ψ (MvPolynomial.C a) =
      C (algebraMap Param E (algebraMap ℂ Param a)) from MvPolynomial.eval₂Hom_C _ _ _, eval₂_C]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, eval₂_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, eval₂_mul, hp]
    congr 1
    change φ (z i) = _
    rw [hz]
    simp only [ψ, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
    fin_cases i <;> simp [← IsScalarTower.algebraMap_apply Param E W]

section Evaluation

private theorem image_vars (i : Fin 4) :
    algebraMap Base Ω (z i) =
      ![algebraMap Param Ω b, algebraMap Param Ω c, algebraMap Base Ω (z 2),
        algebraMap Param Ω lam * algebraMap Base Ω (z 2)] i := by
  simp only [IsScalarTower.algebraMap_apply Base Cover Ω,
    IsScalarTower.algebraMap_apply Param Cover Ω]
  fin_cases i
  · rfl
  · rfl
  · rfl
  · change algebraMap Cover Ω (x 3) = algebraMap Cover Ω l * algebraMap Cover Ω (x 2)
    rw [← map_mul, l, div_mul_cancel₀ _ (x_ne 2)]

variable {E : Type} [Field E] [Algebra Param E] [Algebra E Ω] [IsScalarTower Param E Ω]

theorem star_eval (U : Poly) :
    algebraMap Base Ω (algebraMap Poly Base U) =
      (star E U).eval₂ (algebraMap E Ω) (algebraMap Base Ω (z 2)) := by
  refine evaluate (E := E) (algebraMap Base Ω) _ ?_ image_vars U
  intro a
  rw [← IsScalarTower.algebraMap_apply ℂ Base Ω, IsScalarTower.algebraMap_apply ℂ Param Ω]

theorem star_eval_sign (U : Poly) :
    algebraMap Base Ω (σ (algebraMap Poly Base U)) =
      (star E U).eval₂ (algebraMap E Ω) (-algebraMap Base Ω (z 2)) := by
  refine evaluate (E := E) ((algebraMap Base Ω).comp σ) _ ?_ ?_ U
  · intro a
    rw [RingHom.comp_apply, σ_const, ← IsScalarTower.algebraMap_apply ℂ Base Ω,
      IsScalarTower.algebraMap_apply ℂ Param Ω]
  · intro i
    rw [RingHom.comp_apply, σ_z, map_mul, image_vars i]
    fin_cases i <;> simp [ε]

end Evaluation
end EllipticPoints.PolynomialLift

import HodgeComputer.Constructions.EllipticPoints.LocalResidue
import HodgeComputer.Constructions.EllipticPoints.RegularResidue
import HodgeComputer.Constructions.EllipticPoints.Dehomogenize

/-!
# Normalization and orientation in the (a,v) chart

This calculation is in the regular coordinate ring, with no implicit
division. The normal derivative is 6v⁵. Substitution v = χw contributes
the factor χ because χ¹² = 1.
-/

noncomputable section
namespace EllipticPoints.Projective
open Interior Forms HodgeComputer.CechDeRham EllipticPoints.Affine

variable {A : Type} [CommRing A] [Algebra ℂ A]

theorem F_v : MvPolynomial.pderiv 5 F = 6 * MvPolynomial.X 5 ^ 5 := by
  unfold F equation
  change MvPolynomial.pderiv 5 (_ + MvPolynomial.C (7 : ℂ)⁻¹ * _) = _
  simp

theorem grad_v (x : Index → A) : grad x F 5 = 6 * x 5 ^ 5 := by
  rw [grad, F_v, map_mul, map_ofNat, map_pow, MvPolynomial.aeval_X]

theorem F_vv : MvPolynomial.pderiv 5 (MvPolynomial.pderiv 5 F) =
    30 * MvPolynomial.X 5 ^ 4 := by
  rw [F_v, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self]
  have h : MvPolynomial.pderiv 5 (6 : P) = 0 := by
    simpa using (MvPolynomial.pderiv 5 : Derivation ℂ P P).map_natCast 6
  rw [h]
  norm_num
  ring

theorem numerator_v : MvPolynomial.pderiv 5 numerator = 0 := by
  rw [numerator, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_pow]
  simp

theorem local_coefficient {x : Index → A} (hx : x 0 = 1) {a : A} (ha : grad x F 5 * a = 1) :
    36 * x 5 ^ 11 * (factor x 5 a * a) = -(5 * x 3 ^ 3) := by
  rw [grad_v] at ha
  rw [factor, grad, grad, numerator_v, F_vv, map_zero, numerator, map_mul, map_mul,
    map_pow, map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
    MvPolynomial.aeval_X, hx, map_ofNat]
  calc
    _ = -(5 * x 3^3) * (6 * x 5^5 * a)^3 := by ring
    _ = _ := by rw [ha, one_pow, mul_one]

theorem vertex_orientation (x : Index → A) (hx : x 0 = 1) :
    vertexBase x 5 = (volume ℂ (baseCoord x)).val := by
  have l : order = [0,1,2,3,4,5] := rfl
  rw [vertexBase, l]
  change _ = ExteriorAlgebra.ιMulti A 4 (KaehlerDifferential.D ℂ A ∘ baseCoord x)
  simp [w₂,w₁,w₀,axis,hx, ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.ιMulti_zero_apply, baseCoord, dx_eq]
  rfl

def chartCoord (χ : ℂ) : Index → U := atOne χ coord (j W)

theorem chart_origin (χ : ℂ) : j ∘ origin χ = chartCoord χ := by
  funext i
  fin_cases i <;> simp [origin, chartCoord, atOne, coord]

theorem coord_self (χ : ℂ) : chartCoord χ 0 = 1 := rfl

theorem base_chart (χ : ℂ) : baseCoord (chartCoord χ) = coord := by
  funext i
  fin_cases i <;> rfl

theorem v_chart (χ : ℂ) : chartCoord χ 5 = algebraMap ℂ U χ * j W := rfl

theorem v_unit (χ : ℂ) (hχ : χ^6 = -1) : IsUnit (chartCoord χ 5) := by
  rw [v_chart]
  exact ((root_ne hχ).isUnit.map _).mul unit_W

theorem nat_unit (n : ℕ) (h : 0 < n) : IsUnit (n : A) := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h.ne'
  simpa only [map_natCast] using hn.isUnit.map (algebraMap ℂ A)

theorem chart_normal (χ : ℂ) (hχ : χ^6 = -1) : IsUnit (grad (chartCoord χ) F 5) := by
  rw [grad_v]
  exact (show IsUnit (6 : U) from nat_unit 6 (by decide)).mul ((v_unit χ hχ).pow 5)

theorem chart_coefficient (χ : ℂ) (hχ : χ^6 = -1) {a : U}
    (ha : grad (chartCoord χ) F 5 * a = 1) : factor (chartCoord χ) 5 a * a = scalar χ := by
  have hn : IsUnit (36 : U) := nat_unit 36 (by decide)
  apply (hn.mul ((v_unit χ hχ).pow 11)).mul_right_inj.mp
  rw [local_coefficient (coord_self χ) ha, scalar, v_chart]
  have hdn : (36 : U) * algebraMap ℂ U (-5/36 * χ) = -5 * algebraMap ℂ U χ := by
    rw [← map_ofNat (algebraMap ℂ U) 36, ← map_mul, show (36 : ℂ) * (-5/36 * χ) = -5 * χ by ring,
      map_mul, map_neg, map_ofNat]
  have hpow : (algebraMap ℂ U χ)^12 = 1 := by
    rw [← map_pow, show (12 : ℕ) = 6 * 2 by rfl, pow_mul, hχ, neg_sq, one_pow, map_one]
  change -(5 * coord 2^3) = _
  calc
    _ = -5 * coord 2^3 * (algebraMap ℂ U χ)^12 * (j W * invW)^11 := by
      rw [hpow, mul_invW]; ring
    _ = (36 * algebraMap ℂ U (-5/36 * χ)) * coord 2^3 *
        (algebraMap ℂ U χ)^11 * (j W * invW)^11 := by rw [hdn]; ring
    _ = _ := by ring

theorem chart_vertex (χ : ℂ) (hχ : χ^6 = -1) {a : U}
    (ha : grad (chartCoord χ) F 5 * a = 1) : vertex (chartCoord χ) 5 a = form χ := by
  apply Subtype.ext
  change (factor (chartCoord χ) 5 a * a) • vertexBase (chartCoord χ) 5 =
    scalar χ • (volume ℂ coord).val
  rw [vertex_orientation _ (coord_self χ), base_chart, chart_coefficient χ hχ ha]

end EllipticPoints.Projective

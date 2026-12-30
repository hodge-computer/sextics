import HodgeComputer.Constructions.EllipticPoints.Cone
import HodgeComputer.Constructions.EllipticPoints.OpenRing
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The chart a = 1 and the variable v = χw

The coordinate algebra R = ℂ[b,c,d,e][w]/(w⁶-G) represents the points of
the original equation with a = 1, functorially in a complex algebra B.
-/

noncomputable section
namespace EllipticPoints.Projective
open MvPolynomial EllipticPoints.Affine

variable {B : Type} [CommRing B] [Algebra ℂ B]

theorem root_ne {χ : ℂ} (hχ : χ^6 = -1) : χ ≠ 0 := by
  intro h
  rw [h] at hχ
  norm_num at hχ

theorem root_exists : ∃ χ : ℂ, χ^6 = -1 := IsAlgClosed.exists_pow_nat_eq _ (by decide)

def baseCoord (x : Fin 6 → B) : Fin 4 → B := ![x 1, x 2, x 3, x 4]

def atOne (χ : ℂ) (b : Fin 4 → B) (u : B) : Fin 6 → B :=
  ![1, b 0, b 1, b 2, b 3, algebraMap ℂ B χ * u]

theorem equation_atOne (χ : ℂ) (hχ : χ^6 = -1) (b : Fin 4 → B) (u : B) :
    equation (atOne χ b u) = aeval b g - u^6 := by
  have hr : (algebraMap ℂ B χ)^6 = -1 := by rw [← map_pow, hχ, map_neg, map_one]
  simp [equation, atOne, g, mul_pow, hr]
  ring

def origin (χ : ℂ) : Fin 6 → R := atOne χ y W

theorem eval_y : aeval y = AdjoinRoot.ofAlgHom ℂ J := by
  ext i
  exact aeval_X y i

theorem at_origin (χ : ℂ) (hχ : χ^6 = -1) : equation (origin χ) = 0 := by
  rw [origin, equation_atOne χ hχ, eval_y, W_six]
  exact sub_self _

/-- Restriction of a polynomial on the cone to (1,b,c,d,e,χw). -/
def evaluate {x : Fin 6 → B} (hx : equation x = 0) : Cone →ₐ[ℂ] B :=
  Ideal.Quotient.liftₐ I (aeval x) (by
    intro p hp
    obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton.mp hp
    rw [map_mul, eval_F, hx, zero_mul])

theorem evaluate_q {x : Fin 6 → B} (hx : equation x = 0) (p : P) :
    evaluate hx (q p) = aeval x p := rfl

theorem evaluate_c {x : Fin 6 → B} (hx : equation x = 0) (i : Fin 6) :
    evaluate hx (c i) = x i := aeval_X x i

def dehom (χ : ℂ) (hχ : χ^6 = -1) : Cone →ₐ[ℂ] R := evaluate (at_origin χ hχ)

theorem dehom_c (χ : ℂ) (hχ : χ^6 = -1) (i : Fin 6) :
    dehom χ hχ (c i) = origin χ i := evaluate_c _ i

def rescale (χ : ℂ) (x : Fin 6 → B) : B := algebraMap ℂ B χ⁻¹ * x 5

theorem recover (χ : ℂ) (hχ : χ^6 = -1) {x : Fin 6 → B} (hx : x 0 = 1) :
    atOne χ (baseCoord x) (rescale χ x) = x := by
  funext i
  fin_cases i <;> simp [atOne, baseCoord, rescale, hx, ← mul_assoc, ← map_mul, root_ne hχ]

theorem root_equation (χ : ℂ) (hχ : χ^6 = -1) {x : Fin 6 → B} (ha : x 0 = 1)
    (hx : equation x = 0) : (rescale χ x)^6 = aeval (baseCoord x) g := by
  have h := equation_atOne χ hχ (baseCoord x) (rescale χ x)
  rw [recover χ hχ ha, hx, eq_comm, sub_eq_zero] at h
  exact h.symm

def chartMap (χ : ℂ) (hχ : χ^6 = -1) {x : Fin 6 → B} (ha : x 0 = 1)
    (hx : equation x = 0) : R →ₐ[ℂ] B :=
  AdjoinRoot.liftAlgHom J (aeval (baseCoord x)) (rescale χ x) (by
    rw [J, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      root_equation χ hχ ha hx]
    exact sub_self _)

theorem chartMap_y (χ : ℂ) (hχ : χ^6 = -1) {x : Fin 6 → B} (ha : x 0 = 1)
    (hx : equation x = 0) (i : Fin 4) : chartMap χ hχ ha hx (y i) = baseCoord x i := by
  rw [chartMap, y, AdjoinRoot.liftAlgHom_of, aeval_X]

theorem chartMap_W (χ : ℂ) (hχ : χ^6 = -1) {x : Fin 6 → B} (ha : x 0 = 1)
    (hx : equation x = 0) : chartMap χ hχ ha hx W = rescale χ x := AdjoinRoot.liftAlgHom_root _ _ _ _

theorem chartMap_origin (χ : ℂ) (hχ : χ^6 = -1) {x : Fin 6 → B} (ha : x 0 = 1)
    (hx : equation x = 0) (i : Fin 6) : chartMap χ hχ ha hx (origin χ i) = x i := by
  refine Eq.trans ?_ (congrFun (recover χ hχ ha) i)
  fin_cases i <;> simp [origin, atOne, map_mul, chartMap_y, chartMap_W]

theorem chartMap_dehom (χ : ℂ) (hχ : χ^6 = -1) {x : Fin 6 → B} (ha : x 0 = 1)
    (hx : equation x = 0) (p : P) : chartMap χ hχ ha hx (dehom χ hχ (q p)) = aeval x p := by
  have h : (chartMap χ hχ ha hx).comp (aeval (origin χ)) = aeval x := by
    ext i
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
    exact chartMap_origin χ hχ ha hx i
  exact AlgHom.congr_fun h p

end EllipticPoints.Projective

import HodgeComputer.Constructions.EllipticPoints.Grading
import HodgeComputer.Constructions.EllipticPoints.Smooth
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.GradedAlgebra.Radical

/-!
# Homogeneous coordinate ring of the projective sextic

We use the actual equation in a,b,c,d,e,v, before the substitution v = χw.
The mixed monomial b³cde is fixed by homogenizing the polynomial in (1).
-/

noncomputable section
namespace EllipticPoints.Projective
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev P := MvPolynomial (Fin 6) ℂ
abbrev polyGrade := homogeneousSubmodule (Fin 6) ℂ

variable {B : Type} [CommRing B] [Algebra ℂ B]

/-- H + v⁶ over an arbitrary complex algebra. -/
def equation (x : Fin 6 → B) : B :=
  x 0^6 + x 1^6 + x 2^6 + x 3^6 + x 4^6 + x 5^6 +
    x 0^3 * x 1 * x 3 * x 4 + x 1^3 * x 2 * x 3 * x 4 +
    algebraMap ℂ B (7 : ℂ)⁻¹ * (x 0 * x 1 * x 3^3 * x 4 - x 0 * x 1 * x 3 * x 4^3)

def F : P := equation X

theorem eval_F (x : Fin 6 → B) : aeval x F = equation x := by
  simp only [F, equation, map_add, map_mul, map_pow, map_sub, aeval_X, AlgHom.commutes]

theorem seven_equation (x : Fin 6 → B) :
    7 * equation x = Smooth.F false (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  have h : (7 : B) * algebraMap ℂ B (7 : ℂ)⁻¹ = 1 := by
    rw [← map_ofNat (algebraMap ℂ B) 7, ← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
  simp only [equation, Smooth.F, Bool.false_eq_true, ↓reduceIte, mul_add, ← mul_assoc,
    h, one_mul]
  ring

theorem homogeneous : F.IsHomogeneous 6 := by
  have u (i : Fin 6) := isHomogeneous_X ℂ i
  have t (i : Fin 6) (n : ℕ) : (X i ^ n : P).IsHomogeneous n := isHomogeneous_X_pow i n
  unfold F equation
  refine IsHomogeneous.add ?_ (IsHomogeneous.C_mul (IsHomogeneous.sub ?_ ?_) _)
  · refine IsHomogeneous.add (IsHomogeneous.add ?_ ((((t 0 3).mul (u 1)).mul (u 3)).mul (u 4)))
      ((((t 1 3).mul (u 2)).mul (u 3)).mul (u 4))
    exact (((((t 0 6).add (t 1 6)).add (t 2 6)).add (t 3 6)).add (t 4 6)).add (t 5 6)
  · exact (((u 0).mul (u 1)).mul (t 3 3)).mul (u 4)
  · exact (((u 0).mul (u 1)).mul (u 3)).mul (t 4 3)

/-- Scaling by an element of the target algebra, which need not be a constant. -/
theorem eval_scale {p : P} {n : ℕ} (hp : p.IsHomogeneous n) (t : B) (x : Fin 6 → B) :
    aeval (t • x) p = t ^ n * aeval x p := by
  simp only [aeval_def, eval₂_eq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [hp.degree_eq_sum_deg_support hd, mul_left_comm]

def I : Ideal P := Ideal.span {F}

theorem homogeneous_I : I.IsHomogeneous polyGrade :=
  Ideal.homogeneous_span polyGrade {F} (by rintro p (rfl : p = F); exact ⟨6,homogeneous⟩)

abbrev Cone := P ⧸ I
abbrev grade := HomogeneousQuotient.grade polyGrade I

instance graded : GradedRing grade := HomogeneousQuotient.gradedRing _ _ homogeneous_I

def q : P →ₐ[ℂ] Cone := Ideal.Quotient.mkₐ ℂ I
def c (i : Fin 6) := q (X i)

theorem c_mem (i : Fin 6) : c i ∈ grade 1 := ⟨X i, isHomogeneous_X ℂ i, rfl⟩

theorem q_eq : aeval c = q := by ext i; exact aeval_X c i

theorem equation_zero : equation c = 0 := by
  rw [← eval_F, q_eq]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

theorem not_dvd : ¬(X (0 : Fin 6) : P) ∣ F := by
  let u : Fin 6 → ℂ := ![0,0,0,0,0,1]
  intro h
  have hz := map_dvd (aeval u) h
  rw [eval_F, aeval_X] at hz
  norm_num [u, equation] at hz

/-- No component of the cone is lost by passing to the affine patch a ≠ 0. -/
theorem c_regular (s : Cone) (h : c 0 * s = 0) : s = 0 := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective s
  have hd : F ∣ X 0 * p := Ideal.mem_span_singleton.mp
    (Ideal.Quotient.eq_zero_iff_mem.mp (show q (X 0 * p) = 0 from (map_mul _ _ _).trans h))
  obtain ⟨b,hb⟩ := hd
  have hx : (X (0 : Fin 6) : P) ∣ F * b := ⟨_, hb.symm⟩
  obtain ⟨d,hd⟩ := (X_dvd_mul_iff.mp hx).resolve_left not_dvd
  rw [hd, mul_left_comm] at hb
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
    ⟨d, mul_left_cancel₀ (X_ne_zero _) hb⟩)

end EllipticPoints.Projective

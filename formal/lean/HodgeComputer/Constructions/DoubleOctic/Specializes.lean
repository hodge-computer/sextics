import HodgeComputer.Constructions.DoubleOctic.Grading
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Specializing a polynomial family

We only specialize expressions obtained by polynomial operations. The
relation carries both values, so it needs no total map from a rational
function field to the ground field. Invertible minors lift in either
orientation. Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Specializes

open Matrix LinearMap MvPolynomial
noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Values at a generic point and a chosen sample of one polynomial. -/
structure Test (K L : Type*) [Field K] [Field L] [Algebra K L] where
  rel : L → K → Prop
  scalar : ∀ c, rel (algebraMap K L c) c
  add : ∀ {a b c d}, rel a b → rel c d → rel (a+c) (b+d)
  mul : ∀ {a b c d}, rel a b → rel c d → rel (a*c) (b*d)
  zero : ∀ {c}, rel 0 c → c = 0

namespace Test
variable {ι : Type*} {x : ι → L} (hx : AlgebraicIndependent K x) (y : ι → K)

/-- Specialization from algebraically independent elements. -/
def atPoint (hx : AlgebraicIndependent K x) (y : ι → K) : Test K L where
  rel a b := ∃ p : MvPolynomial ι K, aeval x p = a ∧ aeval y p = b
  scalar c := ⟨C c, aeval_C _ _, aeval_C _ _⟩
  add := by
    rintro _ _ _ _ ⟨p, rfl, rfl⟩ ⟨q, rfl, rfl⟩
    exact ⟨p+q, map_add _ _ _, map_add _ _ _⟩
  mul := by
    rintro _ _ _ _ ⟨p, rfl, rfl⟩ ⟨q, rfl, rfl⟩
    exact ⟨p*q, map_mul _ _ _, map_mul _ _ _⟩
  zero := by
    rintro c ⟨p, hp, hc⟩
    have h := (algebraicIndependent_iff_injective_aeval.mp hx) (hp.trans (map_zero _).symm)
    rwa [h, map_zero, eq_comm] at hc

theorem variable_at (i : ι) : (atPoint hx y).rel (x i) (y i) :=
  ⟨X i, aeval_X _ _, aeval_X _ _⟩

variable (t : Test K L)
theorem zeros : t.rel 0 0 := by simpa only [map_zero] using t.scalar 0
theorem ones : t.rel 1 1 := by simpa only [map_one] using t.scalar 1

theorem nonzero {a b} (h : t.rel a b) (hb : b ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact hb (t.zero h)

theorem neg {a b} (h : t.rel a b) : t.rel (-a) (-b) := by
  simpa using t.mul (t.scalar (-1)) h

theorem sub {a b c d} (h : t.rel a b) (h' : t.rel c d) : t.rel (a-c) (b-d) := by
  simpa only [sub_eq_add_neg] using t.add h (t.neg h')

theorem pow {a b} (h : t.rel a b) (n : ℕ) : t.rel (a^n) (b^n) := by
  induction n with
  | zero => simpa using t.ones
  | succ n ih => rw [pow_succ, pow_succ]; exact t.mul ih h

theorem sum {f : ι → L} {g : ι → K} (s : Finset ι) (h : ∀ i, t.rel (f i) (g i)) :
    t.rel (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using t.zeros
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact t.add (h a) ih

theorem prod {f : ι → L} {g : ι → K} (s : Finset ι) (h : ∀ i, t.rel (f i) (g i)) :
    t.rel (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using t.ones
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact t.mul (h a) ih

section Matrices
variable {m n p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Two matrices whose corresponding entries specialize. -/
def Mat (A : Matrix m n L) (B : Matrix m n K) := ∀ i j, t.rel (A i j) (B i j)

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
theorem mat_const (A : Matrix m n K) : t.Mat (A.map (algebraMap K L)) A :=
  fun i j => t.scalar (A i j)

omit [DecidableEq n] [Fintype m] [DecidableEq m] in
theorem mat_mul {A : Matrix m n L} {B : Matrix m n K}
    {C : Matrix n p L} {D : Matrix n p K}
    (h : t.Mat A B) (h' : t.Mat C D) : t.Mat (A*C) (B*D) := by
  intro i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact t.sum _ fun k => t.mul (h i k) (h' k j)

theorem det {A : Matrix n n L} {B : Matrix n n K} (h : t.Mat A B) :
    t.rel A.det B.det := by
  rw [Matrix.det_apply', Matrix.det_apply']
  apply t.sum
  intro σ
  apply t.mul
  · simpa only [map_intCast] using t.scalar (Equiv.Perm.sign σ : ℤ)
  · exact t.prod _ fun i => h _ _

theorem unit {A : Matrix n n L} (h : t.Mat A 1) : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact t.nonzero (t.det h) (by rw [Matrix.det_one]; exact one_ne_zero)

theorem surjective (f : (n → L) →ₗ[L] (m → L)) (g : (n → K) →ₗ[K] (m → K))
    (ht : t.Mat (toMatrix' f) (toMatrix' g)) (hg : Function.Surjective g) :
    Function.Surjective f := by
  obtain ⟨r, hr⟩ := exists_rightInverse_of_surjective g (range_eq_top.mpr hg)
  have hu := t.mat_mul ht (t.mat_const (toMatrix' r))
  rw [← toMatrix'_comp, hr, toMatrix'_id] at hu
  intro y
  obtain ⟨v, hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr (t.unit hu) y
  rw [← Matrix.mulVec_mulVec, toMatrix'_mulVec] at hv
  exact ⟨_, hv⟩

theorem injective (f : (n → L) →ₗ[L] (m → L)) (g : (n → K) →ₗ[K] (m → K))
    (ht : t.Mat (toMatrix' f) (toMatrix' g)) (hg : Function.Injective g) :
    Function.Injective f := by
  obtain ⟨r, hr⟩ := exists_leftInverse_of_injective g (ker_eq_bot.mpr hg)
  have hu := t.mat_mul (t.mat_const (toMatrix' r)) ht
  rw [← toMatrix'_comp, hr, toMatrix'_id] at hu
  intro x y h
  apply Matrix.mulVec_injective_of_isUnit (t.unit hu)
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, toMatrix'_mulVec, toMatrix'_mulVec, h]

end Matrices

section Polynomial

variable {σ : Type*} {p r : MvPolynomial σ L} {q s : MvPolynomial σ K}

/-- Apply the specialization coefficientwise in additional variables. -/
def Poly (p : MvPolynomial σ L) (q : MvPolynomial σ K) : Prop :=
  ∀ a, t.rel (p.coeff a) (q.coeff a)

theorem poly_monomial (a : σ →₀ ℕ) {c d} (h : t.rel c d) :
    t.Poly (monomial a c) (monomial a d) := by
  classical
  intro i
  rw [coeff_monomial, coeff_monomial]
  split
  · exact h
  · exact t.zeros

theorem poly_fixed (p : MvPolynomial σ K) : t.Poly (MvPolynomial.map (algebraMap K L) p) p := by
  intro a
  rw [coeff_map]
  exact t.scalar _

theorem poly_zero : t.Poly (0 : MvPolynomial σ L) 0 := fun _ => t.zeros

theorem poly_add (h : t.Poly p q) (h' : t.Poly r s) : t.Poly (p+r) (q+s) :=
  fun i => t.add (h i) (h' i)

theorem poly_neg (h : t.Poly p q) : t.Poly (-p) (-q) := by
  intro i
  rw [coeff_neg, coeff_neg]
  exact t.neg (h i)

theorem poly_mul (h : t.Poly p q) (h' : t.Poly r s) : t.Poly (p*r) (q*s) := by
  classical
  intro a
  rw [coeff_mul, coeff_mul]
  exact t.sum _ fun i => t.mul (h _) (h' _)

theorem poly_sum {f : ι → MvPolynomial σ L} {g : ι → MvPolynomial σ K}
    (s : Finset ι) (h : ∀ i, t.Poly (f i) (g i)) :
    t.Poly (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro a
  rw [coeff_sum, coeff_sum]
  exact t.sum _ fun i => h i _

theorem poly_partial (h : t.Poly p q) (i : σ) :
    t.Poly (DoubleOctic.Directions.partialD L i p) (DoubleOctic.Directions.partialD K i q) := by
  intro a
  change t.rel ((pderiv i p).coeff a) ((pderiv i q).coeff a)
  rw [coeff_pderiv, coeff_pderiv]
  apply t.mul (h _)
  simpa only [map_natCast, map_one, map_add] using t.scalar ((a i : K) + 1)

theorem poly_nonzero (h : t.Poly p q) (hq : q ≠ 0) : p ≠ 0 := by
  rintro rfl
  apply hq
  ext a
  exact t.zero (h a)

theorem single [DecidableEq ι] (i j : ι) :
    t.rel ((Pi.single i 1 : ι → L) j) ((Pi.single i 1 : ι → K) j) := by
  rw [Pi.single_apply, Pi.single_apply]
  split
  · exact t.ones
  · exact t.zeros

end Polynomial
end Test
end
end DoubleOctic.Specializes

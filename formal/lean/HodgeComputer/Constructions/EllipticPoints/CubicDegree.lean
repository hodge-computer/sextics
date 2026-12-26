import HodgeComputer.Constructions.EllipticPoints.Parity
import HodgeComputer.Constructions.EllipticPoints.FieldTrace
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# The degree of the marked map

We use an alternate proof of the generic degree in §3. A root of (12) in
the elliptic function field would give a root w of s w³ − c x w = y, where
c = g/α. Separating parity gives a root of the form y/U with U in K(x).
Then U²(U + c x) = s(x³ + 1). Integrality forces U to be a polynomial, and
squarefreeness forces it to be constant, a contradiction.
-/

noncomputable section

namespace EllipticPoints.MarkingTrace

open Polynomial

variable {K : Type} [Field K] [CharZero K]

omit [CharZero K] in
private theorem monic_cubic {R : Type} [CommRing R] [Nontrivial R] (a b : R) :
    (X^3 + (C a * X^2 - C b)).Monic ∧
    (X^3 + (C a * X^2 - C b)).natDegree = 3 := by
  have h : (C a * X^2 - C b).natDegree < 3 := by
    refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt natDegree_mul_le (by simp)
    · simp
  constructor
  · exact monic_X_pow_add (lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr h))
  · rw [natDegree_add_eq_left_of_natDegree_lt (by simpa using h), natDegree_X_pow]

private theorem no_fraction (s c : K) (hs : s ≠ 0) (U : RatFunc K)
    (h : U^2 * (U + RatFunc.C c * RatFunc.X) = RatFunc.C s * (RatFunc.X^3+1)) :
    False := by
  have hi : IsIntegral K[X] U := by
    refine ⟨_, (monic_cubic (C c * X) (C s * (X^3+1))).1, ?_⟩
    rw [← aeval_def]
    simp only [map_add, map_mul, map_sub, map_pow, map_one, aeval_X, aeval_C,
      RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    linear_combination h
  obtain ⟨p, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  have hp : p^2 * (p + C c * X) = C s * (X^3+1) := by
    apply IsFractionRing.injective K[X] (RatFunc K)
    simpa using h
  have hsf : Squarefree ((X : K[X])^3 + 1) := by
    simpa using (separable_X_pow_sub_C (n := 3) (-1 : K) (by norm_num) (by simp)).squarefree
  have hu : IsUnit p := by
    apply hsf
    refine ⟨(p + C c * X) * C s⁻¹, ?_⟩
    rw [← mul_assoc, ← pow_two, hp]
    rw [mul_comm (C s), mul_assoc, ← map_mul, mul_inv_cancel₀ hs, map_one, mul_one]
  obtain ⟨d, _, rfl⟩ := Polynomial.isUnit_iff.mp hu
  have h3 := congrArg (fun q : K[X] => q.coeff 3) hp
  simp [← map_pow, coeff_C_mul, coeff_X_pow, coeff_one] at h3
  exact hs h3.symm

private theorem no_odd_root (s c : K) (hs : s ≠ 0) (b : RatFunc K)
    (h : RatFunc.C s * (RatFunc.X^3+1) * b^3 - RatFunc.C c * RatFunc.X * b = 1) :
    False := by
  have hb : b ≠ 0 := by intro he; simp [he] at h
  apply no_fraction s c hs b⁻¹
  field_simp
  linear_combination -h

open Elliptic

/-- A coefficient in the ground field as an element of K(E). -/
def scalar (a : K) : Elliptic K := algebraMap (RatFunc K) (Elliptic K) (RatFunc.C a)

private theorem no_reciprocal (s c : K) (hs : s ≠ 0) (w : Elliptic K)
    (hw : scalar s * w^3 - scalar c * x * w = y) : False := by
  let a := w.re
  let b := w.im
  have hr : a * (RatFunc.C s * (a^2 + 3*(RatFunc.X^3+1) * b^2) -
      RatFunc.C c * RatFunc.X) = 0 := by
    have h := congrArg QuadraticAlgebra.re hw
    simp [scalar, x, y, pow_succ] at h
    unfold a b
    linear_combination h
  have hi : RatFunc.C s * (3*a^2*b + (RatFunc.X^3+1)*b^3) -
      RatFunc.C c * RatFunc.X * b = 1 := by
    have h := congrArg QuadraticAlgebra.im hw
    simp [scalar, x, y, pow_succ] at h
    unfold a b
    linear_combination h
  rcases mul_eq_zero.mp hr with ha | hr
  · apply no_odd_root s c hs b
    rw [ha] at hi
    linear_combination hi
  · apply no_odd_root s c hs (-2*b)
    linear_combination hi - 3*b*hr

private theorem y_ne_zero : (y : Elliptic K) ≠ 0 := by
  intro h
  have := congrArg QuadraticAlgebra.im h
  simp [y] at this

omit [CharZero K] in
private theorem scalar_ne_zero (s : K) (hs : s ≠ 0) : scalar s ≠ 0 := by
  simp [scalar, hs]

/-- The generic cubic in (12) has no root in the elliptic function field. -/
theorem no_fibre_root (α s g : K) (hs : s ≠ 0) (z : Elliptic K) :
    fibre (scalar α) (scalar s) (scalar g) x y z ≠ 0 := by
  intro hp
  unfold fibre at hp
  have hz : z ≠ 0 := by
    intro h
    exact scalar_ne_zero _ hs (by simpa [h] using hp)
  apply no_reciprocal s (g/α) hs z⁻¹
  rw [show scalar (g/α) = scalar g / scalar α by simp [scalar, map_div₀]]
  apply mul_left_cancel₀ (pow_ne_zero 3 hz)
  simp only [div_eq_mul_inv, inv_pow]
  simp only [div_eq_mul_inv] at hp
  field_simp
  linear_combination -hp

/-- The monic form of (12) over the elliptic function field. -/
def fibrePoly (α s g : K) : (Elliptic K)[X] :=
  X^3 + (C (scalar g * x / scalar α / y) * X^2 - C (scalar s / y))

omit [CharZero K] in
theorem fibrePoly_monic (α s g : K) : (fibrePoly α s g).Monic :=
  (monic_cubic _ _).1

omit [CharZero K] in
theorem fibrePoly_degree (α s g : K) : (fibrePoly α s g).natDegree = 3 :=
  (monic_cubic _ _).2

theorem fibrePoly_irreducible (α s g : K) (hs : s ≠ 0) :
    Irreducible (fibrePoly α s g) := by
  apply irreducible_of_degree_le_three_of_not_isRoot (by rw [fibrePoly_degree]; decide)
  intro z hz
  apply no_fibre_root α s g hs z
  simp only [IsRoot.def, fibrePoly, eval_add, eval_sub, eval_mul, eval_pow, eval_X,
    eval_C] at hz
  have hy := y_ne_zero (K := K)
  unfold fibre
  rw [show y * z^3 + scalar g * x / scalar α * z^2 - scalar s =
    y * (z^3 + (scalar g * x / scalar α / y * z^2 - scalar s / y)) by
      field_simp; ring, hz, mul_zero]

variable {L : Type} [Field L] [Algebra (Elliptic K) L]

/-- Every root of (12) has degree three over K(E). -/
theorem degree_three (α s g : K) (hs : s ≠ 0) (z : L)
    (hp : let i := algebraMap (Elliptic K) L
          fibre (i (scalar α)) (i (scalar s)) (i (scalar g)) (i x) (i y) z = 0) :
    (minpoly (Elliptic K) z).natDegree = 3 := by
  let i := algebraMap (Elliptic K) L
  have hy : algebraMap (Elliptic K) L y ≠ 0 := (map_ne_zero i).mpr y_ne_zero
  have he : aeval z (fibrePoly α s g) = 0 := by
    simp only [fibrePoly, map_add, map_sub, map_mul, map_pow, map_div₀, aeval_C, aeval_X]
    dsimp only [fibre] at hp
    field_simp
    linear_combination hp
  rw [← minpoly.eq_of_irreducible_of_monic (fibrePoly_irreducible _ _ _ hs) he
    (fibrePoly_monic _ _ _), fibrePoly_degree]

/-- The first identity of (13) for a field generated by a root of (12).
The generic degree follows from the preceding irreducibility proof. -/
theorem elliptic_trace (pb : PowerBasis (Elliptic K) L) (r α s g u v : K) (hs : s ≠ 0)
    (hp : let i := algebraMap (Elliptic K) L
          fibre (i (scalar α)) (i (scalar s)) (i (scalar g)) (i x) (i y) pb.gen = 0) :
    let i := algebraMap (Elliptic K) L
    let t := source (i (scalar r)) (i (scalar α)) (i x) pb.gen
    Algebra.trace (Elliptic K) L
      ((i (scalar u) + i (scalar v) * t) /
        jac (i (scalar r)) (i (scalar α)) (i (scalar s)) (i (scalar g)) t) =
      -6 * (scalar u + scalar v * scalar r) / (scalar α * scalar s) := by
  have := pb.finite
  have hd := degree_three α s g hs pb.gen hp
  rw [pb.natDegree_minpoly] at hd
  exact forward_field_trace pb hd (scalar r) (scalar α) (scalar s) (scalar g)
    x y (scalar u) (scalar v) (scalar_ne_zero _ hs) hp

private theorem fibre_of_aeval (α s g : K) (z : L) (he : aeval z (fibrePoly α s g) = 0) :
    let i := algebraMap (Elliptic K) L
    fibre (i (scalar α)) (i (scalar s)) (i (scalar g)) (i x) (i y) z = 0 := by
  have hy : algebraMap (Elliptic K) L y ≠ 0 :=
    (_root_.map_ne_zero (algebraMap (Elliptic K) L)).mpr y_ne_zero
  simp only [fibrePoly, map_add, map_sub, map_mul, map_pow, map_div₀, aeval_C, aeval_X] at he
  field_simp at he
  dsimp only [fibre]
  linear_combination he

/-- The canonical generator of the cubic field satisfies (12). -/
theorem canonical_root (α s g : K) (hs : s ≠ 0) :
    letI : Fact (Irreducible (fibrePoly α s g)) := ⟨fibrePoly_irreducible _ _ _ hs⟩
    let i := algebraMap (Elliptic K) (AdjoinRoot (fibrePoly α s g))
    fibre (i (scalar α)) (i (scalar s)) (i (scalar g)) (i x) (i y)
      (AdjoinRoot.root (fibrePoly α s g)) = 0 := by
  dsimp only
  let : Fact (Irreducible (fibrePoly α s g)) := ⟨fibrePoly_irreducible _ _ _ hs⟩
  apply fibre_of_aeval
  exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self

/-- On the explicitly constructed cubic field over K(E), the forward trace
formula has only the nonvanishing condition s ≠ 0. -/
theorem canonical_trace (r α s g u v : K) (hs : s ≠ 0) :
    letI : Fact (Irreducible (fibrePoly α s g)) := ⟨fibrePoly_irreducible _ _ _ hs⟩
    let F := AdjoinRoot (fibrePoly α s g)
    let i := algebraMap (Elliptic K) F
    let t := source (i (scalar r)) (i (scalar α)) (i x) (AdjoinRoot.root (fibrePoly α s g))
    Algebra.trace (Elliptic K) F
      ((i (scalar u) + i (scalar v) * t) /
        jac (i (scalar r)) (i (scalar α)) (i (scalar s)) (i (scalar g)) t) =
      -6 * (scalar u + scalar v * scalar r) / (scalar α * scalar s) := by
  let : Fact (Irreducible (fibrePoly α s g)) := ⟨fibrePoly_irreducible _ _ _ hs⟩
  let pb := AdjoinRoot.powerBasis (fibrePoly_monic α s g).ne_zero
  exact elliptic_trace pb r α s g u v hs (canonical_root _ _ _ hs)

end EllipticPoints.MarkingTrace

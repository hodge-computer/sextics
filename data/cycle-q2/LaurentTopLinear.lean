import Proposal.GeometricHodgeTwistCech
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Scalar-linear top Laurent quotients for the actual weighted twist model

Elaborated with Lean 4.36.0 and independently replayed by leanchecker against
the pinned aa6b96f development environment. This is not a full certificate check.

This equips the existing Laurent section subgroups with their actual coefficient
scalar action. It proves that the top Čech quotient is linearly equivalent to
its all-negative Laurent part. A finite coordinate injection proves finite
dimensionality of every negative twist over a field.

These are the original section groups and boundary formulas, not a substitute
cohomology theory. Comparison with native sheaf cohomology is still separate.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2HodgeTwistLinear

open CycleQ2HodgeTwistCech

variable {R : Type*} [CommRing R]

instance sectionSMul (t : ℤ) (S : Finset Vertex) : SMul R (sections R t S) :=
  ⟨scalarSection⟩

instance sectionModule (t : ℤ) (S : Finset Vertex) : Module R (sections R t S) where
  one_smul p := Subtype.ext (one_smul R p.val)
  mul_smul a b p := Subtype.ext (mul_smul a b p.val)
  smul_zero a := Subtype.ext (smul_zero a)
  smul_add a p q := Subtype.ext (smul_add a p.val q.val)
  zero_smul p := Subtype.ext (zero_smul R p.val)
  add_smul a b p := Subtype.ext (add_smul a b p.val)

@[simp] theorem smul_val {t : ℤ} {S : Finset Vertex} (a : R) (p : sections R t S) :
    (a • p).val = a • p.val := rfl

@[simp] theorem smul_coefficient {t : ℤ} {S : Finset Vertex}
    (a : R) (p : sections R t S) (j : Fin 3) (e : Exp) :
    (a • p).val j e = a * p.val j e := rfl

def sectionInclusion (t : ℤ) (S : Finset Vertex) :
    sections R t S →ₗ[R] NormalForm R where
  toFun := Subtype.val
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def restrictLinear {t : ℤ} {S T : Finset Vertex} (h : S ⊆ T) :
    sections R t S →ₗ[R] sections R t T where
  toFun := restrict h
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem negativePart_add {t : ℤ} (p q : Top R t) :
    negativePart (p + q) = negativePart p + negativePart q := by
  classical
  apply Subtype.ext
  ext j e
  by_cases he : AllNegative e <;>
    simp [negativePart, Finsupp.filter_apply, he]

theorem negativePart_smul {t : ℤ} (a : R) (p : Top R t) :
    negativePart (a • p) = a • negativePart p := by
  classical
  apply Subtype.ext
  ext j e
  by_cases he : AllNegative e <;>
    simp [negativePart, Finsupp.filter_apply, he]

theorem negativePart_idempotent {t : ℤ} (p : Top R t) :
    negativePart (negativePart p) = negativePart p := by
  classical
  apply Subtype.ext
  ext j e
  by_cases he : AllNegative e <;>
    simp [negativePart, Finsupp.filter_apply, he]

def negativePartLinear (t : ℤ) : Top R t →ₗ[R] Top R t where
  toFun := negativePart
  map_add' := negativePart_add
  map_smul' := negativePart_smul

def topBoundaryLinear (t : ℤ) : TopFaces R t →ₗ[R] Top R t where
  toFun := topBoundary
  map_add' := topBoundary.map_add
  map_smul' := by
    intro a c
    apply Subtype.ext
    change a • (c 0).val - a • (c 1).val + a • (c 2).val - a • (c 3).val =
      a • ((c 0).val - (c 1).val + (c 2).val - (c 3).val)
    simp only [smul_add, smul_sub]

/-- Exactness is inherited from the already proved literal top-boundary
criterion, now as an equality of coefficient-linear submodules. -/
theorem negativePartLinear_ker (t : ℤ) :
    LinearMap.ker (negativePartLinear (R := R) t) =
      LinearMap.range (topBoundaryLinear (R := R) t) := by
  ext p
  change negativePart p = 0 ↔ ∃ c, topBoundary c = p
  exact (top_mem_boundary_iff p).symm

abbrev Negative (R : Type*) [CommRing R] (t : ℤ) :=
  LinearMap.range (negativePartLinear (R := R) t)

abbrev TopLinearQuotient (R : Type*) [CommRing R] (t : ℤ) :=
  (Top R t) ⧸ LinearMap.range (topBoundaryLinear (R := R) t)

/-- The genuine four-chart top quotient has unique all-negative coordinates.
This is linear over the original coefficient ring. -/
def topQuotientEquivNegative (t : ℤ) :
    TopLinearQuotient R t ≃ₗ[R] Negative R t := by
  change ((Top R t) ⧸ LinearMap.range (topBoundaryLinear (R := R) t)) ≃ₗ[R]
    LinearMap.range (negativePartLinear (R := R) t)
  rw [← negativePartLinear_ker]
  exact (negativePartLinear (R := R) t).quotKerEquivRange

/-- No boundary subgroup has changed in passing to linear algebra. -/
theorem topBoundaryLinear_range_toAddSubgroup (t : ℤ) :
    (LinearMap.range (topBoundaryLinear (R := R) t)).toAddSubgroup =
      (topBoundary : TopFaces R t →+ Top R t).range := by
  ext p
  rfl

theorem negative_fixed {t : ℤ} (p : Negative R t) :
    negativePart p.val = p.val := by
  obtain ⟨q, hq⟩ := p.property
  change negativePartLinear t q = p.val at hq
  rw [← hq]
  exact negativePart_idempotent q

theorem nonzero_coefficient_degree {t : ℤ} (p : Top R t)
    (j : Fin 3) (e : Exp) (hne : p.val j e ≠ 0) :
    (∑ i, e i) + 2 * (j.val : ℤ) = t := by
  by_contra h
  exact hne (p.property j e (fun ha => h ha.1))

theorem negative_nonzero_coefficient {t : ℤ} (p : Negative R t)
    (j : Fin 3) (e : Exp) (hne : p.val.val j e ≠ 0) : AllNegative e := by
  classical
  by_contra he
  have hz : (negativePart p.val).val j e = 0 := by
    simp [negativePart, Finsupp.filter_apply, he]
  rw [negative_fixed p] at hz
  exact hne hz

/-- A concrete finite box contains every surviving Laurent coefficient in
twist -n. The box is intentionally coarse; no degree bound is postulated. -/
theorem negative_coefficient_in_box (n : ℕ) (p : Negative R (-(n : ℤ)))
    (j : Fin 3) (e : Exp) (hne : p.val.val j e ≠ 0) :
    ∃ b : Vertex → Fin (n + 4),
      e = fun i => -((b i).val : ℤ) - 1 := by
  have he := negative_nonzero_coefficient p j e hne
  have hd := nonzero_coefficient_degree p.val j e hne
  have he0 := he 0
  have he1 := he 1
  have he2 := he 2
  have he3 := he 3
  have hj : j.val < 3 := j.isLt
  rw [Fin.sum_univ_four] at hd
  have hb (i : Vertex) :
      0 ≤ -e i - 1 ∧ -e i - 1 < (n : ℤ) + 4 := by
    fin_cases i
    · change 0 ≤ -e 0 - 1 ∧ -e 0 - 1 < (n : ℤ) + 4
      omega
    · change 0 ≤ -e 1 - 1 ∧ -e 1 - 1 < (n : ℤ) + 4
      omega
    · change 0 ≤ -e 2 - 1 ∧ -e 2 - 1 < (n : ℤ) + 4
      omega
    · change 0 ≤ -e 3 - 1 ∧ -e 3 - 1 < (n : ℤ) + 4
      omega
  let b : Vertex → Fin (n + 4) :=
    fun i => ⟨Int.toNat (-e i - 1), by have := hb i; omega⟩
  refine ⟨b, ?_⟩
  funext i
  have := hb i
  dsimp [b]
  omega

def negativeCoordinates (n : ℕ) :
    Negative R (-(n : ℤ)) →ₗ[R] (Fin 3 → (Vertex → Fin (n + 4)) → R) where
  toFun p j b := p.val.val j (fun i => -((b i).val : ℤ) - 1)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem negativeCoordinates_injective (n : ℕ) :
    Function.Injective (negativeCoordinates (R := R) n) := by
  intro p q h
  apply Subtype.ext
  apply Subtype.ext
  ext j e
  have resolve (s : Negative R (-(n : ℤ))) (hs : s.val.val j e ≠ 0) :
      p.val.val j e = q.val.val j e := by
    obtain ⟨b, hb⟩ := negative_coefficient_in_box n s j e hs
    have he := congrFun (congrFun h j) b
    change p.val.val j (fun i => -((b i).val : ℤ) - 1) =
      q.val.val j (fun i => -((b i).val : ℤ) - 1) at he
    simpa only [← hb] using he
  by_cases hp : p.val.val j e = 0
  · by_cases hq : q.val.val j e = 0
    · rw [hp, hq]
    · exact resolve q hq
  · exact resolve p hp

section Fields

variable {K : Type*} [Field K]

theorem negative_finite (n : ℕ) : Module.Finite K (Negative K (-(n : ℤ))) :=
  Module.Finite.of_injective (negativeCoordinates (R := K) n)
    (negativeCoordinates_injective n)

theorem topLinearQuotient_finite (n : ℕ) :
    Module.Finite K (TopLinearQuotient K (-(n : ℤ))) := by
  letI := negative_finite (K := K) n
  exact Module.Finite.of_injective (topQuotientEquivNegative (R := K) (-(n : ℤ))).toLinearMap
    (topQuotientEquivNegative (R := K) (-(n : ℤ))).injective

end Fields
end CycleQ2HodgeTwistLinear

#print axioms CycleQ2HodgeTwistLinear.topQuotientEquivNegative
#print axioms CycleQ2HodgeTwistLinear.negative_finite
#print axioms CycleQ2HodgeTwistLinear.topLinearQuotient_finite


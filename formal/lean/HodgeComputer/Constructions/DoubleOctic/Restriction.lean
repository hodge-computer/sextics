import HodgeComputer.Constructions.DoubleOctic.Lattice
import Mathlib.RingTheory.Trace.Basic

/-!
# Restriction of scalars in the trace obstruction

This file verifies the correction from differentiating a basis, then
combines restriction of scalars with regularity in the local ring.
Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Restriction

open Module Matrix DoubleOctic.Trace DoubleOctic.Lattice DoubleOctic.CliffordMatrix RingTheory.Sequence
noncomputable section

universe u
variable {R S A : Type u} {L T : Type*} [CommRing R] [CommRing S] [CommRing A]
  [CommRing L] [CommRing T] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {n : Type*} [Fintype n] [DecidableEq n]

section Basis
variable [Algebra A L]

/-- The matrix of derivatives of the basis vectors. -/
def frame (b : Basis ι A L) (δ : Derivation ℤ L L) : Matrix ι ι A :=
  Matrix.of fun i j => b.repr (δ (b j)) i

omit [DecidableEq ι] in
theorem product_expand (b : Basis ι A L) (δ : Derivation ℤ L L)
    (d : Derivation ℤ A A) (hd : ∀ y, δ (algebraMap A L y) = algebraMap A L (d y))
    (x : L) :
    δ x = (∑ j, d (b.repr x j) • b j) + ∑ j, b.repr x j • δ (b j) := by
  have e (y : A) (z : L) : δ (y • z) = d y • z + y • δ z := by
    simp only [Algebra.smul_def, Derivation.leibniz, hd, Algebra.algebraMap_self_apply]
    rw [mul_comm z, add_comm]
  conv_lhs => rw [← b.sum_repr x, map_sum]
  simp only [e, Finset.sum_add_distrib]

private theorem vector_rule (b : Basis ι A L) (δ : Derivation ℤ L L)
    (d : Derivation ℤ A A) (hd : ∀ y, δ (algebraMap A L y) = algebraMap A L (d y))
    (x : L) (i : ι) :
    b.repr (δ x) i = d (b.repr x i) + (frame b δ *ᵥ b.repr x) i := by
  change b.coord i (δ x) = _
  rw [product_expand b δ d hd, map_add, map_sum, map_sum]
  simp only [map_smul, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_comm (b.repr x j) (b.repr (δ (b j)) i)

/-- The commutator is forced by the derivative of the basis. -/
theorem multiplication_rule (b : Basis ι A L) (δ : Derivation ℤ L L)
    (d : Derivation ℤ A A) (hd : ∀ y, δ (algebraMap A L y) = algebraMap A L (d y))
    (x : L) :
    Algebra.leftMulMatrix b (δ x) =
      adjust (Algebra.leftMulMatrix b x) ((Algebra.leftMulMatrix b x).map d) (frame b δ) := by
  let B := Algebra.leftMulMatrix b x
  have e (i j : ι) :
      Algebra.leftMulMatrix b (δ x) i j + (B * frame b δ) i j =
        d (B i j) + (frame b δ * B) i j := by
    have eq := vector_rule b δ d hd (x * b j) i
    have hvec : (B * frame b δ) i j = b.repr (x * δ (b j)) i :=
      congrFun (Algebra.leftMulMatrix_mulVec_repr b x (δ (b j))) i
    have hvec' : (frame b δ * B) i j = (frame b δ *ᵥ b.repr (x * b j)) i := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, B, Algebra.leftMulMatrix_eq_repr_mul]
    rw [hvec, hvec']
    simp only [Derivation.leibniz, smul_eq_mul, mul_comm (b j), map_add, Finsupp.add_apply] at eq
    rw [add_comm] at eq
    simpa only [B, Algebra.leftMulMatrix_eq_repr_mul] using eq
  ext i j
  change _ = d (B i j) + ((frame b δ * B) i j - (B * frame b δ) i j)
  rw [← add_sub_assoc, ← e, add_sub_cancel_right]

/-- Restricting a scalar-square matrix along a finite free algebra computes
the algebra trace on the invariant. -/
theorem restriction (b : Basis ι A L) (φ : A →+* T)
    (δ : Fin 5 → Derivation ℤ L L) (d : Fin 5 → Derivation ℤ A A)
    (hd : ∀ j y, δ j (algebraMap A L y) = algebraMap A L (d j y))
    (B : Matrix n n L) {f : A}
    (hB : B * B = algebraMap A L f • (1 : Matrix n n L)) (hf : ∀ j, φ (d j f) = 0) :
    φ (value d (expand (Algebra.leftMulMatrix b).toRingHom B)) =
      φ (Algebra.trace A L (value δ B)) := by
  rw [Algebra.trace_eq_matrix_trace b]
  refine value_restrict _ _ δ d (fun j => frame b (δ j))
    (fun j => multiplication_rule b (δ j) (d j) (hd j)) B ?_ hB hf
  exact ((Algebra.leftMulMatrix b).commutes f).trans (Algebra.algebraMap_eq_smul_one f)

end Basis

omit [DecidableEq n] in
/-- An intertwining ring map commutes with the ordered trace. -/
theorem map_value (i : A →+* S) (d : Fin 5 → Derivation ℤ A A)
    (D : Fin 5 → Derivation ℤ S S) (hd : ∀ j a, D j (i a) = i (d j a))
    (B : Matrix n n A) :
    value D (B.map i) = i (value d B) := by
  have e (j : Fin 5) : (B.map i).map (D j) = (B.map (d j)).map i := by
    ext r s
    exact hd j _
  simp only [value, e, product5, AddMonoidHom.map_trace, Matrix.map_mul]

variable [Algebra R S] [IsNoetherianRing R] [IsLocalRing R] [IsLocalRing S]
  (U : Submonoid R) [IsLocalization U S] [Algebra A L]

include U in
/-- The restriction of the trace class is regular in the local model.
A is the ring of polynomials with coefficients in the rational subfield,
L the corresponding finite free extension, and S the local generic ring. -/
theorem restricted_regular {ι' n' : Type} [Fintype ι'] [DecidableEq ι']
    [Fintype n'] [DecidableEq n']
    (b : Basis ι' A L) (i : A →+* S) (φ : S →+* T)
    (δ : Fin 5 → Derivation ℤ L L) (d : Fin 5 → Derivation ℤ A A)
    (D : Fin 5 → Derivation ℤ S S)
    (hd : ∀ j y, δ j (algebraMap A L y) = algebraMap A L (d j y))
    (hi : ∀ j y, D j (i y) = i (d j y))
    (hD : ∀ j a, D j (algebraMap R S a) ∈ (algebraMap R S).range)
    (f : A) (f₀ : R) (he : i f = algebraMap R S f₀)
    (hf : ∀ j, φ (i (d j f)) = 0) (hf4 : d 4 f = 0)
    (s : List R) (hs : IsWeaklyRegular R s) (hm : Ideal.ofList s = IsLocalRing.maximalIdeal R)
    (B : Matrix n' n' L) (hB : B * B = algebraMap A L f • (1 : Matrix n' n' L)) :
    φ (i (Algebra.trace A L (value δ B))) ∈ (φ.comp (algebraMap R S)).range := by
  let ψ := (Algebra.leftMulMatrix b).toRingHom
  have hψ : ψ (algebraMap A L f) = f • (1 : Matrix ι' ι' A) :=
    ((Algebra.leftMulMatrix b).commutes f).trans (Algebra.algebraMap_eq_smul_one f)
  have hreg := trace_regular U D φ hD f₀ (fun j => by rw [← he, hi, hf])
    (by rw [← he, hi, hf4, map_zero]) s hs hm ((expand ψ B).map i)
    ((mapped_square _ (expand_square ψ B hψ hB) i).trans (by rw [he]))
  rw [map_value i d D hi] at hreg
  have eq := restriction b (φ.comp i) δ d hd B hB hf
  exact eq ▸ hreg

end
end DoubleOctic.Restriction

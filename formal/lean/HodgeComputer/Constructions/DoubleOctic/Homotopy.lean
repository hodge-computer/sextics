import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.Algebra.Module.Rat
import HodgeComputer.Constructions.ResidueCalculus.Piola
import HodgeComputer.Constructions.DoubleOctic.CliffordMatrix

/-!
# Polynomial deformation and divergence

The current in the matrix proof is computed without a nonsingular
Jacobian hypothesis. This file uses the shared determinant rule.
-/

namespace DoubleOctic.Homotopy

open Matrix DoubleOctic.CliffordMatrix
noncomputable section

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Columns, in derivative order. -/
def jac (D : ι → Derivation ℤ R R) (Y : ι → R) : Matrix ι ι R :=
  Matrix.of fun r j => D j (Y r)

/-- The current of a variation. -/
def current (D : ι → Derivation ℤ R R) (T : Derivation ℤ R R) (Y : ι → R) : ι → R :=
  (jac D Y).cramer fun r => T (Y r)

private theorem swap_det (A : Matrix ι ι R) (z w : ι → R) {i j : ι} (h : i ≠ j) :
    ((A.updateCol i z).updateCol j w).det +
      ((A.updateCol j z).updateCol i w).det = 0 := by
  have H : ((A.updateCol i z).updateCol j w).submatrix id (Equiv.swap i j) =
      (A.updateCol j z).updateCol i w := by
    ext a b
    by_cases hi : b = i
    · subst b
      simp
    by_cases hj : b = j
    · subst b
      simp [updateCol_ne h, updateCol_ne h.symm]
    simp only [submatrix_apply, Equiv.swap_apply_of_ne_of_ne hi hj, id_eq,
      updateCol_ne hi, updateCol_ne hj]
  rw [← H, det_permute', Equiv.Perm.sign_swap h]
  simp

private theorem off_diag {F : ι → ι → R} (h : ∀ i j, i ≠ j → F i j + F j i = 0) :
    ∑ i, ∑ j, F i j = ∑ i, F i i := by
  let G := fun i j => if i = j then 0 else F i j
  have e : ∑ i, ∑ j, G i j = 0 := by
    rw [← Fintype.sum_prod_type']
    apply Finset.sum_involution (fun a _ => a.swap)
    · rintro ⟨i, j⟩ _
      by_cases he : i = j
      · subst j
        simp [G]
      · simpa [G, he, Ne.symm he] using h i j he
    · rintro ⟨i, j⟩ _ hn he
      have e : j = i := congrArg Prod.fst he
      subst j
      exact hn (by simp [G])
    · intros
      rfl
    · intros
      exact Finset.mem_univ _
  have split : ∀ i j, F i j = G i j + (if i = j then F i i else 0) := by
    intro i j
    by_cases he : i = j <;> simp [he, G]
  calc
    _ = ∑ i, ∑ j, (G i j + (if i = j then F i i else 0)) := by
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => split i j
    _ = _ := by simp only [Finset.sum_add_distrib, e, zero_add, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]

/-- The differentiated determinant is a divergence. The formula also
applies at a singular endpoint of a polynomial path. -/
theorem det_variation (D : ι → Derivation ℤ R R) (T : Derivation ℤ R R) (Y : ι → R)
    (hD : ∀ i j k, D i (D j (Y k)) = D j (D i (Y k)))
    (hT : ∀ j k, T (D j (Y k)) = D j (T (Y k))) :
    T (jac D Y).det = ∑ i, D i (current D T Y i) := by
  let A := jac D Y
  let z := fun k => T (Y k)
  let F := fun i j => ((A.updateCol i z).updateCol j
    (fun k => D i ((A.updateCol i z) k j))).det
  have e : ∀ i j, i ≠ j → F i j + F j i = 0 := by
    intro i j h
    simp only [F, updateCol_ne h, updateCol_ne h.symm]
    have hij : (fun k => D i (A k j)) = (fun k => D j (A k i)) := funext (hD i j)
    rw [hij]
    exact swap_det A z _ h
  have diag : ∀ i, F i i = (A.updateCol i (fun k => T (A k i))).det := by
    intro i
    apply congrArg Matrix.det
    ext k j
    by_cases hj : j = i
    · subst j
      simp only [updateCol_self]
      exact (hT i k).symm
    · simp only [updateCol_ne hj]
  rw [ResidueCalculus.derivation_det_columns]
  simp only [current, cramer_apply, ResidueCalculus.derivation_det_columns]
  change _ = ∑ i, ∑ j, F i j
  rw [off_diag e]
  exact Finset.sum_congr rfl fun i _ => (diag i).symm

/-- Cramer's identity paired with any row. -/
theorem current_pairing (D : ι → Derivation ℤ R R) (T : Derivation ℤ R R)
    (Y w : ι → R) :
    (w ᵥ* jac D Y) ⬝ᵥ current D T Y = (jac D Y).det * (w ⬝ᵥ (fun i => T (Y i))) := by
  rw [← dotProduct_mulVec, current, mulVec_cramer, dotProduct_smul, smul_eq_mul]

def grad (Y : Fin 5 → R) : Fin 5 → R := ![-2 * Y 0, Y 2, Y 1, Y 4, Y 3]

theorem chain (D : Derivation ℤ R R) (Y : Fin 5 → R) :
    grad Y ⬝ᵥ (fun i => D (Y i)) = D (quad Y) := by
  simp [grad, quad, dotProduct, Fin.sum_univ_succ, Derivation.leibniz]
  ring

theorem current_tangent (D : Fin 5 → Derivation ℤ R R) (T : Derivation ℤ R R)
    (Y : Fin 5 → R) (hT : T (quad Y) = 0) :
    ∑ i, D i (quad Y) * current D T Y i = 0 := by
  have h : (fun i => D i (quad Y)) = grad Y ᵥ* jac D Y :=
    funext fun i => (chain (D i) Y).symm
  change (fun i => D i (quad Y)) ⬝ᵥ current D T Y = _
  rw [h, current_pairing, chain, hT, mul_zero]

section Polynomial
open Polynomial

def extend (d : Derivation ℤ R R) : Derivation ℤ R[X] R[X] :=
  PolynomialModule.equivPolynomialSelf.compDer d.mapCoeffs

theorem extend_coeff (d : Derivation ℤ R R) (p : R[X]) (i : ℕ) :
    (extend d p).coeff i = d (p.coeff i) := rfl

@[simp] theorem extend_monomial (d : Derivation ℤ R R) (n : ℕ) (a : R) :
    extend d (monomial n a) = monomial n (d a) := by
  simp [extend]

@[simp] theorem extend_C (d : Derivation ℤ R R) (a : R) :
    extend d (C a) = C (d a) := by
  simp [← monomial_zero_left]

@[simp] theorem extend_X (d : Derivation ℤ R R) :
    extend d X = 0 := by simp [← monomial_one_one_eq_X]

def transport (Y : Fin 5 → R) (U V : R) : Fin 5 → R[X] :=
  path (fun i => C (Y i)) (C U) (C V) X

theorem transport_quad (Y : Fin 5 → R) {U V : R} (h : U * Y 3 + V * Y 1 = 1) :
    quad (transport Y U V) = C (quad Y) := by
  have e := congrArg (C : R →+* R[X]) h
  simp only [map_add, map_mul, map_one] at e
  unfold transport
  rw [path_quad (fun i => C (Y i)) (U := C U) (V := C V) X e]
  simp [quad]

theorem transport_eval (Y : Fin 5 → R) (U V : R) (i : Fin 5) (s : R) :
    (evalRingHom s) (transport Y U V i) = path Y U V s i := by
  fin_cases i <;> simp [transport, path]
  ring

theorem eval_extend (d : Derivation ℤ R R) (p : R[X]) (s : R) (h : d s = 0) :
    evalRingHom s (extend d p) = d (evalRingHom s p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | monomial n a =>
    rw [extend_monomial]
    simp [Derivation.leibniz, Derivation.leibniz_pow, h, mul_comm]

theorem eval_jac (D : Fin 5 → Derivation ℤ R R) (Y : Fin 5 → R)
    (U V s : R) (h : ∀ i, D i s = 0) :
    (evalRingHom s) (jac (fun i => extend (D i)) (transport Y U V)).det =
      (jac D (path Y U V s)).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  apply congrArg Matrix.det
  ext i j
  simp only [jac, Matrix.map_apply, Matrix.of_apply]
  exact (eval_extend _ (transport Y U V i) _ (h j)).trans
    (congrArg (D j) (transport_eval Y U V i s))

variable [Algebra ℚ R]

/-- Exact polynomial integration between the endpoints 0 and 1. -/
def integrate : R[X] →ₗ[R] R :=
  lsum fun n => ((n + 1 : ℚ)⁻¹) • LinearMap.id

theorem integrate_monomial (a : R) (n : ℕ) :
    integrate (monomial n a) = ((n + 1 : ℚ)⁻¹) • a := by
  rw [integrate, lsum_apply, sum_monomial_index]
  · rfl
  · simp

theorem integrate_derivative (p : R[X]) :
    integrate (derivative p) = evalRingHom 1 p - evalRingHom 0 p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]; abel
  | monomial n a =>
    rw [derivative_monomial, integrate_monomial]
    cases n with
    | zero => simp
    | succ n =>
      have h : (n : ℚ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      rw [← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_succ, smul_smul]
      simp [h]

theorem integrate_extend (D : Derivation ℤ R R) (p : R[X]) :
    integrate (extend D p) = D (integrate p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a => rw [extend_monomial, integrate_monomial, integrate_monomial, map_rat_smul]

theorem integrate_C_mul (a : R) (p : R[X]) :
    integrate (C a * p) = a * integrate p := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

omit [Algebra ℚ R] in
theorem extend_commute (D E : Derivation ℤ R R) (h : ∀ a, D (E a) = E (D a)) (p : R[X]) :
    extend D (extend E p) = extend E (extend D p) := by
  ext i
  simp only [extend_coeff, h]

omit [Algebra ℚ R] in
theorem extend_derivative (D : Derivation ℤ R R) (p : R[X]) :
    derivative (extend D p) = extend D (derivative p) := by
  ext i
  simp [extend_coeff, coeff_derivative, Derivation.leibniz, mul_comm]

/-- Integrate the determinant of a polynomial deformation. This uses
neither inverses of matrices nor coefficient searches. -/
theorem exists_current (D : Fin 5 → Derivation ℤ R R)
    (hD : ∀ i j a, D i (D j a) = D j (D i a))
    (Y : Fin 5 → R) {U V : R} (h : U * Y 3 + V * Y 1 = 1) :
    ∃ T : Fin 5 → R, (∑ j, D j (T j)) = (jac D Y).det ∧
      ∑ j, D j (quad Y) * T j = 0 := by
  let E := fun j => extend (D j)
  let Z := transport Y U V
  let ds := Derivation.restrictScalars ℤ (Polynomial.derivative' (R := R))
  let W := current E ds Z
  refine ⟨fun j => integrate (W j), ?_, ?_⟩
  · have v : derivative (jac E Z).det = ∑ j, extend (D j) (W j) :=
      det_variation E ds Z
        (fun i j k => extend_commute _ _ (hD i j) (Z k))
        (fun j k => extend_derivative (D j) (Z k))
    have atOne : evalRingHom 1 (jac E Z).det = (jac D Y).det := by
      exact (eval_jac D Y U V 1 (fun j => by simp)).trans (by rw [path_one])
    have atZero : evalRingHom 0 (jac E Z).det = 0 := by
      refine (eval_jac D Y U V 0 (fun j => map_zero _)).trans ?_
      exact Matrix.det_eq_zero_of_row_eq_zero 0 fun j => by simp [jac, path_zero]
    have e := congrArg integrate v
    rw [integrate_derivative, atOne, atZero, sub_zero, map_sum] at e
    exact (Finset.sum_congr rfl fun j _ => (integrate_extend (D j) (W j)).symm).trans e.symm
  · have hq : quad Z = C (quad Y) := transport_quad Y h
    have t : ∑ j, extend (D j) (quad Z) * W j = 0 :=
      current_tangent E ds Z (by
        change derivative (quad Z) = 0
        rw [hq, derivative_C])
    have e := congrArg integrate t
    simpa only [hq, extend_C, map_sum, integrate_C_mul, map_zero] using e

end Polynomial

/-- Pick a functional on the space of coefficients that kills exact derivatives
and retains a specified non-exact coefficient. No finite-dimensionality is needed. -/
theorem select_coefficient {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (d : L →ₗ[K] L) {a : L} (ha : a ∉ LinearMap.range d) :
    ∃ ℓ : L →ₗ[K] K, (∀ x, ℓ (d x) = 0) ∧ ℓ a = 1 := by
  let S := LinearMap.range d
  have ha' : S.mkQ a ≠ 0 := by
    rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
    exact ha
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one K ha'
  refine ⟨g.comp S.mkQ, fun x => ?_, hg⟩
  have h : S.mkQ (d x) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
  rw [LinearMap.comp_apply, h, map_zero]

/-- Drop the vertical derivative by a functional, keeping both identities.
Here R models the tensor product and S the field of base rational functions. -/
theorem spatial_current [Algebra ℚ R] {S : Type*} [CommRing S]
    (D : Fin 5 → Derivation ℤ R R) (d : Fin 4 → Derivation ℤ S S)
    (hD : ∀ i j a, D i (D j a) = D j (D i a))
    (Y : Fin 5 → R) {U V : R} (h : U * Y 3 + V * Y 1 = 1)
    (f : S) (ℓ : R →+ S)
    (hvert : D (Fin.last 4) (quad Y) = 0)
    (hkill : ∀ a, ℓ (D (Fin.last 4) a) = 0)
    (hcomm : ∀ (i : Fin 4) a, ℓ (D i.castSucc a) = d i (ℓ a))
    (hgrad : ∀ (i : Fin 4) a, ℓ (D i.castSucc (quad Y) * a) = d i f * ℓ a) :
    ∃ T : Fin 4 → S, (∑ j, d j (T j)) = ℓ (jac D Y).det ∧
      ∑ j, d j f * T j = 0 := by
  obtain ⟨W, hv, ht⟩ := exists_current D hD Y h
  refine ⟨fun j => ℓ (W j.castSucc), ?_, ?_⟩
  · rw [Fin.sum_univ_castSucc] at hv
    simpa only [map_add, map_sum, hkill, add_zero, hcomm] using congrArg ℓ hv
  · rw [Fin.sum_univ_castSucc, hvert, zero_mul, add_zero] at ht
    simpa only [map_sum, hgrad, map_zero] using congrArg ℓ ht

omit [DecidableEq ι] in
/-- Division preserves tangency and divides the divergence by the same
power of the invariant. This gives the relation at pole order two. -/
theorem divide_tangent {S : Type*} [Field S] (d : ι → Derivation ℤ S S)
    (f : S) (T : ι → S) (h : ∑ j, d j f * T j = 0) (q : ℕ) :
    let w := fun j => T j / f ^ q
    (∑ j, d j (w j)) - (∑ j, d j f * w j) / (2 * f) = (∑ j, d j (T j)) / f ^ q := by
  dsimp only
  have hz : ∑ j, d j f * (T j / f ^ q) = 0 := by
    simp only [← mul_assoc, div_eq_mul_inv, ← Finset.sum_mul, h, zero_mul]
  rw [hz, zero_div, sub_zero]
  have e (j : ι) : d j (T j / f ^ q) =
      d j (T j) / f ^ q - (((f ^ q)⁻¹ ^ 2 * (q : S) * f ^ (q-1)) * (d j f * T j)) := by
    rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, div_eq_mul_inv]
    ring
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, h, mul_zero, sub_zero]
  simp only [div_eq_mul_inv, Finset.sum_mul]

end
end DoubleOctic.Homotopy

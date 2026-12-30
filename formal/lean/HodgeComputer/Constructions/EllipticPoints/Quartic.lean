import HodgeComputer.Constructions.EllipticPoints.Pencil
import HodgeComputer.Constructions.EllipticPoints.Noncube
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# Irreducibility of the marking polynomial

A variation on Lemma 2 of Diamond and Burns. Set z = 1/λ and u = z² t.
After normalization the quartic specializes at z = 0 to u times an
irreducible cubic. A polynomial root must have degree at most two in z,
but the coefficients at z¹ and z³ give incompatible conditions.
-/

noncomputable section
namespace EllipticPoints.Quartic
open Polynomial
variable {F : Type} [Field F]

/-- Normalized quartic in u with polynomial coefficients in z. -/
def scaled (a b c d e : F) : F[X][X] :=
  X^4 + C (C a * X) * X^3 + C (C b * (X^3 - X)) * X^2 +
    C (C c * (1 + X^6)) * X + C (C d * X * (1 + X^6) - C e * (X^3 - X)^2)

private theorem monic_scaled (a b c d e : F) : (scaled a b c d e).Monic := by
  unfold scaled
  monicity!

private theorem degree_scaled (a b c d e : F) : (scaled a b c d e).natDegree = 4 := by
  unfold scaled
  compute_degree!

private theorem degree_bound (a b c d e : F) (p : F[X])
    (hp : IsRoot (scaled a b c d e) p) : p.natDegree ≤ 2 := by
  simp only [IsRoot, scaled, eval_add, eval_mul, eval_C, eval_X, eval_pow] at hp
  have h : p^4 = -(C a * X * p^3 + C b * (X^3 - X) * p^2 +
      C c * (1 + X^6) * p + (C d * X * (1 + X^6) - C e * (X^3 - X)^2)) := by
    rw [eq_neg_iff_add_eq_zero]
    simpa only [add_assoc] using hp
  by_contra! hdeg
  have hlt : (C a * X * p^3 + C b * (X^3 - X) * p^2 +
      C c * (1 + X^6) * p + (C d * X * (1 + X^6) - C e * (X^3 - X)^2)).natDegree <
      4 * p.natDegree := by
    compute_degree
    omega
  have := congrArg natDegree h
  rw [natDegree_neg, natDegree_pow] at this
  omega

private theorem no_root (a b c d e : F)
    (hb : b ≠ 0) (hd : d ≠ 0) (hc : ∀ x : F, x^3 + c ≠ 0)
    (p : F[X]) : ¬ IsRoot (scaled a b c d e) p := by
  intro hp
  have hdeg := degree_bound _ _ _ _ _ _ hp
  simp only [IsRoot, scaled, eval_add, eval_mul, eval_C, eval_X, eval_pow] at hp
  have h0 : p.coeff 0 = 0 := by
    have h : p.coeff 0 * ((p.coeff 0)^3 + c) = 0 := by
      have he := congrArg (eval 0) hp
      simp [← coeff_zero_eq_eval_zero] at he
      convert he using 1
      ring
    exact (mul_eq_zero.mp h).resolve_right (hc _)
  let v := p.coeff 1
  let w := p.coeff 2
  have hp' : p = (C v + C w * X) * X := by
    calc
      _ = _ := p.as_sum_range_C_mul_X_pow' (n := 3) (by omega)
      _ = _ := by simp [Finset.sum_range_succ, h0, v, w]; ring
  let q := C v + C w * X
  have hq : q = C v + C w * X := rfl
  change p = q * X at hp'
  rw [hp'] at hp
  have hj : (C c * C v + C d) * X + (C c * C w - C e) * X^2 -
      C b * C v^2 * X^3 +
      (q^4 + C a * q^3 + C b * (X * q^2 - 2 * C v * C w - C w^2 * X) +
        C c * q * X^3 + C d * X^3 - C e * (X^2 - 2)) * X^4 = 0 := by
    convert hp using 1
    rw [hq]
    ring
  have h1 := congrArg (fun r : F[X] => r.coeff 1) hj
  have h3 := congrArg (fun r : F[X] => r.coeff 3) hj
  simp [coeff_mul_X_pow', coeff_mul_X, coeff_C, ← map_pow, hb] at h1 h3
  exact hd (by simpa [h3] using h1)

/-- The reduction modulo z forces a linear factor, impossible by the root test. -/
theorem irreducible_scaled (a b c d e : F)
    (hb : b ≠ 0) (hd : d ≠ 0) (hc : ∀ x : F, x^3 + c ≠ 0) :
    Irreducible (scaled a b c d e) := by
  let Q := scaled a b c d e
  have hQ : Q.natDegree = 4 := degree_scaled _ _ _ _ _
  have hm : Q.Monic := monic_scaled _ _ _ _ _
  have hlin (p : F[X][X]) (h : p.Monic) (hdvd : p ∣ Q) : p.natDegree ≠ 1 := by
    intro h1
    rw [h.eq_X_add_C h1, ← sub_neg_eq_add, ← C_neg, dvd_iff_isRoot] at hdvd
    exact no_root _ _ _ _ _ hb hd hc _ hdvd
  let g := (X : F[X])^3 + C c
  have hg : g.natDegree = 3 := natDegree_X_pow_add_C
  have hgi : Irreducible g := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · simp [hg]
    · simpa [IsRoot, g] using hc
  let red := evalRingHom (0 : F)
  have hred : Q.map red = X * g := by
    simp [Q, scaled, red, g]
    ring
  rw [hm.irreducible_iff_natDegree]
  refine ⟨fun h => by simp [h] at hQ, ?_⟩
  intro p q hp hq he
  have hdeg : p.natDegree + q.natDegree = 4 := by rw [← hp.natDegree_mul hq, he, hQ]
  have hp1 := hlin p hp (by rw [← he]; exact dvd_mul_right _ _)
  have hq1 := hlin q hq (by rw [← he]; exact dvd_mul_left _ _)
  have hdvd : g ∣ p.map red * q.map red := by
    rw [← Polynomial.map_mul, he, hred]
    exact dvd_mul_left _ _
  rcases hgi.prime.dvd_or_dvd hdvd with h | h
  · have hn := natDegree_le_of_dvd h (hp.map red).ne_zero
    rw [hg, hp.natDegree_map] at hn
    omega
  · have hn := natDegree_le_of_dvd h (hq.map red).ne_zero
    rw [hg, hq.natDegree_map] at hn
    omega

variable [CharZero F]

private theorem undo_change (A B H z : F) (hA : A ≠ 0) (hz : z ≠ 0) :
    let l := z⁻¹
    let P : Cubic F := ⟨A, B*l, H*(l-l^3), 1+l^6⟩
    let k := 3*A^2*l^8
    (Pencil.Q P).comp (C (l^2) * X) =
      C k * (X^4 +
        C ((4*B/(3*A))*z) * X^3 +
        C ((2*H/A)*(z^3-z)) * X^2 +
        C ((4/A)*(1+z^6)) * X +
        C ((4*B/(3*A^2))*z*(1+z^6) - (H^2/(3*A^2))*(z^3-z)^2)) := by
  dsimp only
  rw [Pencil.quartic]
  simp only [add_comp, sub_comp, mul_comp, pow_comp, C_comp, X_comp, ofNat_comp]
  rw [mul_add, mul_add, mul_add, mul_add]
  simp only [mul_pow, ← mul_assoc, ← map_mul, ← map_pow, ← C_eq_natCast, add_sub_assoc, ← map_sub]
  iterate 4 apply congrArg₂ (· + ·)
  all_goals
    try apply congrArg (· * X ^ 4)
    try apply congrArg (· * X ^ 3)
    try apply congrArg (· * X ^ 2)
    try apply congrArg (· * X)
    apply congrArg C
    field_simp
    ring

/-- Over F(λ), with λ represented by the inverse of the indeterminate, the
quartic is irreducible if −4/A is not a cube and B,H are nonzero. -/
theorem irreducible_Q (A B H : F) (hA : A ≠ 0) (hB : B ≠ 0) (hH : H ≠ 0)
    (hc : ∀ x : F, x^3 ≠ -4/A) :
    let l := (RatFunc.X : RatFunc F)⁻¹
    Irreducible (Pencil.Q ⟨RatFunc.C A, RatFunc.C B*l, RatFunc.C H*(l-l^3), 1+l^6⟩) := by
  have hi := irreducible_scaled (4*B/(3*A)) (2*H/A) (4/A) (4*B/(3*A^2)) (H^2/(3*A^2))
    (by simp [hA, hH]) (by simp [hA, hB]) (fun x => by
      simpa [neg_div, ← sub_eq_add_neg, add_eq_zero_iff_eq_neg] using hc x)
  have hir := ((monic_scaled _ _ _ _ _).irreducible_iff_irreducible_map_fraction_map
    (K := RatFunc F)).mp hi
  dsimp only
  refine ((irreducible_comp_iff (g := C ((RatFunc.X : RatFunc F)⁻¹ ^ 2) * X)).mp ?_).1
  rw [undo_change _ _ _ _ (by simp [hA]) RatFunc.X_ne_zero]
  rw [irreducible_isUnit_mul (isUnit_C.mpr (by simp [hA, RatFunc.X_ne_zero]))]
  simp only [scaled, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C] at hir
  simpa only [map_pow, map_one, map_mul, map_sub, map_add, RatFunc.algebraMap_C,
    RatFunc.algebraMap_X, map_div₀, map_ofNat] using hir

/-- The quartic of (5) for the exact skew pencil. Use F containing c,
b transcendental over F and λ⁻¹ transcendental over F(b). -/
theorem skew (c : F) (hc : 1 + c^6 ≠ 0) :
    let b := (RatFunc.X : RatFunc F)
    let l := (RatFunc.X : RatFunc (RatFunc F))⁻¹
    Irreducible (Pencil.Q (Pencil.pencil (RatFunc.C b) (RatFunc.C (RatFunc.C c)) l)) := by
  let b : RatFunc F := RatFunc.X
  let l := (RatFunc.X : RatFunc (RatFunc F))⁻¹
  let A := 1 + b^6 + RatFunc.C (c^6)
  let B := b * (1 + b^2 * RatFunc.C c)
  let H := b / 7
  have hA : A ≠ 0 := by
    simpa [A, b, eq_comm] using Noncube.noncube c hc 0
  have hB : B ≠ 0 := by
    simpa [B, b, RatFunc.algebraMap_eq_C, Pencil.pencil, RatFunc.X_ne_zero] using
      Pencil.second_coefficient RatFunc.X (RatFunc.transcendental_X (K := F)) c 1 one_ne_zero
  have hH : H ≠ 0 := by simp [H, b, RatFunc.X_ne_zero]
  have h := irreducible_Q A B H hA hB hH (Noncube.no_root c hc)
  have he : Pencil.pencil (RatFunc.C b) (RatFunc.C (RatFunc.C c)) l =
      ⟨RatFunc.C A, RatFunc.C B*l, RatFunc.C H*(l-l^3), 1+l^6⟩ := by
    simp only [Pencil.pencil, A, B, H, map_add, map_mul, map_pow, map_one, map_div₀, map_ofNat]
    congr 1 <;> ring
  change Irreducible (Pencil.Q (Pencil.pencil (RatFunc.C b) (RatFunc.C (RatFunc.C c)) l))
  rw [he]
  exact h

end EllipticPoints.Quartic

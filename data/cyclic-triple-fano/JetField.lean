import Proposal.DelPezzo

/-!
# Shifting the differentiated jet equations

The six jets form a square system. Dividing a column by the time
variable and dropping its constant term shifts the equations and
defines a nilpotent operator. In the jet basis three of its diagonal
entries vanish immediately. The remaining three give the weighted
trace needed for the divergence.

Prepared with OpenAI Codex assistance.
-/

noncomputable section
namespace CyclicTriple.Directions
open Polynomial

variable {L : Type*} [Field L]

private def shift (t : L) : Matrix I I L :=
  fun i j => if j.val = i.val + 1 then -(6*t^2) else 0

private def transport (t : L) (a s z : I → L) : Matrix I I L :=
  fun i => ![a i * (6*t^2), s i * (3*t^2), if i = 1 then -(6*t^2) else 0,
    z i * 2, if i = 3 then -(6*t^2) else 0, if i = 4 then -(6*t^2) else 0]

private theorem shift_apply (t : L) (A B Z : L[X])
    (ha : A.natDegree ≤ 5) (hb : B.natDegree ≤ 4) (hz : Z.natDegree ≤ 3) (i j : I) :
    (shift t * jac A B Z) i j = -(6*t^2) * (columns A B Z j).coeff (i.val + 2) := by
  rw [Matrix.mul_apply]
  by_cases hi : i.val + 1 < 6
  · let r : I := ⟨i.val+1, hi⟩
    rw [Finset.sum_eq_single r]
    · simp [shift, r, jac]
    · intro l _ hl
      have h : l.val ≠ i.val + 1 := fun e => hl (Fin.ext e)
      simp [shift, h]
    · simp
  · have hh : i.val = 5 := by omega
    have h (r : I) : r.val ≠ i.val + 1 := by omega
    have hdeg : (columns A B Z j).natDegree ≤ 6 := by
      fin_cases j <;> simp [columns] <;> compute_degree <;> omega
    simp [shift, h, coeff_eq_zero_of_natDegree_lt (show (columns A B Z j).natDegree < i.val+2 by omega)]

private theorem transport_eq (t : L) (A B Z : L[X])
    (ha : A.natDegree ≤ 5) (hb : B.natDegree ≤ 4) (hz : Z.natDegree ≤ 3)
    (a s z : I → L)
    (da : ∀ i : I, (∑ j, jac A B Z i j * a j) + A.coeff (i.val+1) = 0)
    (ds : ∀ i : I, (∑ j, jac A B Z i j * s j) + B.coeff (i.val+1) * 2 = 0)
    (dz : ∀ i : I, (∑ j, jac A B Z i j * z j) + Z.coeff (i.val+1) * (3*t^2) = 0) :
    jac A B Z * transport t a s z = shift t * jac A B Z := by
  ext i j
  rw [shift_apply t A B Z ha hb hz, Matrix.mul_apply]
  fin_cases j
  · simp [transport, ← mul_assoc, ← Finset.sum_mul, columns, coeff_mul_X]
    linear_combination (6*t^2) * da i
  · simp [transport, ← mul_assoc, ← Finset.sum_mul, columns, coeff_mul_X]
    linear_combination (3*t^2) * ds i
  · simp [transport, jac, columns, mul_ite, pow_two, ← mul_assoc, coeff_mul_X]
    ring
  · simp [transport, ← mul_assoc, ← Finset.sum_mul, columns, coeff_mul_X]
    linear_combination 2 * dz i
  · simp [transport, jac, columns, mul_ite, pow_two, ← mul_assoc, coeff_mul_X]
    ring
  · simp [transport, jac, columns, mul_ite, show (X : L[X])^3 = X^2*X by ring,
      ← mul_assoc, coeff_mul_X]
    ring

theorem weighted_trace (t : L) (A B Z : L[X])
    (ha : A.natDegree ≤ 5) (hb : B.natDegree ≤ 4) (hz : Z.natDegree ≤ 3)
    (hj : IsUnit (jac A B Z).det) (a s z : I → L)
    (da : ∀ i : I, (∑ j, jac A B Z i j * a j) + A.coeff (i.val+1) = 0)
    (ds : ∀ i : I, (∑ j, jac A B Z i j * s j) + B.coeff (i.val+1) * 2 = 0)
    (dz : ∀ i : I, (∑ j, jac A B Z i j * z j) + Z.coeff (i.val+1) * (3*t^2) = 0) :
    6*t^2*a 0 + 3*t^2*s 1 + 2*z 3 = 0 := by
  have h := congrArg (fun M => Matrix.trace ((jac A B Z)⁻¹ * M))
    (transport_eq t A B Z ha hb hz a s z da ds dz)
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hj, Matrix.one_mul,
    Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hj, Matrix.mul_one] at h
  norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_succ, shift, transport] at h
  linear_combination h

end CyclicTriple.Directions
end

/-!
# A primitive on the simple jet locus

Use the radial derivative in the three Y coordinates in place of a
derivative in the squared scale. Dividing by Y₀ compensates for the
divergence of the radial derivative. Its fourth power in the deformation
then produces the desired cubic factor in the source.

Prepared with OpenAI Codex assistance.
-/

noncomputable section
namespace CyclicTriple.Directions
open ResidueCalculus DoubleOctic.PoleReduction

variable {L : Type} [Field L]

private def radial (D : I → Derivation ℤ L L) (x : I → L) :=
  x 0 • D 0 + x 1 • D 1 + x 4 • D 4

private def raw (x u : I → L) : I → L :=
  ![3*x 0*x 5^2*u 1, 3*x 1*x 5^2*u 1, 6*x 5^2*u 0,
    0, 3*x 4*x 5^2*u 1, 2*u 3]

private theorem raw_div (D : I → Derivation ℤ L L) (k : L) (x u : I → L)
    (hx : ∀ i j, D i (x j) = if j = i then 1 else 0)
    (hk : ∀ i, D i k = 0)
    (hp : ∀ i (j : I), D i ((path k x u).coeff (j.val+1)) = 0)
    (hj : IsUnit (J k x u).det) :
    fieldDivergence D (raw x u) = 3*x 5^2*u 1 := by
  have ht := weighted_trace (x 5) (ga k x u) (gs k x u) (gz k x u)
    (degreeA k x u) (degreeS k x u) (degreeZ k x u) hj
    (motion (D 2) u 0) (motion (radial D x) u 1) (motion (D 5) u 0)
    (by
      intro i
      have h := motion_row (D 2) k x u 0 (hk _) (by simp [hx]) (by simp [hx])
        (by simp [hx]) (by simp [hx]) i
      simpa [J, hx, hp] using h.symm)
    (by
      intro i
      have h := motion_row (radial D x) k x u 1
        (by simp [radial, hk])
        (by simp [radial, hx])
        (by simp [radial, hx])
        (by simp [radial, hx])
        (by simp [radial, hx]) i
      have hrad : radial D x ((path k x u).coeff (i.val+1)) = 0 := by
        simp [radial, hp]
      have h2 : radial D x (x 2) = 0 := by
        simp [radial, hx]
      have h5 : radial D x (x 5) = 0 := by
        simp [radial, hx]
      simpa [J, hrad, h2, h5] using h.symm)
    (by
      intro i
      have h := motion_row (D 5) k x u 0 (hk _) (by simp [hx]) (by simp [hx])
        (by simp [hx]) (by simp [hx]) i
      simpa [J, hx, hp] using h.symm)
  simp [motion, radial, smul_eq_mul] at ht
  have hn (i : I) (n : ℕ) [n.AtLeastTwo] : D i (ofNat(n) : L) = 0 := by
    exact Derivation.map_natCast _ n
  simp [fieldDivergence, raw, Fin.sum_univ_succ, Derivation.leibniz, Derivation.leibniz_pow,
    smul_eq_mul, hx, hn]
  linear_combination ht

private theorem normal_raw (D : I → Derivation ℤ L L) (k : L) (x u : I → L)
    (hx : ∀ i j, D i (x j) = if j = i then 1 else 0)
    (hk : ∀ i, D i k = 0)
    (h1 : (path k x u).coeff 1 = 0) :
    normal D (raw x u) (form k x (x 2) 1 (x 5^3) 0) = -(6*x 0)*(x 2*x 5^2*x 0^3) := by
  let d := ∑ i, raw x u i • D i
  have hd (a : L) : d a = normal D (raw x u) a := by
    simp [d, normal, Fin.sum_univ_succ]
  have hk' : d k = 0 := by simp [hd, normal, hk]
  have hx' (i : I) : d (x i) = raw x u i := by simp [hd, normal, hx]
  rw [← hd, differentiate d k x (x 2) 1 (x 5^3) 0 (3*x 5^2*u 1) hk'
      (by rw [hx']; simp [raw]; ring) (by rw [hx']; simp [raw]; ring)
      (by rw [hx']; rfl) (by rw [hx']; simp [raw]; ring)]
  rw [first] at h1
  simp [hx', raw, Derivation.leibniz_pow, Derivation.map_one_eq_zero, nsmul_eq_mul, smul_eq_mul]
  linear_combination 6*x 5^2 * h1

theorem primitive [CharZero L] (D : I → Derivation ℤ L L) (k : L) (x u : I → L)
    (hx : ∀ i j, D i (x j) = if j = i then 1 else 0)
    (hk : ∀ i, D i k = 0)
    (hp : ∀ i (j : I), D i ((path k x u).coeff (j.val+1)) = 0)
    (h1 : (path k x u).coeff 1 = 0)
    (hj : IsUnit (J k x u).det) (h0 : x 0 ≠ 0) :
    ∃ w : I → L, (form k x (x 2) 1 (x 5^3) 0)^2 * fieldDivergence D w =
      x 2 * x 5^2 * x 0^3 := by
  let F := form k x (x 2) 1 (x 5^3) 0
  let v := fun i => raw x u i / (6*x 0)
  have h6 : (6 : L)*x 0 ≠ 0 := mul_ne_zero (by norm_num) h0
  have hn (i : I) : D i 6 = 0 := by exact Derivation.map_natCast _ 6
  have hv : fieldDivergence D v = 0 := by
    apply (mul_eq_zero.mp (show (6*x 0)^2 * fieldDivergence D v = 0 from ?_)).resolve_left
      (pow_ne_zero _ h6)
    have hpole := div_pole D (raw x u) (6*x 0) 0
    simp only [Nat.zero_add, pow_one, Nat.cast_one, one_mul, raw_div D k x u hx hk hp hj] at hpole
    unfold v
    rw [hpole]
    simp [normal, Derivation.leibniz, hx, hn, smul_eq_mul, raw]
    ring
  have hnormal : normal D v F = -(x 2 * x 5^2 * x 0^3) := by
    have h : normal D v F = normal D (raw x u) F / (6*x 0) := by
      simp only [normal, v, div_mul_eq_mul_div, Finset.sum_div]
    rw [h, normal_raw D k x u hx hk h1]
    field_simp
  refine ⟨fun i => v i / F, ?_⟩
  simpa only [Nat.zero_add, pow_one, Nat.cast_one, one_mul, hv, hnormal, mul_zero,
    zero_sub, neg_neg] using div_pole D v F 0

end CyclicTriple.Directions

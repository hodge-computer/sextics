import Proposal.PfTheta
import Mathlib.LinearAlgebra.Determinant
import Mathlib.GroupTheory.Perm.Fin

/-!
# Complementary skew blocks

The two complementary blocks satisfy a quadratic identity.

Prepared with OpenAI Codex assistance.
-/

set_option autoImplicit false

namespace PfaffianCurrent.Four
open Matrix
noncomputable section

variable {R : Type*} [CommRing R]

abbrev Vec (R : Type*) := Fin 6 → R
abbrev Mat (R : Type*) := Matrix (Fin 4) (Fin 4) R

def A (x : Vec R) : Mat R :=
  !![0, x 0, x 2, x 4; -x 0, 0, x 5, x 3; -x 2, -x 5, 0, x 1; -x 4, -x 3, -x 1, 0]

def B (x : Vec R) : Mat R :=
  !![0, x 1, -x 3, x 5; -x 1, 0, x 4, -x 2; x 3, -x 4, 0, x 0; -x 5, x 2, -x 0, 0]

theorem A_add (x y : Vec R) : A (x + y) = A x + A y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A, add_comm]

theorem B_add (x y : Vec R) : B (x + y) = B x + B y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [B, add_comm]

theorem A_smul (s : R) (x : Vec R) : A (s • x) = s • A x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A]

theorem B_smul (s : R) (x : Vec R) : B (s • x) = s • B x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [B]

def quadratic (x : Vec R) := -(x 0*x 1 - x 2*x 3 + x 4*x 5)

theorem AB (x : Vec R) : A x * B x = quadratic x • (1 : Mat R) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four, A, B,
    quadratic] <;> ring

theorem BA (x : Vec R) : B x * A x = quadratic x • (1 : Mat R) := by
  have ha : (A x)ᵀ = - A x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hb : (B x)ᵀ = - B x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B]
  simpa only [transpose_mul, ha, hb, neg_mul_neg, transpose_smul, transpose_one] using
    congrArg Matrix.transpose (AB x)

end
end PfaffianCurrent.Four

/-!
## Antisymmetrizing a six-row minor and two extra coordinates

Expand the minor and extend each of its permutations by two fixed
points. Right multiplication reindexes the large determinant. The
multiplicity is the order of the symmetric group on six letters.
-/

namespace PfaffianCurrent.Four
open Matrix Equiv
noncomputable section

variable {R : Type*} [CommRing R]

def columns (z : Fin 8 → Vec R) (u v : Fin 8 → R) : Matrix (Fin 8) (Fin 8) R :=
  Matrix.of fun i => Fin.snoc (α := fun _ => R)
    (Fin.snoc (α := fun _ => R) (z i) (u i)) (v i)

abbrev S₆ := Equiv.Perm (Fin 6)
abbrev S₈ := Equiv.Perm (Fin 8)

private def initial : Fin 6 ≃ {i : Fin 8 // i.val < 6} where
  toFun i := ⟨i.castSucc.castSucc, i.isLt⟩
  invFun i := ⟨i.val.val, i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def first (z : Fin 8 → Vec R) (σ : S₈) (i : Fin 6) : Vec R :=
  z (σ i.castSucc.castSucc)

private theorem products (z : Fin 8 → Vec R) (u v : Fin 8 → R) (σ : S₈) (τ : S₆) :
    (∏ i, columns z u v ((σ * τ.extendDomain initial) i) i) =
      (∏ i, first z σ (τ i) i) * u (σ 6) * v (σ 7) := by
  have h (i : Fin 6) :
      τ.extendDomain initial i.castSucc.castSucc = (τ i).castSucc.castSucc :=
    τ.extendDomain_apply_image initial i
  have h6 : τ.extendDomain initial (Fin.last 6).castSucc = (6 : Fin 8) :=
    τ.extendDomain_apply_not_subtype initial (by decide)
  have h7 : τ.extendDomain initial (Fin.last 7) = (7 : Fin 8) :=
    τ.extendDomain_apply_not_subtype initial (by decide)
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  simp only [columns, of_apply, Fin.snoc_last, Fin.snoc_castSucc,
    Perm.mul_apply, h6, h7, h, first]

theorem expansion (z : Fin 8 → Vec R) (u v : Fin 8 → R) :
    (∑ σ : S₈, ((Perm.sign σ : ℤˣ) : ℤ) * (Matrix.of (first z σ)).det *
        u (σ 6) * v (σ 7)) = 720 * (columns z u v).det := by
  simp only [Matrix.det_apply', Finset.mul_sum, Finset.sum_mul, Matrix.of_apply]
  rw [Finset.sum_comm]
  trans ∑ _τ : S₆, (columns z u v).det
  · refine Finset.sum_congr rfl (fun τ _ => ?_)
    rw [Matrix.det_apply']
    refine Fintype.sum_equiv (Equiv.mulRight (τ.extendDomain initial)) _ _ ?_
    intro σ
    change _ = ((Perm.sign (σ * τ.extendDomain initial) : ℤˣ) : ℤ) *
      ∏ i, columns z u v ((σ * τ.extendDomain initial) i) i
    rw [products, Perm.sign_mul, Perm.sign_extendDomain, Units.val_mul, Int.cast_mul]
    simp only [mul_assoc]
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      show Nat.factorial 6 = 720 by decide, nsmul_eq_mul, Nat.cast_ofNat]
    rw [Matrix.det_apply', Finset.mul_sum]

end
end PfaffianCurrent.Four

/-!
## The four-by-four Pfaffian trace

The two complementary blocks satisfy a quadratic identity. The trace
difference already vanishes in length four. Consequently the length-six
trace difference is alternating even before antisymmetrization. Compute
it once on the coordinate basis to fix the orientation and scale.
-/

namespace PfaffianCurrent.Four
open Matrix
noncomputable section

variable {R : Type*} [CommRing R]

set_option maxHeartbeats 3000000 in
private theorem four (a b c d : Vec R) :
    trace (A a * B b * A c * B d) = trace (B a * A b * B c * A d) := by
  simp [trace, Fin.sum_univ_four, A, B]
  ring

def six (a b c d e f : Vec R) : R :=
  trace (A a * B b * A c * B d * A e * B f) -
  trace (B a * A b * B c * A d * B e * A f)

def volume (z : Fin 6 → Vec R) := six (z 0) (z 1) (z 2) (z 3) (z 4) (z 5)

private theorem repeat₁ (a b c d e : Vec R) : six a a b c d e = 0 := by
  simp only [six, AB, BA, smul_mul_assoc, one_mul, trace_smul, four, sub_self]

private theorem rotate (a b c d e f : Vec R) : six a b c d e f = -six b c d e f a := by
  rw [six, six, neg_sub, mul_assoc (A a * _ * _ * _), mul_assoc (B a * _ * _ * _)]
  simp only [mul_assoc]
  rw [trace_mul_comm (A a), trace_mul_comm (B a)]
  simp only [mul_assoc]

private theorem transpose (a b c d e f : Vec R) : six a b c d e f = -six b a c d e f := by
  have h := repeat₁ (a+b) c d e f
  have hx := repeat₁ a c d e f
  have hy := repeat₁ b c d e f
  simp only [six, A_add, B_add, add_mul, mul_add, trace_add] at h hx hy ⊢
  linear_combination h - hx - hy

private theorem repeat₂ (a b c d e : Vec R) : six a b a c d e = 0 := by
  rw [transpose, rotate, repeat₁, neg_zero, neg_zero]

private theorem repeat₃ (a b c d e : Vec R) : six a b c a d e = 0 := by
  rw [transpose, rotate, repeat₂, neg_zero, neg_zero]

private theorem repeat₄ (a b c d e : Vec R) : six a b c d a e = 0 := by
  rw [transpose, rotate, repeat₃, neg_zero, neg_zero]

private theorem repeat₅ (a b c d e : Vec R) : six a b c d e a = 0 := by
  rw [transpose, rotate, repeat₄, neg_zero, neg_zero]

set_option maxHeartbeats 1000000 in
private theorem alternating (z : Fin 6 → Vec R) (i j : Fin 6)
    (h : z i = z j) (hne : i ≠ j) : volume z = 0 := by
  suffices hlt : ∀ i j : Fin 6, i < j → z i = z j → volume z = 0 by
    rcases lt_or_gt_of_ne hne with h₁ | h₁
    · exact hlt i j h₁ h
    · exact hlt j i h₁ h.symm
  clear i j h hne
  intro i j hi he
  fin_cases i <;> fin_cases j <;> simp at hi he
  all_goals
    unfold volume
    rw [he]
    repeat
      first
      | solve | simp only [repeat₁, repeat₂, repeat₃, repeat₄, repeat₅, neg_zero]
      | rw [rotate]

set_option maxHeartbeats 1500000 in
def volumeForm : AlternatingMap R (Vec R) R (Fin 6) where
  toFun := volume
  map_update_add' := by
    let d : DecidableEq (Fin 6) := inferInstance
    intro inst
    rw [Subsingleton.elim inst d]
    clear inst
    intro z i x y
    fin_cases i <;> simp [volume, six, A_add, B_add,
      add_mul, mul_add, trace_add] <;> abel
  map_update_smul' := by
    let d : DecidableEq (Fin 6) := inferInstance
    intro inst
    rw [Subsingleton.elim inst d]
    clear inst
    intro z i s x
    fin_cases i <;> simp [volume, six, A_smul, B_smul,
      trace_smul, mul_sub]
  map_eq_zero_of_eq' := alternating

theorem volume_basis : volume (Pi.basisFun R (Fin 6)) = 1 := by
  simp [volume, six, trace, Fin.sum_univ_four, Pi.basisFun_apply, A, B]

theorem volume_det (z : Fin 6 → Vec R) : volume z = (Matrix.of z).det := by
  have h := AlternatingMap.eq_smul_basis_det (Pi.basisFun R (Fin 6)) volumeForm
  have hx : volumeForm (Pi.basisFun R (Fin 6)) = 1 := volume_basis
  rw [hx, one_smul] at h
  change volumeForm z = _
  rw [h, Pi.basisFun_det_apply]

def pad {M : Type*} [Zero M] (x : Fin 8 → M) : I → M := Fin.cons 0 x

/-- The trace alternating in eight slots, with the extra slot fixed. -/
def full (z : Fin 8 → Vec R) (u v : Fin 8 → R) : R :=
  let P := pad (A ∘ z)
  let Q := pad (B ∘ z)
  ∑ σ : Perm9, if σ 0 = 0 then
    sgn σ * (trace (P (σ 1) * Q (σ 2) * P (σ 3) * Q (σ 4) * P (σ 5) * Q (σ 6)) -
      trace (Q (σ 1) * P (σ 2) * Q (σ 3) * P (σ 4) * Q (σ 5) * P (σ 6))) *
      pad u (σ 7) * pad v (σ 8) else 0

private theorem pad_at {M : Type*} [Zero M] (x : Fin 8 → M) (σ : S₈) (i : Fin 8) :
    pad x (Equiv.Perm.decomposeFin.symm (0, σ) i.succ) = x (σ i) := by
  rw [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply]
  exact Fin.cons_succ _ _ _

/-- The integer multiplicity is positive for this ordering of the pairs. -/
theorem full_det (z : Fin 8 → Vec R) (u v : Fin 8 → R) :
    full z u v = 720 * (columns z u v).det := by
  rw [← expansion]
  unfold full
  rw [← Equiv.sum_comp (Equiv.Perm.decomposeFin (n := 8)).symm, Fintype.sum_prod_type]
  simp only [Equiv.Perm.decomposeFin_symm_apply_zero]
  rw [Finset.sum_eq_single 0]
  · refine Finset.sum_congr rfl fun σ _ => ?_
    rw [ite_eq_left rfl, ← volume_det, sgn, Equiv.Perm.decomposeFin.symm_sign,
      ite_eq_left rfl, one_mul]
    simp only [show (1 : Fin 9) = (0 : Fin 8).succ from rfl,
      show (2 : Fin 9) = (1 : Fin 8).succ from rfl,
      show (3 : Fin 9) = (2 : Fin 8).succ from rfl,
      show (4 : Fin 9) = (3 : Fin 8).succ from rfl,
      show (5 : Fin 9) = (4 : Fin 8).succ from rfl,
      show (6 : Fin 9) = (5 : Fin 8).succ from rfl,
      show (7 : Fin 9) = (6 : Fin 8).succ from rfl,
      show (8 : Fin 9) = (7 : Fin 8).succ from rfl, pad_at]
    rfl
  · intro i _ hi
    simp [hi]
  · simp

end
end PfaffianCurrent.Four

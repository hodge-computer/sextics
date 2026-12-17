import Proposal.Grid
import Proposal.LogGradient
import Proposal.Dehomogenize
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Bidegrees, sign and two distinguished coefficients

The form of degree four is monic linear in X and the second form has
degree zero in X. This will give both coprimality in the affine chart
and a direct test for a nontrivial motion of the presentation.
Prepared with OpenAI Codex and Lean Beam.
-/

noncomputable section
namespace OffPaired.Moving

open MvPolynomial DoubleOctic.Directions DoubleOctic.Projection DoubleOctic.CliffordMatrix
  DoubleOctic.Euler

variable {K : Type*} [Field K]

structure Shape (i : Fin 5) (p : P K) : Prop where
  diag : Diagonal p
  degree : Degree (width i) p
  par : IsWeightedHomogeneous parity p ((sign i : ℕ) : ZMod 2)

namespace Shape

variable {i : Fin 5} {p q : P K}

theorem add (hp : Shape i p) (hq : Shape i q) : Shape i (p+q) :=
  ⟨hp.diag.add hq.diag,hp.degree.add hq.degree,hp.par.add hq.par⟩

theorem zero (i : Fin 5) : Shape i (0 : P K) :=
  ⟨isWeightedHomogeneous_zero _ _ _,isWeightedHomogeneous_zero _ _ _,isWeightedHomogeneous_zero _ _ _⟩

theorem mono (i : Fin 5) (n : Exp) (c : K) {b : ℕ} (hn : Fits (width i) b (sign i) n) :
    Shape i (monomial n c) := by
  let j : Label (width i) b (sign i) := ⟨n,hn⟩
  exact ⟨isWeightedHomogeneous_monomial _ _ _ (label_diff j),
    isWeightedHomogeneous_monomial _ _ _ (label_deg j),
    isWeightedHomogeneous_monomial _ _ _ (label_parity j)⟩

theorem sum {I : Type*} [Fintype I] {p : I → P K} (h : ∀ j, Shape i (p j)) :
    Shape i (∑ j, p j) :=
  ⟨IsWeightedHomogeneous.sum _ _ _ (fun j _ => (h j).diag),
    IsWeightedHomogeneous.sum _ _ _ (fun j _ => (h j).degree),
    IsWeightedHomogeneous.sum _ _ _ (fun j _ => (h j).par)⟩

end Shape

theorem shape_sample (i : Fin 5) : Shape i (sample K i) := by
  fin_cases i
  · exact Shape.mono 0 (pack 6 0 1 0) 1 (b := 0) (by decide +kernel)
  · exact (Shape.mono 1 (pack 6 6 0 0) 1 (b := 0) (by decide +kernel)).add
      (Shape.mono 1 (pack 6 0 6 0) 1 (b := 0) (by decide +kernel))
  · exact (Shape.mono 2 (pack 6 0 0 0) 1 (b := 0) (by decide +kernel)).add
      (Shape.mono 2 (pack 6 6 6 0) 1 (b := 0) (by decide +kernel))
  · exact Shape.mono 3 (pack 4 0 0 1) 1 (b := 1) (by decide +kernel)
  · exact (Shape.mono 4 (pack 8 0 0 0) 1 (b := 0) (by decide +kernel)).add
      (Shape.mono 4 (pack 8 1 7 0) 1 (b := 0) (by decide +kernel))

theorem shape_move (v : Dir → K) (i : Fin 5) : Shape i (move v i) := by
  rw [move_apply]
  apply Shape.sum
  intro j
  split
  · next he => subst i; exact Shape.mono _ _ _ j.snd.val.property
  · exact Shape.zero _

theorem shape_extra (c : K) (i : Fin 5) : Shape i (extra c i) := by
  rw [extra,Pi.single_apply]
  split
  · next he => subst i; exact Shape.mono _ _ _ (b := 0) (by decide +kernel)
  · exact Shape.zero _

theorem shape (x : Axis → K) (i : Fin 5) : Shape i (forms x i) :=
  ((shape_sample i).add (shape_move (x ∘ some) i)).add (shape_extra (x none) i)

theorem quad_eq (x : Axis → K) : family (base x) = quad (forms x) := by
  have h := shape x
  refine family_eq (H := quad (forms x)) ?_ ?_ ?_
  · simpa only [Diagonal,quad,zero_add] using
      (((h 0).diag.neg.mul (h 0).diag).add ((h 1).diag.mul (h 2).diag)).add
        ((h 3).diag.mul (h 4).diag)
  · have h₀ : Degree 12 (-forms x 0 * forms x 0) := (h 0).degree.neg.mul (h 0).degree
    have h₁ : Degree 12 (forms x 1 * forms x 2) := (h 1).degree.mul (h 2).degree
    have h₃ : Degree 12 (forms x 3 * forms x 4) := (h 3).degree.mul (h 4).degree
    exact (h₀.add h₁).add h₃
  · have h₀ : IsWeightedHomogeneous parity (-forms x 0 * forms x 0) 0 :=
      (h 0).par.neg.mul (h 0).par
    have h₁ : IsWeightedHomogeneous parity (forms x 1 * forms x 2) 0 :=
      (h 1).par.mul (h 2).par
    have h₃ : IsWeightedHomogeneous parity (forms x 3 * forms x 4) 0 :=
      (h 3).par.mul (h 4).par
    exact (h₀.add h₁).add h₃

theorem omitted (v : Dir → K) (i : Fin 5) (n : Exp) (hn : ¬allowed i n) :
    (move v i).coeff n = 0 := by
  rw [move_apply,coeff_sum]
  apply Finset.sum_eq_zero
  intro j _
  split
  · next he =>
    subst i
    rw [coeff_monomial,ite_eq_right]
    exact fun h => hn (h ▸ j.snd.property)
  · rfl

theorem coeff_e (x : Axis → K) : (forms x 1).coeff (pack 6 6 0 0) = 1 := by
  let n := pack 6 6 0 0
  have h : (move (x ∘ some) 1).coeff n = 0 := omitted _ _ _ (by decide +kernel)
  rw [forms,Pi.add_apply,Pi.add_apply,extra,Pi.single_eq_of_ne (by decide : (1 : Fin 5) ≠ 3),
    add_zero]
  change (monomial n (1 : K)).coeff n + (monomial (pack 6 0 6 0) (1 : K)).coeff n +
    (move (x ∘ some) 1).coeff n = 1
  rw [h,coeff_monomial,coeff_monomial,ite_eq_left rfl,
    ite_eq_right (fun h => (by decide : (0 : ℕ) ≠ 6) (DFunLike.congr_fun h 1)),add_zero,add_zero]

theorem coeff_h (x : Axis → K) : (forms x 3).coeff (pack 4 0 0 0) = x none := by
  let n := pack 4 0 0 0
  have h : (move (x ∘ some) 3).coeff n = 0 := omitted _ _ _ (by decide +kernel)
  rw [forms,Pi.add_apply,Pi.add_apply,extra,Pi.single_eq_same]
  change (monomial (pack 4 0 0 1) (1 : K)).coeff n + (move (x ∘ some) 3).coeff n +
    (monomial n (x none)).coeff n = _
  rw [h,coeff_monomial,coeff_monomial,ite_eq_right (fun h => (by decide : (1 : ℕ) ≠ 0) (DFunLike.congr_fun h 3)),ite_eq_left rfl,
    add_zero,zero_add]

theorem log_move (v : Dir → K) {i : Fin 5} (hi : bound i = 0) :
    logD K 3 (move v i) = 0 := by
  rw [move_apply,map_sum]
  apply Finset.sum_eq_zero
  intro j _
  split
  · next he =>
    subst i
    have hn := j.snd.val.property.2.2.1
    rw [logD_mono,Nat.eq_zero_of_le_zero (hn.trans_eq hi),Nat.cast_zero,zero_mul,map_zero]
  · rw [map_zero]

theorem log_e (x : Axis → K) : logD K 3 (forms x 1) = 0 := by
  rw [forms,Pi.add_apply,Pi.add_apply,extra,Pi.single_eq_of_ne (by decide : (1 : Fin 5) ≠ 3),
    add_zero,map_add,log_move _ (show bound 1 = 0 from rfl),add_zero]
  change logD K 3 (monomial (pack 6 6 0 0) 1 + monomial (pack 6 0 6 0) 1) = 0
  rw [map_add,logD_mono,logD_mono]
  change monomial _ (((0 : ℕ) : K)*1) + monomial _ (((0 : ℕ) : K)*1) = 0
  simp

theorem log_h (x : Axis → K) : logD K 3 (forms x 3) = X 3 := by
  rw [forms,Pi.add_apply,Pi.add_apply,extra,Pi.single_eq_same,map_add,map_add,
    log_move _ (show bound 3 = 0 from rfl),add_zero,logD_mono]
  change logD K 3 (monomial (pack 4 0 0 1) 1) +
    monomial (pack 4 0 0 0) (((0 : ℕ) : K) * x none) = _
  rw [logD_mono,show pack 4 0 0 1 = Finsupp.single (3 : Fin 5) (1 : ℕ) by
      ext i
      rw [Finsupp.single_apply]
      fin_cases i <;> rfl,
    Finsupp.single_eq_same,Nat.cast_one,mul_one,Nat.cast_zero,zero_mul,map_zero,add_zero]
  rfl

theorem affine_h (x : Axis → K) : pderiv 3 (affine (forms x 3)) = 1 := by
  apply mul_left_cancel₀ (X_ne_zero (3 : Fin 4))
  rw [mul_one]
  change X 3 * partialD K 3 (affine (forms x 3)) = _
  rw [← affine_log,show Fin.castSucc (3 : Fin 4) = 3 from rfl,log_h]
  exact affine_X 3

theorem affine_e (x : Axis → K) : affine (forms x 1) ≠ 0 := by
  apply affine_ne (shape x 1).diag
  intro he
  have h := coeff_e x
  rw [he] at h
  exact zero_ne_one h

theorem affine_coprime [CharZero K] (x : Axis → K) :
    IsRelPrime (affine (forms x 1)) (affine (forms x 3)) := by
  have he : degreeOf 3 (affine (forms x 1)) = 0 := by
    have hz : X 3 * pderiv 3 (affine (forms x 1)) = 0 :=
      (affine_log 3 _).symm.trans ((congrArg affine (log_e x)).trans (map_zero _))
    apply Nat.eq_zero_of_le_zero
    rw [degreeOf_le_iff]
    intro m hm
    by_contra! hpos
    have h3 := (mul_eq_zero.mp hz).resolve_left (X_ne_zero _)
    have ha := coeff_pderiv (i := 3) (affine (forms x 1)) (m - Finsupp.single 3 1)
    rw [h3,tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hpos)] at ha
    change (0 : K) = _ at ha
    have h' := (mul_eq_zero.mp ha.symm).resolve_left (mem_support_iff.mp hm)
    rw [← Nat.cast_add_one] at h'
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _) h'
  rintro p ⟨q,hq⟩ ⟨r,hr⟩
  have hn := affine_e x
  rw [hq] at hn he
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at he
  have hp : pderiv 3 p = 0 :=
    pderiv_eq_zero_of_notMem_vars (fun h => mem_vars_iff_degreeOf_ne_zero.mp h (by omega))
  have h := affine_h x
  rw [hr,Derivation.leibniz,hp,smul_zero,add_zero,smul_eq_mul] at h
  exact isUnit_of_dvd_one ⟨_,h.symm⟩

end OffPaired.Moving

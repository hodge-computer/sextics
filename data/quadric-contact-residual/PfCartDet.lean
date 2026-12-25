import Proposal.PfCartClosed
import Mathlib.RingTheory.MvPolynomial.Basic
import Proposal.PfCartRows

/-!
# Cartier on determinants

The sixth derivative in each coordinate annihilates exact forms.
The one-form calculation then gives the seventh power of the
determinant. Dual coordinates can be adjoined as polynomial variables.

Adapted from the corresponding PowerDet module of short-power-five.
Prepared with OpenAI Codex assistance.
-/

namespace Power.CartierDet
open Matrix DoubleOctic.Homotopy Power.Closed
noncomputable section

variable {ι R : Type*} [CommRing R] (D : ι → Derivation ℤ R R)

def sweep : List ι → R →+ R
  | [] => AddMonoidHom.id R
  | i :: l => (sweep l).comp (iter (D i) 6)

theorem sweep_cons (i : ι) (l : List ι) (x : R) :
    sweep D (i::l) x = sweep D l (((D i)^[6]) x) := by
  rw [sweep, AddMonoidHom.comp_apply, iter_apply]

variable (hc : ∀ i j, Function.Commute (D i) (D j))
  (hn : ∀ i x, ((D i)^[7]) x = 0)

include hc hn in
theorem sweep_exact (l : List ι) {i : ι} (hi : i ∈ l) (x : R) :
    sweep D l (D i x) = 0 := by
  induction l generalizing x with
  | nil => exact (List.not_mem_nil hi).elim
  | cons j l ih =>
    rcases List.mem_cons.mp hi with rfl | hi
    · rw [sweep_cons, show ((D i)^[6]) (D i x) = 0 from hn i x, map_zero]
    · rw [sweep_cons, (hc j i).iterate_left 6 x, ih hi]

section Coordinates
variable [CharP R 7] [DecidableEq ι] (X : ι → R)
  (hX : ∀ i j, D i (X j) = if j = i then 1 else 0)

include hX in
theorem other (s : Finset ι) (i : ι) (hi : i ∉ s) (u : R) :
    D i ((∏ j ∈ s, X j ^ 6) * u^7) = 0 := by
  rw [Derivation.leibniz, seventh, smul_zero, zero_add, ResidueCalculus.derivation_prod_update]
  have hzero (j : ι) (hj : j ∈ s) : D i (X j ^ 6) = 0 := by
    simp [Derivation.leibniz_pow, hX, show j ≠ i from fun e => hi (e ▸ hj)]
  exact (congrArg (u^7 • ·) (Finset.sum_eq_zero fun j hj =>
    Finset.prod_eq_zero hj ((Function.update_self _ _ _).trans (hzero j hj)))).trans
      (smul_zero _)

include hX in
theorem top (l : List ι) (hl : l.Nodup) (u : R) :
    sweep D l ((∏ i ∈ l.toFinset, X i ^ 6) * u^7) = (-1 : R)^l.length * u^7 := by
  induction l with
  | nil => simp [sweep]
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    have hi : i ∉ l.toFinset := by simpa using hl.1
    rw [sweep_cons, List.toFinset_cons, Finset.prod_insert hi, mul_assoc,
      derivative_sixth (D i) (by simp [hX]) (other D X hX _ i hi u),
      map_neg, ih hl.2, List.length_cons, pow_succ (-1 : R), mul_neg_one, neg_mul]

variable [Fintype ι]
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

def left (Y : ι → R) : Matrix ι ι R :=
  Matrix.diagonal (fun i => Y i ^ 6) * jac D Y

def right (Y : ι → R) : Matrix ι ι R :=
  (jac D Y).map (frobenius R 7) * Matrix.diagonal (fun i => X i ^ 6)

omit [CharP R 7] in
theorem left_apply (Y : ι → R) (i j : ι) : left D Y i j = Y i^6 * D j (Y i) := by
  simp [left, jac]

theorem right_apply (Y : ι → R) (i j : ι) : right D X Y i j = (D j (Y i))^7 * X j^6 := by
  simp [right, jac, frobenius_def]

include hc in
omit [CharP R 7] in
theorem left_closed (Y : ι → R) : Power.Rows.Closed D (left D Y) := by
  intro i j k
  simp only [left_apply, Derivation.leibniz, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul,
    hc i j (Y k)]
  ring

include hX in
theorem right_closed (Y : ι → R) : Power.Rows.Closed D (right D X Y) := by
  intro i j k
  by_cases h : j = i
  · rw [h]
  · simp [right_apply, Derivation.leibniz_pow, hX, h, Ne.symm h, show (7 : R) = 0 from CharP.cast_eq_zero R 7]

include hc hn hX in
theorem coordinates (l : List ι) (hl : l.Nodup) (hm : ∀ i, i ∈ l) (Y : ι → R) :
    sweep D l ((∏ i, Y i ^ 6) * (jac D Y).det) = (-1 : R)^l.length * (jac D Y).det^7 := by
  have he : sweep D l (left D Y).det = sweep D l (right D X Y).det :=
    Power.Rows.replace D (sweep D l) (fun i => sweep_exact D hc hn l (hm i))
      _ _ (left_closed D hc Y) (right_closed D X hX Y)
      (fun i => by simpa only [left_apply, right_apply] using row D X hc hn hX (Y i))
  rw [left, det_mul, det_diagonal, right, det_mul, det_diagonal,
    show ((jac D Y).map (frobenius R 7)).det = (jac D Y).det^7 from
      ((frobenius R 7).map_det (jac D Y)).symm] at he
  have hs : l.toFinset = Finset.univ := Finset.eq_univ_of_forall (fun i => List.mem_toFinset.mpr (hm i))
  exact he.trans (by simpa only [hs, mul_comm (∏ i, X i ^ 6)] using top D X hX l hl (jac D Y).det)

end Coordinates

section Adjoin

open MvPolynomial DoubleOctic.Directions
variable [DecidableEq ι]

def enlarge (i : ι) : Derivation ℤ (MvPolynomial ι R) (MvPolynomial ι R) :=
  vertical (D i) + partialD R i

omit [DecidableEq ι] in
theorem enlarge_C (i : ι) (a : R) : enlarge D i (C a) = C (D i a) := by
  simp [enlarge]

theorem enlarge_X (i j : ι) : enlarge D i (X j) = if j = i then 1 else 0 := by
  simp [enlarge]

include hc in
theorem enlarge_commute (i j : ι) : Function.Commute (enlarge D i) (enlarge D j) :=
  commute_of_generators _ _
    (fun a => by simp only [enlarge_C, hc i j a])
    (fun k => by simp [enlarge_X, apply_ite])

variable [CharP R 7]

omit [DecidableEq ι] in
theorem seventh_mul {δ : Derivation ℤ R R} {x y : R} (hx : δ (δ x) = 0)
    (hy : (δ^[7]) y = 0) : (δ^[7]) (y*x) = 0 := by
  have hh : δ (δ (δ (δ (δ (δ (δ y)))))) = 0 := hy
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, Derivation.leibniz,
    smul_eq_mul, map_add, hx, map_zero, mul_zero, add_zero, hh]
  grind only

omit [DecidableEq ι] [CharP R 7] in
theorem seventh_add (δ : Derivation ℤ R R) {p q : R} (hp : (δ^[7]) p = 0) (hq : (δ^[7]) q = 0) :
    (δ^[7]) (p + q) = 0 := by
  rw [← iter_apply, map_add, iter_apply, iter_apply, hp, hq, zero_add]

include hn in
theorem enlarge_nil (i : ι) (p : MvPolynomial ι R) :
    ((enlarge D i)^[7]) p = 0 := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, enlarge_C,
      show D i (D i (D i (D i (D i (D i (D i c)))))) = 0 from hn i c, map_zero]
  | add p q hp hq => exact seventh_add (enlarge D i) hp hq
  | mul_X p j hp =>
    have hx : enlarge D i (enlarge D i (X j)) = 0 := by simp [enlarge_X, apply_ite]
    exact seventh_mul hx hp

omit [DecidableEq ι] [CharP R 7] in
theorem sweep_C (l : List ι) (x : R) : sweep (enlarge D) l (C x) = C (sweep D l x) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    have hs : Function.Semiconj (C : R →+* MvPolynomial ι R) (D i) (enlarge D i) :=
      fun a => (enlarge_C D i a).symm
    exact (sweep_cons (enlarge D) i l (C x)).trans
      ((congrArg (sweep (enlarge D) l) (hs.iterate_right 6 x).symm).trans
        ((ih _).trans (congrArg C (sweep_cons D i l x).symm)))

variable [Fintype ι]
include hc hn in
theorem determinant (l : List ι) (hl : l.Nodup) (hm : ∀ i, i ∈ l) (Y : ι → R) :
    sweep D l ((∏ i, Y i ^ 6) * (jac D Y).det) = (-1 : R)^l.length * (jac D Y).det^7 := by
  have h := coordinates (enlarge D) (enlarge_commute D hc) (enlarge_nil D hn)
    X (enlarge_X D) l hl hm (C ∘ Y)
  have he : (jac (enlarge D) (C ∘ Y)).det = C (jac D Y).det := by
    rw [RingHom.map_det]
    exact congrArg Matrix.det (Matrix.ext fun i j => enlarge_C D j (Y i))
  apply MvPolynomial.C_injective (σ := ι)
  simpa only [Function.comp_apply, he, ← map_pow, ← map_prod, ← map_mul, ← map_neg,
    ← map_one (C : R →+* MvPolynomial ι R), sweep_C] using h

end Adjoin
end
end Power.CartierDet

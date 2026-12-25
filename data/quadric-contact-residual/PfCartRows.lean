import Proposal.PfCartEight

/-!
# Determinants with closed rows

The variation identity of DoubleOctic.Homotopy extends to an arbitrary
matrix of closed one-forms. Replacing one row by an exact one-form
gives a divergence.

Adapted from the corresponding PowerRows module of short-power-five.
Prepared with OpenAI Codex assistance.
-/

namespace Power.Rows
open Matrix DoubleOctic.Homotopy
noncomputable section

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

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

def Closed (D : ι → Derivation ℤ R R) (A : Matrix ι ι R) : Prop :=
  ∀ i j k, D i (A k j) = D j (A k i)

theorem div_cramer (D : ι → Derivation ℤ R R) (A : Matrix ι ι R) (hD : Closed D A) (z : ι → R) :
    (∑ i, D i (A.cramer z i)) =
      ∑ i, (A.updateCol i (fun k => D i (z k))).det := by
  let F := fun i j => ((A.updateCol i z).updateCol j
    (fun k => D i ((A.updateCol i z) k j))).det
  have e : ∀ i j, i ≠ j → F i j + F j i = 0 := by
    intro i j h
    simp only [F, updateCol_ne h, updateCol_ne h.symm]
    have hij : (fun k => D i (A k j)) = (fun k => D j (A k i)) := funext (hD i j)
    rw [hij]
    exact swap_det A z _ h
  have diag : ∀ i, F i i = (A.updateCol i (fun k => D i (z k))).det := by
    intro i
    apply congrArg Matrix.det
    ext k j
    by_cases hj : j = i
    · subst j
      simp only [updateCol_self]
    · simp only [updateCol_ne hj]
  simp only [cramer_apply, ResidueCalculus.derivation_det_columns]
  change ∑ i, ∑ j, F i j = _
  rw [off_diag e]
  exact Finset.sum_congr rfl fun i _ => diag i

theorem div_single (D : ι → Derivation ℤ R R) (A : Matrix ι ι R)
    (hD : Closed D A) (r : ι) (p : R) :
    (∑ i, D i (A.cramer (Pi.single r p) i)) =
      (A.updateRow r (fun i => D i p)).det := by
  rw [div_cramer D A hD, ← det_transpose, ← updateCol_transpose, ← cramer_apply,
    cramer_eq_adjugate_mulVec, ← adjugate_transpose]
  simp only [← cramer_apply, cramer_eq_adjugate_mulVec, Matrix.mulVec, dotProduct, transpose_apply,
    Pi.single_apply, apply_ite (D _), map_zero, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

variable {S : Type*} [AddCommGroup S] (D : ι → Derivation ℤ R R) (I : R →+ S)
  (hI : ∀ i x, I (D i x) = 0)

include hI in
theorem exact_row (A : Matrix ι ι R) (hD : Closed D A) (r : ι) (p : R) :
    I (A.updateRow r (fun i => D i p)).det = 0 := by
  simp only [← div_single D A hD, map_sum, hI, Finset.sum_const_zero]

omit [Fintype ι] [DecidableEq ι] in
theorem closed_jac (hc : ∀ i j, Function.Commute (D i) (D j)) (Y : ι → R) :
    Closed D (jac D Y) := fun i j k => hc i j (Y k)

include hI in
theorem replace (A B : Matrix ι ι R) (hA : Closed D A) (hB : Closed D B)
    (h : ∀ i, ∃ p, ∀ j, A i j = B i j + D j p) : I A.det = I B.det := by
  let C (s : Finset ι) : Matrix ι ι R := Matrix.of fun i => if i ∈ s then A i else B i
  have hC (s : Finset ι) : Closed D (C s) := fun i j k =>
    if hk : k ∈ s then by simpa only [C, of_apply, ite_eq_left hk] using hA i j k
    else by simpa only [C, of_apply, ite_eq_right hk] using hB i j k
  suffices hs : ∀ s : Finset ι, I (C s).det = I B.det from by simpa [C] using! hs Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact congrArg (fun N : Matrix ι ι R => I N.det) (Matrix.ext fun i j => by simp [C])
  | @insert r s hr ih =>
    obtain ⟨p, hp⟩ := h r
    have hs : C (insert r s) = (C s).updateRow r (C s r + fun i => D i p) :=
      Matrix.ext fun i j =>
        if he : i = r then by simp [C, he, hr, hp]
        else by simp [C, he]
    rw [hs, det_updateRow_add, updateRow_eq_self, map_add, ih,
      exact_row D I hI (C s) (hC s), add_zero]

def cofactor (Y : ι → R) (r : ι) : Derivation ℤ R R :=
  ∑ i, ((jac D Y).cramer (Pi.single r (Y r)) i) • D i

theorem cofactor_apply (Y : ι → R) (r : ι) (x : R) :
    cofactor D Y r x = ∑ i, ((jac D Y).cramer (Pi.single r (Y r)) i) * D i x := by
  let ev : Derivation ℤ R R →+ R := ⟨⟨fun d => d x, rfl⟩, fun _ _ => rfl⟩
  exact map_sum ev (fun i => ((jac D Y).cramer (Pi.single r (Y r)) i) • D i) Finset.univ

theorem cofactor_generator (Y : ι → R) (r k : ι) :
    cofactor D Y r (Y k) = (jac D Y).det * (Pi.single r (Y r) : ι → R) k := by
  rw [cofactor_apply]
  simpa only [mulVec, dotProduct, jac, of_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using
    congrFun (Matrix.mulVec_cramer (jac D Y) (Pi.single r (Y r))) k

include hI in
theorem parts (hc : ∀ i j, Function.Commute (D i) (D j)) (Y : ι → R) (r : ι) (x : R) :
    I (x * (jac D Y).det + cofactor D Y r x) = 0 := by
  have hc' := div_single D (jac D Y) (closed_jac D hc Y) r (Y r)
  rw [show (fun i => D i (Y r)) = jac D Y r from rfl, updateRow_eq_self] at hc'
  rw [cofactor_apply, ← hc', Finset.mul_sum, ← Finset.sum_add_distrib, map_sum]
  exact Finset.sum_eq_zero fun i _ =>
    (congrArg I ((D i).leibniz x ((jac D Y).cramer (Pi.single r (Y r)) i)).symm).trans (hI i _)

end
end Power.Rows

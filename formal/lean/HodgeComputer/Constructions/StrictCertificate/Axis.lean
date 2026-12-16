import HodgeComputer.Constructions.StrictCertificate.Division
import HodgeComputer.Constructions.ResidueCalculus.HomogeneousField
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# A direction transverse to the highest form

The direction is (1,1,0,0,0,0). Euler's identity gives its top derivative
on any homogeneous input by evaluation at that point.
Prepared with OpenAI Codex.
-/

noncomputable section
namespace StrictCertificate.Axis

open MvPolynomial StrictCertificate.DirectionalOrder StrictCertificate.Division ResidueCalculus

abbrev I := Fin 6
abbrev P (k : Type*) [Field k] := MvPolynomial I k

variable (k : Type*) [Field k]

def axis : Derivation k (P k) (P k) := pderiv 0 + pderiv 1

def point : I → k := ![1,1,0,0,0,0]

theorem apply (p : P k) : axis k p = pderiv 0 p + pderiv 1 p := rfl

theorem variable_bound (i : I) : Bound (axis k) (X i) 1 := by
  change axis k (axis k (X i)) = 0
  simp only [apply, map_add, pderiv_X, Pi.single_apply]
  split_ifs <;> simp

theorem parameter : Degree (axis k) (X 0) 1 := by
  refine ⟨?_, variable_bound k 0⟩
  change axis k (X 0) ≠ 0
  simp [apply, pderiv_X]

theorem finite : StrictCertificate.DirectionalOrder.Finite (axis k) := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, by change axis k (C a) = 0; simp⟩
  | add p q hp hq =>
    obtain ⟨n, hn⟩ := hp
    obtain ⟨m, hm⟩ := hq
    exact ⟨max n m, (hn.mono (le_max_left _ _)).add (hm.mono (le_max_right _ _))⟩
  | mul_X p i hp =>
    obtain ⟨n, hn⟩ := hp
    exact ⟨n+1, hn.mul (variable_bound k i)⟩

theorem commute (i : I) : Function.Commute (axis k) (pderiv i) := by
  intro p
  rw [apply, apply, map_add, pderiv_comm 0 i, pderiv_comm 1 i]

variable {k} {p : P k} {n m : ℕ}

theorem partial_bound (hp : Bound (axis k) p n) (i : I) : Bound (axis k) (pderiv i p) n := by
  unfold Bound at *
  rw [(commute k i).iterate_left _ p, hp, map_zero]

theorem lower (hp : p.IsHomogeneous (n+1)) : (axis k p).IsHomogeneous n :=
  (pderiv_isHomogeneous hp 0).add (pderiv_isHomogeneous hp 1)

theorem constant (hp : p.IsHomogeneous 0) : axis k p = 0 := by
  rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hp
  rw [hp, apply, pderiv_C, pderiv_C, zero_add]

theorem upper (hp : p.IsHomogeneous n) : Bound (axis k) p n := by
  induction n generalizing p with
  | zero => exact constant hp
  | succ n ih =>
    rw [Bound, Function.iterate_succ_apply]
    exact ih (lower hp)

theorem value (hp : p.IsHomogeneous n) :
    eval (point k) (axis k p) = n • eval (point k) p := by
  have h := congrArg (eval (point k)) hp.sum_X_mul_pderiv
  simpa [Fin.sum_univ_succ, point, apply] using h

theorem last (hp : p.IsHomogeneous n) :
    eval (point k) ((axis k)^[n] p) = n.factorial • eval (point k) p := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih (lower hp), value hp, smul_smul, Nat.factorial_succ,
      Nat.mul_comm n.factorial]

theorem degree [CharZero k] (hp : p.IsHomogeneous n) (he : eval (point k) p ≠ 0) :
    Degree (axis k) p n := by
  refine ⟨fun h => ?_, upper hp⟩
  have hzero := last hp
  rw [h, map_zero, nsmul_eq_mul] at hzero
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) he hzero.symm

theorem lower_component (p : P k) (m : ℕ) :
    axis k (homogeneousComponent (m+1) p) = homogeneousComponent m (axis k p) := by
  rw [apply, apply, map_add, pderiv_component, pderiv_component]

theorem component (hp : (axis k)^[n] p = 0) (m : ℕ) :
    (axis k)^[n] (homogeneousComponent m p) = 0 := by
  induction n generalizing m p with
  | zero =>
    change p = 0 at hp
    simp [hp]
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hp ⊢
    cases m with
    | zero => rw [constant (homogeneousComponent_isHomogeneous _ _), iter_zero]
    | succ m =>
      rw [lower_component]
      exact ih hp m

theorem fixed_component {p : P k} (hp : Fixed (axis k) p) :
    ∃ m, Fixed (axis k) (homogeneousComponent m p) := by
  obtain ⟨a, ha⟩ := exists_coeff_ne_zero hp.ne
  refine ⟨a.degree, ⟨?_, component (n := 1) hp.zero _⟩⟩
  intro h
  have ha' := congrArg (fun q : P k => q.coeff a) h
  exact ha (by simpa [coeff_homogeneousComponent] using ha')

end StrictCertificate.Axis
end

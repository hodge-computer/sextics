import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# Dominance from a moving coordinate

If a polynomial curve starts at a generic point, adjoining one initial
coordinate that moves along the curve gives a dominant family. Specialization
at zero proves this directly, even in positive characteristic.
Prepared with OpenAI Codex assistance.
-/

namespace VariableLevels

open Polynomial

/-- If a specialization remains injective on a subring, an element which
specializes to a subring element but differs from it is transcendental over
that subring. Each hypothetical relation is divisible by the same linear
factor, and cancellation gives a relation of smaller degree. -/
theorem injective_of_specialization {R S T : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [CommRing T] (f : R →+* S) (g : S →+* T)
    (h : Function.Injective (g.comp f)) (b : S) (a : R)
    (he : g b = (g.comp f) a) (hne : b ≠ f a) :
    Function.Injective (eval₂RingHom f b) := by
  rw [injective_iff_map_eq_zero]
  intro p
  induction p using WellFounded.induction (measure natDegree).wf with
  | h p ih =>
    intro hp
    have ha : p.IsRoot a := by
      apply h
      rw [map_zero, ← eval₂_at_apply, ← he, ← hom_eval₂, ← coe_eval₂RingHom, hp, map_zero]
    obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr ha
    by_cases hq0 : q = 0
    · rw [hq, hq0, mul_zero]
    have hlt : q.natDegree < p.natDegree := by
      rw [hq, natDegree_mul (X_sub_C_ne_zero a) hq0, natDegree_X_sub_C]
      exact Nat.lt_add_of_pos_left Nat.one_pos
    rw [hq, map_mul, map_sub, coe_eval₂RingHom, eval₂_X, eval₂_C] at hp
    exact (hq0 (ih q hlt ((mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hne)))).elim

/-- Any moving coordinate supplies the extra parameter. In particular,
the speed at zero can vanish and no change of curve parameter is needed. -/
theorem dominance {k E : Type*} [Field k] [Field E] [Algebra k E] {n : ℕ}
    (x : Fin n → E) (c : Fin n → Polynomial E) (hx : AlgebraicIndependent k x)
    (hz : ∀ j, (c j).eval 0 = x j) (i : Fin n) (hi : c i ≠ C (x i)) :
    AlgebraicIndependent k (Fin.cons (C (x i)) c : Fin (n+1) → Polynomial E) := by
  let f := (MvPolynomial.aeval (R := k) c).toRingHom
  have h : (evalRingHom 0).comp f = (MvPolynomial.aeval (R := k) x).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [f, algebraMap_apply]
    · intro j
      simp [f, hz]
  have h' : Function.Injective ((evalRingHom 0).comp f) := by
    rw [h]
    exact hx
  have hf := injective_of_specialization f (evalRingHom 0) h' (C (x i)) (MvPolynomial.X i)
    (by simp [h]) (by simpa [f] using hi.symm)
  let e := (MvPolynomial.finSuccEquiv k n).toRingEquiv.toRingHom
  let y : Fin (n+1) → Polynomial E := Fin.cons (C (x i)) c
  have he : (MvPolynomial.aeval (R := k) y).toRingHom = (eval₂RingHom f (C (x i))).comp e := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [f, e, MvPolynomial.finSuccEquiv_apply, algebraMap_apply]
    · intro j
      refine Fin.cases ?_ (fun l => ?_) j <;>
        simp [f, e, y, MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ]
  change Function.Injective (MvPolynomial.aeval (R := k) y).toRingHom
  rw [he]
  exact hf.comp (MvPolynomial.finSuccEquiv k n).injective

end VariableLevels

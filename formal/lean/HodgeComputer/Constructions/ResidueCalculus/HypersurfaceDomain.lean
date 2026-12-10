import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic

/-!
Domain lemmas for the Fermat-curve base and its weighted quotient hypersurface.
These are intermediate construction lemmas, not a HasCertificate theorem.
Prepared with OpenAI ChatGPT assistance for contribution through fqlx.
-/

noncomputable section

namespace ResidueCalculus

open Polynomial

section MonicEmbedding

variable {R T : Type*} [CommRing R] [CommRing T]

/-- A monic polynomial quotient embeds after any injective coefficient map. -/
theorem adjoinRoot_map_injective (φ : R →+* T) (hφ : Function.Injective φ)
    (f : R[X]) (hf : f.Monic) :
    Function.Injective (AdjoinRoot.map φ f (f.map φ) (dvd_refl _)) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  induction z using AdjoinRoot.induction_on with
  | ih p =>
    have hp : (f.map φ) ∣ p.map φ := by
      change p.eval₂ ((AdjoinRoot.of (f.map φ)).comp φ)
        (AdjoinRoot.root (f.map φ)) = 0 at hz
      rw [← Polynomial.eval₂_map, ← AdjoinRoot.algebraMap_eq,
        ← Polynomial.aeval_def, AdjoinRoot.aeval_eq] at hz
      exact AdjoinRoot.mk_eq_zero.mp hz
    exact AdjoinRoot.mk_eq_zero.mpr ((Polynomial.map_dvd_map φ hφ hf).mp hp)

/-- Domainhood of a monic polynomial quotient descends along an injective
coefficient map. -/
theorem adjoinRoot_isDomain_of_monic_map (φ : R →+* T) (hφ : Function.Injective φ)
    (f : R[X]) (hf : f.Monic) [IsDomain (AdjoinRoot (f.map φ))] :
    IsDomain (AdjoinRoot f) :=
  (adjoinRoot_map_injective φ hφ f hf).isDomain _

end MonicEmbedding

section Eisenstein

variable {R : Type*} [CommRing R] [IsDomain R]

/-- A simple zero of the constant coefficient gives an elementary Eisenstein
criterion for the outer polynomial. The two occurrences of `X` belong to
different polynomial rings. -/
theorem irreducible_power_add_constant (g : R[X])
    (h0 : g.coeff 0 = 0) (h1 : g.coeff 1 ≠ 0) (n : ℕ) (hn : 0 < n) :
    Irreducible ((X : (R[X])[X])^n + C g) := by
  let P : Ideal R[X] := Ideal.span {X}
  have hP : P.IsPrime := (Ideal.span_singleton_prime (by simp)).mpr Polynomial.prime_X
  have hm : ((X : (R[X])[X])^n + C g).Monic :=
    monic_X_pow_add_C g (Nat.ne_of_gt hn)
  have he : ((X : (R[X])[X])^n + C g).IsEisensteinAt P :=
    hm.isEisensteinAt_of_mem_of_notMem hP.ne_top (by
      intro k hk
      rw [natDegree_X_pow_add_C] at hk
      simp only [coeff_add, coeff_X_pow, ite_eq_right (Nat.ne_of_lt hk), zero_add, coeff_C]
      split_ifs
      · exact Ideal.mem_span_singleton.mpr (Polynomial.X_dvd_iff.mpr h0)
      · exact Ideal.zero_mem P) (by
      simp only [coeff_add, coeff_X_pow, ite_eq_right (Nat.ne_of_lt hn), coeff_C_zero,
        zero_add]
      intro hg
      have hd : (X : R[X])^2 ∣ g := by
        simpa only [P, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using hg
      exact h1 ((Polynomial.X_pow_dvd_iff.mp hd) 1 (by decide)))
  exact he.irreducible hP hm.isPrimitive (by simpa using hn)

end Eisenstein

section SexticSpecializations

variable {R : Type*} [CommRing R]

/-- Specialization `(X1, X2, Y0, Y1, Y2) ↦ (0, 0, X + 1, 0, eta)` where `eta^6 = -1`,
sending `X0^6 + Y0^6 + Y2^6 + ...` to `X0^6 + ((X + 1)^6 - 1)`. -/
def eisensteinSixthSpecialization (eta : R) : MvPolynomial (Fin 5) R →+* R[X] :=
  MvPolynomial.eval₂Hom C ![0, 0, X + 1, 0, C eta]

/-- Eisenstein irreducibility of `X^6 + ((X + 1)^6 - 1)` over `R[X]`. -/
theorem irreducible_sixth_add_shifted_sixth [IsDomain R] [CharZero R] :
    Irreducible ((X : (R[X])[X]) ^ 6 + C ((X + 1) ^ 6 - 1)) :=
  irreducible_power_add_constant ((X + 1) ^ 6 - 1 : R[X])
    (by simp [coeff_X_add_one_pow]) (by norm_num [coeff_X_add_one_pow, coeff_one])
    6 (by decide)

/-- Restriction to the `X0` coordinate axis in six variables. -/
def x0Axis : MvPolynomial (Fin 6) R →+* R[X] :=
  MvPolynomial.eval₂Hom C ![X, 0, 0, 0, 0, 0]

end SexticSpecializations

end ResidueCalculus
end

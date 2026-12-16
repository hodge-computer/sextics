import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Polynomial.Nilpotent
import Mathlib.Algebra.Polynomial.Module.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Testing regularity of a coefficient

A coefficient in a local algebra with nilpotent maximal ideal cannot have
a nonzero simple pole if the whole class is regular. Only finite polynomial
identities are used. Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Pole

open Polynomial
noncomputable section

variable {K C T : Type*} [Field K] [CommRing C] [Algebra K C] [CommRing T]

/-- Extend an arbitrary coefficient functional to polynomials in the parameter u. -/
def project (ℓ : C →ₗ[K] K) (p : C[X]) : K[X] :=
  PolynomialModule.equivPolynomialSelf (PolynomialModule.map K ℓ
    ((PolynomialModule.equivPolynomial (R := K)).symm p))

@[simp] theorem coeff_project (ℓ : C →ₗ[K] K) (p : C[X]) (n : ℕ) :
    (project ℓ p).coeff n = ℓ (p.coeff n) := rfl

theorem project_mul (ℓ : C →ₗ[K] K) (p : C[X]) (q : K[X]) :
    project ℓ (q.map (algebraMap K C) * p) = q * project ℓ p := by
  ext n
  simp only [coeff_project, coeff_mul, map_sum, coeff_map, ← Algebra.smul_def,
    map_smul, smul_eq_mul]

/-- A polynomial over C divides a power of its scalar reduction. -/
theorem clear_nilpotents (e : C →ₐ[K] K) (he : ∀ c, e c = 0 → IsNilpotent c) (p : C[X]) :
    ∃ n : ℕ, p ∣ (p.map e.toRingHom ^ n).map (algebraMap K C) := by
  let q := (p.map e.toRingHom).map (algebraMap K C)
  have hn : IsNilpotent (q - p) := by
    rw [Polynomial.isNilpotent_iff]
    intro k
    apply he
    simp [q, AlgHom.commutes]
  obtain ⟨n, hn⟩ := hn
  refine ⟨n, ?_⟩
  have h := sub_dvd_pow_sub_pow q (q-p) n
  rw [sub_sub_cancel, hn, sub_zero] at h
  rw [Polynomial.map_pow]
  exact h

/-- Clear the denominator of a regular element using a scalar polynomial
with nonzero value at zero, even in a nonreduced algebra. -/
theorem clear_regular (e : C →ₐ[K] K) (he : ∀ c, e c = 0 → IsNilpotent c)
    (i : C[X] →+* T) {z : T} {a b : C[X]} (hb : e (b.coeff 0) ≠ 0)
    (hz : z * i b = i a) :
    ∃ (q : K[X]) (P : C[X]), q.coeff 0 ≠ 0 ∧ z * i (q.map (algebraMap K C)) = i P := by
  obtain ⟨n, r, hr⟩ := clear_nilpotents e he b
  refine ⟨b.map e.toRingHom ^ n, a * r, ?_, ?_⟩
  · change constantCoeff (b.map e.toRingHom ^ n) ≠ 0
    rw [_root_.map_pow]
    apply pow_ne_zero
    change (b.map e.toRingHom).coeff 0 ≠ 0
    rwa [coeff_map]
  · rw [hr, _root_.map_mul, ← mul_assoc, hz, _root_.map_mul]

/-- In the coefficient of a regular class, an expression c/u forces c=0.
The input identity is denominator-cleared, allowing arbitrary other poles. -/
theorem no_simple_pole (i : C[X] →+* T) (hi : Function.Injective i) (ℓ : C →ₗ[K] K)
    {z : T} {P N : C[X]} {q G : K[X]}
    (hq : q.coeff 0 ≠ 0) (hG : G ≠ 0)
    (hr : z * i (q.map (algebraMap K C)) = i P)
    (hz : z * i (G.map (algebraMap K C)) = i N)
    {c : K} (hc : X * project ℓ N = Polynomial.C c * G) : c = 0 := by
  have eq : q.map (algebraMap K C) * N = G.map (algebraMap K C) * P := by
    apply hi
    rw [_root_.map_mul, _root_.map_mul, ← hr, ← hz]
    rw [mul_left_comm, mul_left_comm _ z, mul_comm (i (q.map (algebraMap K C)))]
  have h := congrArg (project ℓ) eq
  rw [project_mul, project_mul] at h
  have he : q * Polynomial.C c = X * project ℓ P := by
    apply mul_right_cancel₀ hG
    rw [mul_assoc, ← hc, mul_left_comm, h]
    ac_rfl
  have e := congrArg constantCoeff he
  rw [_root_.map_mul, _root_.map_mul] at e
  change q.coeff 0 * (Polynomial.C c).coeff 0 = (X : K[X]).coeff 0 * _ at e
  rw [coeff_C_zero, coeff_X_zero, zero_mul] at e
  exact (mul_eq_zero.mp e).resolve_left hq

/-- The prime of the generic point of the parameter line. -/
def generic (e : C →ₐ[K] K) : Ideal C[X] :=
  RingHom.ker (mapRingHom e.toRingHom)

/-- The closed point u = 0 on the same line. -/
def origin (e : C →ₐ[K] K) : Ideal C[X] :=
  RingHom.ker (e.toRingHom.comp constantCoeff)

instance generic_prime (e : C →ₐ[K] K) : (generic e).IsPrime :=
  RingHom.ker_isPrime (mapRingHom e.toRingHom)

instance origin_prime (e : C →ₐ[K] K) : (origin e).IsPrime :=
  RingHom.ker_isPrime (e.toRingHom.comp constantCoeff)

/-- The parameter polynomial ring injects into its localization at this
prime. This holds even though C need not be a domain. -/
theorem generic_injective (e : C →ₐ[K] K) (he : ∀ c, e c = 0 → IsNilpotent c) :
    Function.Injective (algebraMap C[X] (Localization.AtPrime (generic e))) := by
  apply IsLocalization.injective (M := (generic e).primeCompl)
  intro p hp
  have hp0 : p.map e.toRingHom ≠ 0 := (show p ∉ generic e from hp)
  obtain ⟨n, r, hr⟩ := clear_nilpotents e he p
  refine mem_nonZeroDivisors_iff_left.mpr ?_
  intro q hq
  ext i
  rw [coeff_zero]
  by_contra h
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one K h
  have hzero : project ℓ ((p.map e.toRingHom ^ n).map (algebraMap K C) * q) = 0 := by
    rw [hr, mul_right_comm, hq, zero_mul]
    ext j
    simp
  rw [project_mul] at hzero
  have h' := (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero n hp0)
  exact one_ne_zero (hℓ.symm.trans (by rw [← coeff_project, h', coeff_zero]))

section Chart
variable {P R S : Type*} [CommRing P] [Algebra K P] [CommRing R] [CommRing S]
    [Algebra P[X] R] [Algebra P[X] S] [Algebra R S] [IsScalarTower P[X] R S]
    (ε : P →ₐ[K] K) (e : C →ₐ[K] K) (π : P →ₐ[K] C) (hπ : ∀ x, e (π x) = ε x)
    [IsLocalization.AtPrime R (origin ε)] [IsLocalization.AtPrime S (generic ε)]

include hπ in
theorem away_from_generic :
    (generic ε).primeCompl ≤ (generic e).primeCompl.comap (mapRingHom π.toRingHom) := by
  intro p hp h
  apply hp
  change p.map ε.toRingHom = 0
  change (p.map π.toRingHom).map e.toRingHom = 0 at h
  rw [Polynomial.map_map] at h
  have eq : e.toRingHom.comp π.toRingHom = ε.toRingHom := RingHom.ext hπ
  rwa [eq] at h

/-- Reduce the coefficients modulo the ideal, after passing to the generic point. -/
def reduceAt (S : Type*) [CommRing S] [Algebra P[X] S]
    [IsLocalization.AtPrime S (generic ε)] (hπ : ∀ x, e (π x) = ε x) :
    S →+* Localization.AtPrime (generic e) :=
  IsLocalization.map _ (mapRingHom π.toRingHom) (away_from_generic ε e π hπ)

@[simp] theorem reduceAt_apply (p : P[X]) :
    reduceAt ε e π S hπ (algebraMap P[X] S p) =
      algebraMap C[X] (Localization.AtPrime (generic e)) (p.map π.toRingHom) :=
  IsLocalization.map_eq _ _

include hπ in
/-- An element coming from the local ring at the origin has a denominator
whose constant term remains nonzero in the residue field. -/
theorem from_origin (r : R) :
    let i := algebraMap C[X] (Localization.AtPrime (generic e))
    let z := reduceAt ε e π S hπ (algebraMap R S r)
    ∃ a b : C[X], e (b.coeff 0) ≠ 0 ∧ z * i b = i a := by
  obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.surj (origin ε).primeCompl r
  refine ⟨a.map π.toRingHom, b.val.map π.toRingHom, ?_, ?_⟩
  · rw [coeff_map]
    change e (π (b.val.coeff 0)) ≠ 0
    rw [hπ]
    exact b.property
  · have h' := congrArg ((reduceAt ε e π S hπ).comp (algebraMap R S)) h
    simpa only [RingHom.comp_apply, _root_.map_mul, ← IsScalarTower.algebraMap_apply,
      reduceAt_apply] using h'

include hπ in
/-- No coefficient may have a nonzero simple pole. The fraction G⁻¹N
represents the reduced class and c/u is one of its scalar coordinates. -/
theorem obstruct (he : ∀ c, e c = 0 → IsNilpotent c) (ℓ : C →ₗ[K] K)
    (z : Localization.AtPrime (generic e))
    (hreg : z ∈ ((reduceAt ε e π S hπ).comp (algebraMap R S)).range)
    {N : C[X]} {G : K[X]} (hG : G ≠ 0)
    (hz : z * algebraMap C[X] (Localization.AtPrime (generic e)) (G.map (algebraMap K C)) =
      algebraMap C[X] (Localization.AtPrime (generic e)) N)
    {c : K} (hc : X * project ℓ N = Polynomial.C c * G) : c = 0 := by
  obtain ⟨r, rfl⟩ := RingHom.mem_range.mp hreg
  obtain ⟨_, _, hb, hr⟩ := from_origin (S := S) ε e π hπ r
  obtain ⟨_, _, hq, h⟩ := clear_regular e he _ hb hr
  exact no_simple_pole _ (generic_injective e he) ℓ hq hG h hz hc

end Chart
end
end DoubleOctic.Pole

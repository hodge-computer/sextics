import HodgeComputer.Constructions.DoubleOctic.Parameters
import HodgeComputer.Constructions.DoubleOctic.LocalCalculus
import HodgeComputer.Constructions.DoubleOctic.Lattice
import Mathlib.RingTheory.Localization.Submodule

/-!
# The local part of the trace obstruction

A square polynomial scalar, a matrix over the localization at the
generic point of the u-line and five derivations suffice. Reduction of
the ordered trace has a representative regular at u = 0, even though
the matrix can have arbitrarily high poles there. Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Chart

open Polynomial DoubleOctic.Pole DoubleOctic.Parameters DoubleOctic.LocalCalculus DoubleOctic.Trace DoubleOctic.Lattice
noncomputable section

universe u
variable {K P S : Type u} [Field K] [CommRing P] [Algebra K P] [CommRing S]
  {C : Type*} [CommRing C] [Algebra K C]

theorem away (ε : P →ₐ[K] K) : (origin ε).primeCompl ≤ (generic ε).primeCompl := by
  intro p hp hz
  apply hp
  change p.map ε.toRingHom = 0 at hz
  change ε.toRingHom (p.coeff 0) = 0
  rw [← coeff_map, hz, coeff_zero]

/-- Working in the coefficient quotient, regularity means representability
by a quotient with unit constant term after reduction to the residue field. -/
def Regular (e : C →ₐ[K] K) (z : Localization.AtPrime (generic e)) : Prop :=
  let i := algebraMap C[X] (Localization.AtPrime (generic e))
  ∃ a b : C[X], e (b.coeff 0) ≠ 0 ∧ z * i b = i a

/-- The logarithmic and spatial derivatives on the generic localization. -/
def lift (ε : P →ₐ[K] K) (S : Type u) [CommRing S] [Algebra P[X] S]
    [IsLocalization.AtPrime S (generic ε)] (d : Fin 5 → Derivation ℤ P[X] P[X]) :
    Fin 5 → Derivation ℤ S S :=
  fun j => extend (generic ε).primeCompl S (d j)

variable (ε : P →ₐ[K] K) (e : C →ₐ[K] K) (π : P →ₐ[K] C)
  (hπ : ∀ p, e (π p) = ε p) [Algebra P[X] S] [IsLocalization.AtPrime S (generic ε)]
  {n : Type} [Fintype n] [DecidableEq n]

private theorem regular_aux (R : Type u) [CommRing R] [Algebra P[X] R]
    [IsLocalization.AtPrime R (origin ε)] [IsNoetherianRing R] [IsLocalRing R]
    (hpars : ∃ s : List R, RingTheory.Sequence.IsWeaklyRegular R s ∧
      Ideal.ofList s = IsLocalRing.maximalIdeal R)
    (d : Fin 5 → Derivation ℤ P[X] P[X]) (f : P[X])
    (hf : ∀ j, (d j f).map π.toRingHom = 0) (h4 : d 4 f = 0)
    (B : Matrix n n S) (hB : B * B = algebraMap P[X] S f • (1 : Matrix n n S)) :
    Regular e (reduceAt ε e π S hπ (value (lift ε S d) B)) := by
  let M := (origin ε).primeCompl
  let N := (generic ε).primeCompl
  let := IsLocalization.localizationAlgebraOfSubmonoidLe R S M N (away ε)
  let := IsLocalization.localization_isScalarTower_of_submonoid_le R S M N (away ε)
  let := IsLocalization.isLocalization_of_submonoid_le R S M N (away ε)
  let := IsLocalization.AtPrime.isLocalRing S (generic ε)
  obtain ⟨s, hs, hm⟩ := hpars
  have hD (j : Fin 5) (a : R) : lift ε S d j (algebraMap R S a) ∈ (algebraMap R S).range :=
    ⟨extend M R (d j) a, (tower M N (d j) a).symm⟩
  have he (j : Fin 5) :
      lift ε S d j (algebraMap R S (algebraMap P[X] R f)) = algebraMap P[X] S (d j f) := by
    rw [← IsScalarTower.algebraMap_apply]
    exact extend_map N S (d j) f
  have hx := trace_regular (N.map (algebraMap P[X] R)) (lift ε S d)
    (reduceAt ε e π S hπ) hD (algebraMap P[X] R f)
    (fun j => by rw [he, reduceAt_apply, hf, map_zero])
    (by rw [he, h4, map_zero]) s hs hm B
    (by rw [← IsScalarTower.algebraMap_apply]; exact hB)
  obtain ⟨r, hr⟩ := RingHom.mem_range.mp hx
  rw [← hr]
  exact from_origin (S := S) ε e π hπ r

/-- Regularity in the polynomial case, with no hypotheses on local resolutions.
The index type σ is the set of spatial coordinates. -/
theorem regular {σ : Type} [Fintype σ] [Algebra (Polynomial (MvPolynomial σ K)) S]
    [IsLocalization.AtPrime S (generic (zeroEval K σ))]
    (π : MvPolynomial σ K →ₐ[K] C) (hπ : ∀ p, e (π p) = zeroEval K σ p)
    (d : Fin 5 → Derivation ℤ (Polynomial (MvPolynomial σ K)) (Polynomial (MvPolynomial σ K)))
    (f : Polynomial (MvPolynomial σ K))
    (hf : ∀ j, (d j f).map π.toRingHom = 0) (h4 : d 4 f = 0)
    (B : Matrix n n S) (hB : B * B = algebraMap (Polynomial (MvPolynomial σ K)) S f •
      (1 : Matrix n n S)) :
    Regular e (reduceAt (zeroEval K σ) e π S hπ (value (lift (zeroEval K σ) S d) B)) := by
  let R := Localization.AtPrime (origin (zeroEval K σ))
  apply regular_aux (zeroEval K σ) e π hπ R _ d f hf h4 B hB
  exact parameters (K := K) (σ := σ) R

end
end DoubleOctic.Chart

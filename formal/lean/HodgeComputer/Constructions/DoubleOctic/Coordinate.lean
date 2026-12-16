import HodgeComputer.Constructions.DoubleOctic.Chart
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Scalar coordinates on the generic parameter line

We only need a K-linear functional on the coefficient ring. To avoid
any choice of a basis after localization, its value is specified by
a cleared denominator identity. Prepared with OpenAI Codex.
-/

namespace DoubleOctic.Coordinate

open Polynomial DoubleOctic.Pole DoubleOctic.Chart
noncomputable section

variable {K C T : Type*} [Field K] [CommRing C] [Algebra K C] [CommRing T]
  (e : C →ₐ[K] K) (E : Type*) [Field E] [Algebra K[X] E] [IsFractionRing K[X] E]

theorem away_scalar :
    nonZeroDivisors K[X] ≤ (generic e).primeCompl.comap (mapRingHom (algebraMap K C)) := by
  intro p hp h
  apply mem_nonZeroDivisors_iff_ne_zero.mp hp
  change (p.map (algebraMap K C)).map e.toRingHom = 0 at h
  have he : e.toRingHom.comp (algebraMap K C) = RingHom.id K :=
    RingHom.ext e.commutes
  rwa [Polynomial.map_map, he, Polynomial.map_id] at h

/-- The scalar field on the parameter line sits in the generic localization
of the coefficient ring, prior to or after reduction. -/
def scalar (S : Type*) [CommRing S] [Algebra C[X] S] [IsLocalization.AtPrime S (generic e)] :
    E →+* S :=
  IsLocalization.map S (mapRingHom (algebraMap K C)) (away_scalar e)

@[simp]
theorem scalar_poly (S : Type*) [CommRing S] [Algebra C[X] S]
    [IsLocalization.AtPrime S (generic e)] (p : K[X]) :
    scalar e E S (algebraMap K[X] E p) = algebraMap C[X] S (p.map (algebraMap K C)) :=
  IsLocalization.map_eq _ _

theorem reduce_scalar {P : Type*} [CommRing P] [Algebra K P]
    (ε : P →ₐ[K] K) (π : P →ₐ[K] C) (S : Type*) [CommRing S] [Algebra P[X] S]
    [IsLocalization.AtPrime S (generic ε)] (hπ : ∀ p, e (π p) = ε p) (x : E) :
    reduceAt ε e π S hπ (scalar ε E S x) =
      scalar e E (Localization.AtPrime (generic e)) x := by
  suffices h : (reduceAt ε e π S hπ).comp (scalar ε E S) = scalar e E _ from
    DFunLike.congr_fun h x
  apply IsLocalization.ringHom_ext (nonZeroDivisors K[X])
  apply RingHom.ext
  intro p
  simp only [RingHom.comp_apply, scalar_poly, reduceAt_apply, Polynomial.map_map,
    show π.toRingHom.comp (algebraMap K P) = algebraMap K C from RingHom.ext π.commutes]

variable {E}

/-- z is an element of the localized coefficient algebra, with
scalar coordinate a for the chosen K-linear functional. -/
def Has (i : C[X] →+* T) (ℓ : C →ₗ[K] K) (z : T) (a : E) : Prop :=
  ∃ (G : K[X]) (N : C[X]), G ≠ 0 ∧
    z * i (G.map (algebraMap K C)) = i N ∧
    algebraMap K[X] E (project ℓ N) = a * algebraMap K[X] E G

variable {i : C[X] →+* T} {ℓ : C →ₗ[K] K} {z w : T} {a b : E}

omit [IsFractionRing K[X] E] in
theorem Has.zero : Has i ℓ 0 (0 : E) := by
  refine ⟨1, 0, one_ne_zero, by rw [zero_mul, map_zero], ?_⟩
  have hp : project ℓ 0 = 0 := by ext; simp
  rw [hp, map_zero, zero_mul]

omit [IsFractionRing K[X] E] in
theorem Has.add (hz : Has i ℓ z a) (hw : Has i ℓ w b) : Has i ℓ (z + w) (a + b) := by
  obtain ⟨G, N, hG, hn, hp⟩ := hz
  obtain ⟨F, M, hF, hm, hq⟩ := hw
  let j := algebraMap K C
  refine ⟨G*F, F.map j * N + G.map j * M, mul_ne_zero hG hF, ?_, ?_⟩
  · rw [Polynomial.map_mul, _root_.map_mul, add_mul, ← mul_assoc, hn, mul_left_comm w, hm,
      map_add, _root_.map_mul, _root_.map_mul, mul_comm (i N)]
  · have he (A B : C[X]) : project ℓ (A + B) = project ℓ A + project ℓ B := by
      ext; simp
    rw [he, project_mul, project_mul, map_add, _root_.map_mul, _root_.map_mul, hp, hq,
      _root_.map_mul, add_mul]
    rw [mul_left_comm _ a, mul_comm (algebraMap K[X] E F) (algebraMap K[X] E G),
      mul_left_comm _ b]

/-- Multiplication of a coefficient by an arbitrary rational function of u. -/
theorem scalar_has (x : E) (c : C) :
    let S := Localization.AtPrime (generic e)
    let k := algebraMap C[X] S
    Has k ℓ (scalar e E S x * k (Polynomial.C c)) (x * algebraMap K[X] E (Polynomial.C (ℓ c))) := by
  obtain ⟨⟨P, G⟩, h⟩ := IsLocalization.surj (nonZeroDivisors K[X]) x
  change x * algebraMap K[X] E G.val = algebraMap K[X] E P at h
  refine ⟨G.val, P.map (algebraMap K C) * Polynomial.C c,
    mem_nonZeroDivisors_iff_ne_zero.mp G.property, ?_, ?_⟩
  · rw [mul_right_comm, ← scalar_poly e E, ← _root_.map_mul, h, scalar_poly, _root_.map_mul]
  · have hp : project ℓ (Polynomial.C c) = Polynomial.C (ℓ c) := by
      ext n
      by_cases hn : n = 0 <;> simp [coeff_C, hn]
    rw [project_mul, hp, _root_.map_mul, mul_right_comm x, h]

/-- One coordinate cannot be a nonzero scalar times 1/u. -/
theorem obstruct_coordinate (he : ∀ c, e c = 0 → IsNilpotent c)
    (z : Localization.AtPrime (generic e)) (hr : Regular e z)
    (ha : Has (algebraMap C[X] (Localization.AtPrime (generic e))) ℓ z a)
    {c : K} (hc : algebraMap K[X] E X * a = algebraMap K[X] E (Polynomial.C c)) :
    c = 0 := by
  obtain ⟨p, q, hq, hp⟩ := hr
  obtain ⟨_, _, hs, h⟩ := clear_regular e he _ hq hp
  obtain ⟨G, N, hG, hz, hN⟩ := ha
  refine no_simple_pole _ (generic_injective e he) ℓ hs hG h hz ?_
  apply IsFractionRing.injective K[X] E
  rw [_root_.map_mul, _root_.map_mul, hN, ← mul_assoc, hc]

end
end DoubleOctic.Coordinate

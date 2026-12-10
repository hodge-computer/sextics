import HodgeComputer.Constructions.EllipticCompanions.ProductSplitting
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
Six-variable radial-scaling monomial chart for separated two-block ternary
sextics, parameterized by an arbitrary coordinate permutation `σ : Equiv (Fin 6) (Fin 6)`.

In the canonical coordinate ordering `(X₀, X₁, X₂, X₃, X₄, X₅)` mapped to
`(t x, t a, t, t λ r, t λ z, t λ)` with chart coordinates
`(0, 1, 2, 3, 4, 5) = (x, a, r, z, λ, t)`, this module proves injectivity of
the monomial substitution `θ σ`, lifts the four-variable base field `F` and
its derivations, constructs the six inverse-Jacobian physical derivations
`physicalD σ`, and establishes the directional derivative and divergence
transport identities (`physicalVector_directional` and `physicalVector_divergence`).

Extracted from the accepted `crossed-ternary-asymmetric` construction of
`1337isnot1337` and the `split-ternary-q2` adaptation of `fqlx` (both prepared
with OpenAI Codex assistance).
-/

noncomputable section

namespace EllipticCompanions.ProductChart

open MvPolynomial ResidueCalculus
open EllipticCompanions.ProductSplitting (Base F baseD baseD_polynomial)
open scoped BigOperators

abbrev Poly := MvPolynomial (Fin 6) ℂ
abbrev M := FractionRing Poly

local instance : Algebra ℤ M := Ring.toIntAlgebra _
local instance : Algebra ℤ F := Ring.toIntAlgebra _

/-- Canonical exponent map sending `(X₀, X₁, X₂, X₃, X₄, X₅)` to
`(t x, t a, t, t λ r, t λ z, t λ)` in chart coordinates `(x, a, r, z, λ, t)`. -/
def canonicalExponentMap : (Fin 6 →₀ ℕ) →+ (Fin 6 →₀ ℕ) where
  toFun s := Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) +
    Finsupp.single 2 (s 3) + Finsupp.single 3 (s 4) + Finsupp.single 4 (s 3 + s 4 + s 5) +
    Finsupp.single 5 (s 0 + s 1 + s 2 + s 3 + s 4 + s 5)
  map_zero' := by ext j; fin_cases j <;> simp
  map_add' s u := by ext j; fin_cases j <;> simp <;> omega

lemma canonicalExponentMap_injective : Function.Injective canonicalExponentMap := by
  intro s u h
  have h0 := congrArg (fun v : Fin 6 →₀ ℕ => v 0) h
  have h1 := congrArg (fun v : Fin 6 →₀ ℕ => v 1) h
  have h2 := congrArg (fun v : Fin 6 →₀ ℕ => v 2) h
  have h3 := congrArg (fun v : Fin 6 →₀ ℕ => v 3) h
  have h4 := congrArg (fun v : Fin 6 →₀ ℕ => v 4) h
  have h5 := congrArg (fun v : Fin 6 →₀ ℕ => v 5) h
  simp [canonicalExponentMap] at h0 h1 h2 h3 h4 h5
  have hs2 : s 2 = u 2 := by omega
  have hs5 : s 5 = u 5 := by omega
  ext j
  fin_cases j
  · exact h0
  · exact h1
  · exact hs2
  · exact h2
  · exact h3
  · exact hs5

def canonicalMonomialMap : Poly →+* Poly :=
  AddMonoidAlgebra.mapDomainRingHom ℂ canonicalExponentMap

lemma canonicalMonomialMap_injective : Function.Injective canonicalMonomialMap :=
  AddMonoidAlgebra.mapDomain_injective canonicalExponentMap_injective

lemma canonicalMonomialMap_C (c : ℂ) : canonicalMonomialMap (C c) = C c := by
  simp [canonicalMonomialMap, MvPolynomial.C, MvPolynomial.monomial, canonicalExponentMap]

lemma canonicalMonomialMap_X (i : Fin 6) : canonicalMonomialMap (X i) =
    ![X 5 * X 0, X 5 * X 1, X 5, X 5 * X 4 * X 2, X 5 * X 4 * X 3, X 5 * X 4] i := by
  change AddMonoidAlgebra.mapDomain canonicalExponentMap
    (AddMonoidAlgebra.single (Finsupp.single i 1) (1 : ℂ)) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  fin_cases i <;>
    simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', MvPolynomial.X,
      MvPolynomial.monomial, AddMonoidAlgebra.lsingle_apply, AddMonoidAlgebra.single_mul_single,
      one_mul]
  all_goals congr 1
  all_goals ext j
  all_goals fin_cases j <;> simp [canonicalExponentMap]

def coordinate (i : Fin 6) : M := algebraMap Poly M (X i)

def chartD (i : Fin 6) : Derivation ℤ M M :=
  extendRingDerivation (integerPartial (R := ℂ) i)

lemma chartD_polynomial (i : Fin 6) (P : Poly) :
    chartD i (algebraMap Poly M P) = algebraMap Poly M (integerPartial i P) :=
  extendRingDerivation_apply _ _

lemma chartD_C (i : Fin 6) (c : ℂ) : chartD i (algebraMap Poly M (C c)) = 0 := by
  rw [chartD_polynomial, integerPartial_C, map_zero]

lemma chartD_coordinate (i j : Fin 6) : chartD i (coordinate j) = if j = i then 1 else 0 := by
  rw [coordinate, chartD_polynomial]
  by_cases h : j = i
  · subst j; simp
  · rw [integerPartial_X_of_ne _ _ h, map_zero, ite_eq_right h]

lemma coordinate_ne_zero (i : Fin 6) : coordinate i ≠ 0 := by
  simpa only [coordinate, map_zero] using
    (IsFractionRing.injective Poly M).ne (MvPolynomial.X_ne_zero (R := ℂ) i)

def baseIndex : Fin 4 → Fin 6 := ![0, 1, 2, 3]

lemma baseIndex_injective : Function.Injective baseIndex := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all [baseIndex]

lemma baseIndex_ne_lambda (i : Fin 4) : baseIndex i ≠ (4 : Fin 6) := by
  fin_cases i <;> simp [baseIndex]

lemma baseIndex_ne_radial (i : Fin 4) : baseIndex i ≠ (5 : Fin 6) := by
  fin_cases i <;> simp [baseIndex]

def baseRingMap : Base →+* M :=
  (algebraMap Poly M).comp (MvPolynomial.rename baseIndex).toRingHom

lemma baseRingMap_injective : Function.Injective baseRingMap :=
  (IsFractionRing.injective Poly M).comp
    (MvPolynomial.rename_injective baseIndex baseIndex_injective)

def baseValue : F →+* M := IsFractionRing.lift baseRingMap_injective

lemma baseValue_polynomial (P : Base) :
    baseValue (algebraMap Base F P) = baseRingMap P :=
  IsFractionRing.lift_algebraMap baseRingMap_injective P

lemma baseRingMap_C (c : ℂ) : baseRingMap (C c) = algebraMap Poly M (C c) := by
  simp [baseRingMap]

lemma baseRingMap_X (i : Fin 4) : baseRingMap (X i) = coordinate (baseIndex i) := by
  simp [baseRingMap, coordinate]

lemma chartD_baseValue (i : Fin 4) (f : F) :
    chartD (baseIndex i) (baseValue f) = baseValue (baseD i f) := by
  apply derivation_intertwines_quotient_fraction (RingHom.id Base)
    Function.surjective_id baseValue (baseD i) (chartD (baseIndex i))
  · intro c
    simp only [RingHom.id_apply, baseValue_polynomial, baseD_polynomial,
      integerPartial_C, map_zero, baseRingMap_C, chartD_C]
  · intro j
    simp only [RingHom.id_apply, baseValue_polynomial, baseD_polynomial,
      integerPartial_apply, baseRingMap_X, chartD_coordinate]
    by_cases h : j = i
    · subst j; simp
    · have hne : baseIndex j ≠ baseIndex i := fun he => h (baseIndex_injective he)
      simp [h, hne]

lemma chartD_baseValue_zero (k : Fin 6) (hk : ∀ i : Fin 4, baseIndex i ≠ k) (f : F) :
    chartD k (baseValue f) = 0 := by
  have he := derivation_intertwines_quotient_fraction (RingHom.id Base)
    Function.surjective_id baseValue (0 : Derivation ℤ F F) (chartD k)
    (by
      intro c
      simp only [RingHom.id_apply, baseValue_polynomial, baseRingMap_C, chartD_C,
        FunLike.coe_zero, Pi.zero_apply, map_zero])
    (by
      intro i
      simp only [RingHom.id_apply, baseValue_polynomial, baseRingMap_X, chartD_coordinate,
        ite_eq_right (hk i), FunLike.coe_zero, Pi.zero_apply, map_zero]) f
  simpa only [FunLike.coe_zero, Pi.zero_apply, map_zero] using he

lemma chartD_lambda_base (f : F) : chartD 4 (baseValue f) = 0 :=
  chartD_baseValue_zero 4 baseIndex_ne_lambda f

lemma chartD_radial_base (f : F) : chartD 5 (baseValue f) = 0 :=
  chartD_baseValue_zero 5 baseIndex_ne_radial f

def canonicalCoefficients (i : Fin 6) : Fin 6 → M :=
  ![![1 / coordinate 5, 0, 0, 0, 0, 0],
    ![0, 1 / coordinate 5, 0, 0, 0, 0],
    ![-coordinate 0 / coordinate 5, -coordinate 1 / coordinate 5, 0, 0,
      -coordinate 4 / coordinate 5, 1],
    ![0, 0, 1 / (coordinate 5 * coordinate 4), 0, 0, 0],
    ![0, 0, 0, 1 / (coordinate 5 * coordinate 4), 0, 0],
    ![0, 0, -coordinate 2 / (coordinate 5 * coordinate 4),
      -coordinate 3 / (coordinate 5 * coordinate 4), 1 / coordinate 5, 0]] i

def canonicalPhysicalD (i : Fin 6) : Derivation ℤ M M :=
  derivationLinearCombination chartD (canonicalCoefficients i)

lemma canonicalPhysicalD_apply (i : Fin 6) (f : M) :
    canonicalPhysicalD i f = ∑ k, canonicalCoefficients i k * chartD k f :=
  derivationLinearCombination_apply _ _ _

lemma canonicalPhysicalD_C (i : Fin 6) (c : ℂ) :
    canonicalPhysicalD i (algebraMap Poly M (C c)) = 0 := by
  simp only [canonicalPhysicalD_apply, chartD_C, mul_zero, Finset.sum_const_zero]

lemma canonicalPhysicalD_coordinate (i k : Fin 6) :
    canonicalPhysicalD i (coordinate k) = canonicalCoefficients i k := by
  simp [canonicalPhysicalD_apply, chartD_coordinate, mul_ite]

def canonicalVector (w : Fin 4 → M) (wl : M) : Fin 6 → M :=
  ![coordinate 5 * w 0, coordinate 5 * w 1, 0,
    coordinate 5 * (coordinate 4 * w 2 + coordinate 2 * wl),
    coordinate 5 * (coordinate 4 * w 3 + coordinate 3 * wl),
    coordinate 5 * wl]

lemma canonicalVector_directional (w : Fin 4 → M) (wl f : M) :
    (∑ i, canonicalVector w wl i * canonicalPhysicalD i f) =
      (∑ i, w i * chartD (baseIndex i) f) + wl * chartD 4 f := by
  simp [canonicalVector, canonicalPhysicalD_apply, canonicalCoefficients, Fin.sum_univ_succ,
    baseIndex]
  field_simp [coordinate_ne_zero 4, coordinate_ne_zero 5]
  ring

lemma canonicalVector_divergence (w : Fin 4 → M) (wl : M) :
    (∑ i, canonicalPhysicalD i (canonicalVector w wl i)) =
      (∑ i, chartD (baseIndex i) (w i)) + chartD 4 wl + 2 * wl / coordinate 4 := by
  simp [canonicalVector, canonicalPhysicalD_apply, canonicalCoefficients, Fin.sum_univ_succ,
    baseIndex, Derivation.leibniz, smul_eq_mul, chartD_coordinate]
  field_simp [coordinate_ne_zero 4, coordinate_ne_zero 5]
  ring

section Permuted

variable (σ : Equiv (Fin 6) (Fin 6))

def monomialMap : Poly →+* Poly :=
  canonicalMonomialMap.comp (MvPolynomial.rename σ).toRingHom

lemma monomialMap_injective : Function.Injective (monomialMap σ) :=
  canonicalMonomialMap_injective.comp (MvPolynomial.rename_injective σ σ.injective)

lemma monomialMap_C (c : ℂ) : monomialMap σ (C c) = C c := by
  simp [monomialMap, canonicalMonomialMap_C]

lemma monomialMap_X (i : Fin 6) :
    monomialMap σ (X i) =
      ![X 5 * X 0, X 5 * X 1, X 5, X 5 * X 4 * X 2, X 5 * X 4 * X 3, X 5 * X 4] (σ i) := by
  simp [monomialMap, canonicalMonomialMap_X]

def θ : Poly →+* M := (algebraMap Poly M).comp (monomialMap σ)

lemma θ_injective : Function.Injective (θ σ) :=
  (IsFractionRing.injective Poly M).comp (monomialMap_injective σ)

lemma θ_C (c : ℂ) : θ σ (C c) = algebraMap Poly M (C c) := by
  rw [θ, RingHom.comp_apply, monomialMap_C]

lemma θ_X (i : Fin 6) :
    θ σ (X i) =
      ![coordinate 5 * coordinate 0, coordinate 5 * coordinate 1, coordinate 5,
        coordinate 5 * coordinate 4 * coordinate 2,
        coordinate 5 * coordinate 4 * coordinate 3,
        coordinate 5 * coordinate 4] (σ i) := by
  rw [θ, RingHom.comp_apply, monomialMap_X]
  generalize σ i = k
  fin_cases k <;> simp [coordinate]

def physicalCoefficients (i : Fin 6) : Fin 6 → M := canonicalCoefficients (σ i)

def physicalD (i : Fin 6) : Derivation ℤ M M := canonicalPhysicalD (σ i)

lemma physicalD_apply (i : Fin 6) (f : M) :
    physicalD σ i f = ∑ k, physicalCoefficients σ i k * chartD k f :=
  canonicalPhysicalD_apply (σ i) f

lemma physicalD_C (i : Fin 6) (c : ℂ) :
    physicalD σ i (algebraMap Poly M (C c)) = 0 :=
  canonicalPhysicalD_C (σ i) c

lemma physicalD_coordinate (i k : Fin 6) :
    physicalD σ i (coordinate k) = physicalCoefficients σ i k :=
  canonicalPhysicalD_coordinate (σ i) k

lemma physicalD_θ_X (i j : Fin 6) :
    physicalD σ i (θ σ (X j)) = if j = i then 1 else 0 := by
  rw [θ_X, physicalD]
  simp only [show (j = i) ↔ (σ j = σ i) from σ.apply_eq_iff_eq.symm]
  generalize σ i = a
  generalize σ j = b
  fin_cases a <;> fin_cases b <;>
    simp [Derivation.leibniz, smul_eq_mul, canonicalPhysicalD_coordinate, canonicalCoefficients,
      coordinate_ne_zero, div_eq_mul_inv] <;>
    field_simp [coordinate_ne_zero 4, coordinate_ne_zero 5] <;> ring

lemma physicalD_θ (i : Fin 6) (P : Poly) :
    physicalD σ i (θ σ P) = θ σ (pderiv i P) := by
  rw [derivation_polynomial_ringHom_chain (physicalD σ i) (θ σ)
    (fun c => by rw [θ_C]; exact physicalD_C σ i c) P]
  simp [physicalD_θ_X, mul_ite]

def physicalVector (w : Fin 4 → M) (wl : M) : Fin 6 → M :=
  fun i => canonicalVector w wl (σ i)

lemma physicalVector_directional (w : Fin 4 → M) (wl f : M) :
    (∑ i, physicalVector σ w wl i * physicalD σ i f) =
      (∑ i, w i * chartD (baseIndex i) f) + wl * chartD 4 f := by
  calc
    (∑ i, physicalVector σ w wl i * physicalD σ i f)
      = ∑ i, canonicalVector w wl (σ i) * canonicalPhysicalD (σ i) f := rfl
    _ = ∑ k, canonicalVector w wl k * canonicalPhysicalD k f :=
        Equiv.sum_comp σ (fun k => canonicalVector w wl k * canonicalPhysicalD k f)
    _ = (∑ i, w i * chartD (baseIndex i) f) + wl * chartD 4 f :=
        canonicalVector_directional w wl f

lemma physicalVector_divergence (w : Fin 4 → M) (wl : M) :
    (∑ i, physicalD σ i (physicalVector σ w wl i)) =
      (∑ i, chartD (baseIndex i) (w i)) + chartD 4 wl + 2 * wl / coordinate 4 := by
  calc
    (∑ i, physicalD σ i (physicalVector σ w wl i))
      = ∑ i, canonicalPhysicalD (σ i) (canonicalVector w wl (σ i)) := rfl
    _ = ∑ k, canonicalPhysicalD k (canonicalVector w wl k) :=
        Equiv.sum_comp σ (fun k => canonicalPhysicalD k (canonicalVector w wl k))
    _ = (∑ i, chartD (baseIndex i) (w i)) + chartD 4 wl + 2 * wl / coordinate 4 :=
        canonicalVector_divergence w wl

end Permuted

end EllipticCompanions.ProductChart

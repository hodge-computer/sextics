import HodgeComputer.Constructions.DoubleOctic.Fiber
import HodgeComputer.Constructions.DoubleOctic.Directions
import HodgeComputer.Constructions.ResidueCalculus.FiniteDifferentials

/-!
# The logarithmic derivative at infinity

The change u = 1/g gives the parameter derivation -u d/du. The two
maps into the generic local ring commute with the expected derivations.
Prepared with OpenAI Codex. Generalized to polynomial vector fields with Lean Beam.
-/

namespace DoubleOctic.Euler

open Polynomial DoubleOctic.LocalCalculus DoubleOctic.Fiber DoubleOctic.Coordinate DoubleOctic.Chart
  DoubleOctic.Pole DoubleOctic.Parameters DoubleOctic.Directions ResidueCalculus
noncomputable section

universe u
variable {K S : Type u} [Field K] [CommRing S]
  {E L : Type*} [Field E] [Algebra K[X] E] [IsFractionRing K[X] E] [CommRing L]

abbrev Poly (K : Type*) [CommRing K] := MvPolynomial (Fin 4) K

/-- The parameter direction in the u-coordinate. -/
def logD (R : Type*) [CommRing R] : Derivation ℤ R[X] R[X] :=
  (-X : R[X]) • timePolynomialDerivation

@[simp] theorem logD_apply {R : Type*} [CommRing R] (p : R[X]) :
    logD R p = -X * derivative p := rfl

/-- Its extension to K(u). -/
def logField (K E : Type*) [Field K] [Field E] [Algebra K[X] E] [IsFractionRing K[X] E] :
    Derivation ℤ E E :=
  extendRingDerivation (logD K)

@[simp] theorem logField_apply (p : K[X]) :
    logField K E (algebraMap K[X] E p) = algebraMap K[X] E (-X * derivative p) :=
  extendRingDerivation_apply (logD K) p

/-- A list of five derivations of the coefficient field, only the last active. -/
def lastOnly (d : Derivation ℤ L L) : Fin 5 → Derivation ℤ L L :=
  Fin.lastCases d (fun _ => 0)

@[simp] theorem lastOnly_last (d : Derivation ℤ L L) : lastOnly d (Fin.last 4) = d :=
  Fin.lastCases_last

@[simp] theorem lastOnly_spatial (d : Derivation ℤ L L) (i : Fin 4) :
    lastOnly d i.castSucc = 0 := Fin.lastCases_castSucc i

/-- Four spatial vector fields fixing the coefficient ring. The number
of ambient variables is independent of the length of the trace. -/
structure Fields (K σ : Type*) [CommRing K] where
  act : Fin 4 → Derivation ℤ (MvPolynomial σ K) (MvPolynomial σ K)
  constants : ∀ i c, act i (MvPolynomial.C c) = 0

namespace Fields

variable {σ : Type}

def standard (K : Type*) [CommRing K] : Fields K (Fin 4) :=
  ⟨partialD K, partialD_C⟩

/-- Spatial fields followed by a coefficient derivation. -/
def five (v : Fields L σ) (d : Derivation ℤ L L) :
    Fin 5 → Derivation ℤ (MvPolynomial σ L) (MvPolynomial σ L) :=
  Fin.lastCases (vertical d) v.act

@[simp] theorem five_last (v : Fields L σ) (d : Derivation ℤ L L) :
    v.five d (Fin.last 4) = vertical d := Fin.lastCases_last

@[simp] theorem five_spatial (v : Fields L σ) (d : Derivation ℤ L L) (i : Fin 4) :
    v.five d i.castSucc = v.act i := Fin.lastCases_castSucc i

/-- The coefficients of the vector fields agree under scalar extension. -/
def Compatible [Algebra K L] (v : Fields K σ) (w : Fields L σ) : Prop :=
  ∀ i s, w.act i (MvPolynomial.X s) = MvPolynomial.map (algebraMap K L) (v.act i (MvPolynomial.X s))

theorem standard_compatible [Algebra K L] :
    (standard K).Compatible (standard L) := by
  intro i s
  change partialD L i (MvPolynomial.X s) = MvPolynomial.map _ (partialD K i (MvPolynomial.X s))
  rw [partialD_X,partialD_X]
  split <;> simp

variable (v : Fields K σ)

/-- The five derivations of K[x][u] before localization. -/
def chart (v : Fields K σ) : Fin 5 → Derivation ℤ (MvPolynomial σ K)[X] (MvPolynomial σ K)[X] :=
  Fin.lastCases (logD (MvPolynomial σ K)) (fun i => coefficientPolynomialDerivation (v.act i))

@[simp] theorem chart_last : chart v (Fin.last 4) = logD (MvPolynomial σ K) := Fin.lastCases_last

@[simp] theorem chart_spatial (i : Fin 4) :
    chart v i.castSucc = coefficientPolynomialDerivation (v.act i) :=
  Fin.lastCases_castSucc i

@[simp] theorem chart_fixed (f : MvPolynomial σ K) : chart v 4 (C f) = 0 := by
  change chart v (Fin.last 4) (C f) = 0
  rw [chart_last]
  change -X * derivative (C f) = 0
  rw [derivative_C, mul_zero]

@[simp] theorem chart_space_apply (i : Fin 4) (p : MvPolynomial σ K) :
    chart v i.castSucc (C p) = C (v.act i p) := by
  rw [chart_spatial]
  exact coefficientPolynomialDerivation_C (v.act i) p

theorem chart_reduction {R : Type*} [CommRing R] [Algebra K R]
    (π : MvPolynomial σ K →ₐ[K] R) (f : MvPolynomial σ K) (hf : ∀ i, π (v.act i f) = 0)
    (j : Fin 5) : (chart v j (C f)).map π.toRingHom = 0 := by
  cases j using Fin.lastCases
  · simp
  · rename_i i
    rw [chart_space_apply, Polynomial.map_C]
    exact (congrArg Polynomial.C (hf i)).trans (map_zero _)

private theorem on_base (j : Fin 5) (p : K[X]) :
    chart v j (p.map (algebraMap K (MvPolynomial σ K))) =
      (lastOnly (logD K) j p).map (algebraMap K (MvPolynomial σ K)) := by
  cases j using Fin.lastCases
  · erw [chart_last, lastOnly_last, logD_apply, logD_apply]
    rw [derivative_map, Polynomial.map_mul, Polynomial.map_neg, Polynomial.map_X]
  · rename_i i
    erw [chart_spatial, lastOnly_spatial]
    apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro n
    change v.act i ((p.map (algebraMap K (MvPolynomial σ K))).coeff n) =
      ((0 : K[X]).map (algebraMap K (MvPolynomial σ K))).coeff n
    rw [coeff_map, MvPolynomial.algebraMap_eq, v.constants, Polynomial.map_zero, coeff_zero]

variable [Algebra (MvPolynomial σ K)[X] S] [IsLocalization.AtPrime S (generic (zeroEval K σ))]

/-- Actual derivations of the generic local ring. -/
def dirs (v : Fields K σ) (S : Type u) [CommRing S] [Algebra (MvPolynomial σ K)[X] S]
    [IsLocalization.AtPrime S (generic (zeroEval K σ))] : Fin 5 → Derivation ℤ S S :=
  DoubleOctic.Chart.lift (zeroEval K σ) S (chart v)

@[simp] theorem dirs_apply (j : Fin 5) (p : (MvPolynomial σ K)[X]) :
    dirs v S j (algebraMap (MvPolynomial σ K)[X] S p) = algebraMap (MvPolynomial σ K)[X] S (chart v j p) :=
  extend_map _ _ _ _

/-- Derivatives of rational coefficients have the same rule after embedding. -/
theorem on_scalar (j : Fin 5) (c : E) :
    dirs v S j (scalar (zeroEval K σ) E S c) =
      scalar (zeroEval K σ) E S (lastOnly (logField K E) j c) := by
  apply intertwine (nonZeroDivisors K[X])
  intro p
  have he : lastOnly (logField K E) j (algebraMap K[X] E p) =
      algebraMap K[X] E (lastOnly (logD K) j p) := by
    cases j using Fin.lastCases
    · erw [lastOnly_last, lastOnly_last, logField_apply, logD_apply]
    · erw [lastOnly_spatial, lastOnly_spatial]; simp
  rw [scalar_poly, dirs_apply, on_base, he, scalar_poly]

/-- Derivatives of ordinary polynomials on the chart. -/
theorem on_space (i : Fin 4) (p : MvPolynomial σ K) :
    dirs v S i.castSucc (spatial (MvPolynomial σ K) S p) = spatial (MvPolynomial σ K) S (v.act i p) := by
  rw [spatial, RingHom.comp_apply, dirs_apply, chart_space_apply, RingHom.comp_apply]

theorem fixed_space (p : MvPolynomial σ K) :
    dirs v S (Fin.last 4) (spatial (MvPolynomial σ K) S p) = 0 := by
  simp [spatial, dirs_apply]

end Fields

/-- The original chart for the four ordinary partial derivatives. -/
def chart (K : Type*) [Field K] := (Fields.standard K).chart

@[simp] theorem chart_last : chart K (Fin.last 4) = logD (Poly K) :=
  (Fields.standard K).chart_last

@[simp] theorem chart_spatial (i : Fin 4) :
    chart K i.castSucc = coefficientPolynomialDerivation (partialD K i) :=
  (Fields.standard K).chart_spatial i

@[simp] theorem chart_fixed (f : Poly K) : chart K 4 (C f) = 0 :=
  (Fields.standard K).chart_fixed f

@[simp] theorem chart_space_apply (i : Fin 4) (p : Poly K) :
    chart K i.castSucc (C p) = C (partialD K i p) :=
  (Fields.standard K).chart_space_apply i p

theorem chart_reduction {R : Type*} [CommRing R] [Algebra K R]
    (π : Poly K →ₐ[K] R) (f : Poly K) (hf : ∀ i, π (partialD K i f) = 0)
    (j : Fin 5) : (chart K j (C f)).map π.toRingHom = 0 :=
  (Fields.standard K).chart_reduction π f hf j

variable [Algebra (Poly K)[X] S] [IsLocalization.AtPrime S (generic (zeroEval K (Fin 4)))]

def dirs (K S : Type u) [Field K] [CommRing S] [Algebra (Poly K)[X] S]
    [IsLocalization.AtPrime S (generic (zeroEval K (Fin 4)))] : Fin 5 → Derivation ℤ S S :=
  (Fields.standard K).dirs S

@[simp] theorem dirs_apply (j : Fin 5) (p : (Poly K)[X]) :
    dirs K S j (algebraMap (Poly K)[X] S p) = algebraMap (Poly K)[X] S (chart K j p) :=
  (Fields.standard K).dirs_apply j p

theorem on_scalar (j : Fin 5) (c : E) :
    dirs K S j (scalar (zeroEval K (Fin 4)) E S c) =
      scalar (zeroEval K (Fin 4)) E S (lastOnly (logField K E) j c) :=
  (Fields.standard K).on_scalar j c

theorem on_space (i : Fin 4) (p : Poly K) :
    dirs K S i.castSucc (spatial (Poly K) S p) = spatial (Poly K) S (partialD K i p) :=
  (Fields.standard K).on_space i p

theorem fixed_space (p : Poly K) :
    dirs K S (Fin.last 4) (spatial (Poly K) S p) = 0 :=
  (Fields.standard K).fixed_space p

end
end DoubleOctic.Euler

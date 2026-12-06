import Proposal.GeometricSurfaceBindings
import Proposal.IncidenceBasepointCharts

/-! Affine equations and shifted weight-one coordinates for the incidence
curve. These ring presentations also compute its finite pencil fibers. -/
set_option autoImplicit false
noncomputable section
open MvPolynomial CycleQ2IncidenceNormalForm CycleQ2IncidenceEquations
  CycleQ2IncidenceUniversalChart CycleQ2IncidenceImageLine CycleQ2IncidenceGenericPointSemantics
  CycleQ2GeometricIncidenceProj
open CycleQ2IncidenceMonomials CycleQ2IncidenceBasepointOpen
namespace CycleQ2IncidenceGenericPointSemantics
variable {S : Type*} [CommRing S]
def pointMatrix (y : ParameterIndex → S) : Fin 3 → Fin 3 → StandardIndex 14 → S :=
  fun i j q => y (Sum.inr (Sum.inr ((i,j),q)))
end CycleQ2IncidenceGenericPointSemantics

variable {S : Type} [CommRing S] [Algebra ℂ S]

namespace CycleQ2IncidenceImageLine
theorem pointMap_familyMatrix (y : ParameterIndex → S) :
    familyMatrix.map (MvPolynomial.map (pointMap y))=
      incidenceMatrix (57:S) (pointMatrix y) := by
  rw [familyMatrix]
  change (MvPolynomial.map (pointMap y)).mapMatrix
    (incidenceMatrix 57 rawMatrixCoefficient)=_
  rw [map_incidenceMatrix]
  simp only [map_ofNat,pointMap,rawMatrixCoefficient,AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe,aeval_X]
  rfl
end CycleQ2IncidenceImageLine

namespace CycleQ2GeometricIncidenceProj

def pointMatrixPolynomial (y : ParameterIndex → S) (i j : Fin 3) :
    MvPolynomial (Fin 5) S :=
  incidenceMatrix (57 : S) (pointMatrix y) i j

theorem pointMatrixPolynomial_eq (y : ParameterIndex → S) (i j : Fin 3) :
    pointMatrixPolynomial y i j =
      map (pointMap y) (CycleQ2IncidenceBasepointOpen.familyMatrix i j) :=
  (congrArg (fun M => M i j) (pointMap_familyMatrix y)).symm

end CycleQ2GeometricIncidenceProj

namespace CycleQ2RelativeConstantSection

/-- The section coefficients are fixed complex numbers, while the
original incidence point is allowed to vary over its coefficient ring. -/
def relativeSectionPolynomial (y : ParameterIndex → S)
    (t : Fin 3 → ℂ) (i : Fin 3) : MvPolynomial (Fin 5) S :=
  ∑ j, C (algebraMap ℂ S (t j)) * pointMatrixPolynomial y i j

end CycleQ2RelativeConstantSection

namespace CycleQ2IncidenceDehomogenizedChart

@[simp] theorem weight_castSucc (i : Fin 4) : geometricWeight i.castSucc = 1 := by
  fin_cases i <;> rfl

@[simp] theorem weight_last : geometricWeight (Fin.last 4) = 2 := rfl

abbrev ChartPolynomial (S : Type) [CommRing S] :=
  MvPolynomial (Option (Fin 3)) S

def chartIdeal (v : Fin 2 → ChartPolynomial S) : Ideal (ChartPolynomial S) :=
  Ideal.span (Set.range v)

abbrev ChartRing (v : Fin 2 → ChartPolynomial S) :=
  ChartPolynomial S ⧸ chartIdeal v

/-- The weight-one coordinates after setting Xi = 1. -/
def linearCoordinate (i : Fin 4) : Fin 4 → ChartPolynomial S :=
  Fin.insertNth i 1 (fun j : Fin 3 => X (some j))

@[simp] theorem linearCoordinate_self (i : Fin 4) : linearCoordinate (S := S) i i = 1 := by
  simp [linearCoordinate]

@[simp] theorem linearCoordinate_succAbove (i : Fin 4) (j : Fin 3) :
    linearCoordinate (S := S) i (i.succAbove j) = X (some j) := by
  simp [linearCoordinate]

/-- The fourth affine variable is the genuine normal equation z = f₂/Xi². -/
def dehomogenize (i : Fin 4) : MvPolynomial (Fin 5) S →ₐ[S] ChartPolynomial S :=
  aeval (Fin.lastCases (X none - linearCoordinate i 2 ^ 2) (linearCoordinate i))

@[simp] theorem dehomogenize_castSucc (i j : Fin 4) :
    dehomogenize (S := S) i (X j.castSucc) = linearCoordinate i j := by
  simp [dehomogenize]

@[simp] theorem dehomogenize_last (i : Fin 4) :
    dehomogenize (S := S) i (X (Fin.last 4)) = X none - linearCoordinate i 2 ^ 2 := by
  simp only [dehomogenize, aeval_X, Fin.lastCases_last]

@[simp] theorem dehomogenize_self (i : Fin 4) : dehomogenize (S := S) i (X i.castSucc) = 1 := by
  simp

@[simp] theorem dehomogenize_succAbove (i : Fin 4) (j : Fin 3) :
    dehomogenize (S := S) i (X (i.succAbove j).castSucc) = X (some j) := by
  simp

@[simp] theorem dehomogenize_normal (i : Fin 4) :
    dehomogenize (S := S) i (X (Fin.last 4) + X (2 : Fin 4).castSucc ^ 2) = X none := by
  rw [map_add, map_pow, dehomogenize_last, dehomogenize_castSucc, sub_add_cancel]

def dehomogenizedEquations (y : ParameterIndex → S) (i : Fin 4) : Fin 2 → ChartPolynomial S :=
  ![dehomogenize i (pointEquationF y), dehomogenize i (pointEquationH y)]

abbrev DehomogenizedRing (y : ParameterIndex → S) (i : Fin 4) :=
  ChartRing (dehomogenizedEquations y i)

def dehomogenizedMap (y : ParameterIndex → S) (i : Fin 4) :
    ChartPolynomial S →+* DehomogenizedRing y i :=
  Ideal.Quotient.mk (chartIdeal (dehomogenizedEquations y i))

theorem dehomogenizedMap_equation (y : ParameterIndex → S) (i : Fin 4) (j : Fin 2) :
    dehomogenizedMap y i (dehomogenizedEquations y i j) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)

theorem weighted_homogeneous_eval_scale {T : Type*} [CommRing T] (f : S →+* T)
    (x : Fin 5 → T) (c : T) (p : MvPolynomial (Fin 5) S) (n : ℕ)
    (hp : p.IsWeightedHomogeneous geometricWeight n) :
    eval₂Hom f (fun j => c ^ geometricWeight j * x j) p = c ^ n * eval₂Hom f x p := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q hp hq ihp ihq => simp only [map_add, ihp, ihq, mul_add]
  | monomial d a hd =>
      have hdegree : (∑ j ∈ d.support, geometricWeight j * d j) = n := by
        simpa [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Nat.mul_comm] using hd
      simp only [eval₂Hom_monomial, Finsupp.prod, mul_pow, ← pow_mul,
        Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegree]
      ring

end CycleQ2IncidenceDehomogenizedChart

namespace CycleQ2RelativeCurveChart
open CycleQ2IncidenceDehomogenizedChart CycleQ2RelativeConstantSection
variable (y : ParameterIndex → S) (t : Fin 3 → ℂ) (i : Fin 4)

def affineSectionEquation (j : Fin 3) : DehomogenizedRing y i :=
  dehomogenizedMap y i (dehomogenize i (relativeSectionPolynomial y t j))

def affineSectionIdeal : Ideal (DehomogenizedRing y i) :=
  Ideal.span (Set.range (affineSectionEquation y t i))

abbrev AffineCurveChart := DehomogenizedRing y i ⧸ affineSectionIdeal y t i

end CycleQ2RelativeCurveChart


namespace CycleQ2IncidenceChartDerivatives
open CycleQ2IncidenceDehomogenizedChart
/-- The original geometric coordinate corresponding to an affine
variable before the triangular change of the normal coordinate. -/
def chartIndex (i : Fin 4) : Option (Fin 3) → Fin 5
  | none => Fin.last 4
  | some a => (i.succAbove a).castSucc

theorem chartIndex_injective (i : Fin 4) : Function.Injective (chartIndex i) := by
  fin_cases i <;> decide

theorem chartIndex_ne_self (i : Fin 4) (a : Option (Fin 3)) :
    chartIndex i a ≠ i.castSucc := by
  cases a with
  | none => fin_cases i <;> decide
  | some a => fin_cases i <;> fin_cases a <;> decide

theorem exists_chartIndex_of_ne (i : Fin 4) (j : Fin 5) (hj : j ≠ i.castSucc) :
    ∃ a : Option (Fin 3), chartIndex i a = j := by
  fin_cases i <;> fin_cases j
  all_goals first | exact (hj rfl).elim | decide

/-- The coefficient of the normal derivative in the triangular change. -/
def shiftDerivative (i : Fin 4) : Option (Fin 3) → ChartPolynomial S
  | none => 0
  | some a => pderiv (some a) (linearCoordinate i 2 ^ 2)

theorem pderiv_dehomogenize_X (i : Fin 4) (a : Option (Fin 3)) (j : Fin 5) :
    pderiv a (dehomogenize (S := S) i (X j)) =
      dehomogenize i (pderiv (chartIndex i a) (X j)) -
        shiftDerivative i a * dehomogenize i (pderiv (Fin.last 4) (X j)) := by
  have hnone (b : Fin 4) : pderiv none (linearCoordinate (S := S) i b) = 0 := by
    refine Fin.succAboveCases i ?_ (fun c => ?_) b <;> simp
  refine Fin.lastCases ?_ (fun j => ?_) j
  · rw [dehomogenize_last]
    cases a with
    | none => simp [Pi.single_apply, chartIndex, shiftDerivative, pderiv_pow, hnone]
    | some a =>
      have hne : (4 : Fin 5) ≠ (i.succAbove a).castSucc :=
        (Fin.ne_of_lt (i.succAbove a).castSucc_lt_last).symm
      simp [Pi.single_apply, chartIndex, shiftDerivative, hne]
  · rw [dehomogenize_castSucc]
    refine Fin.succAboveCases i ?_ (fun b => ?_) j
    · cases a with
      | none =>
        have hne : i.castSucc ≠ (4 : Fin 5) := Fin.ne_of_lt i.castSucc_lt_last
        simp [Pi.single_apply, chartIndex, shiftDerivative, hne]
      | some a =>
        have hne : i.castSucc ≠ (i.succAbove a).castSucc := by
          exact fun h => Fin.succAbove_ne i a (Fin.castSucc_inj.mp h).symm
        have hlast : i.castSucc ≠ (4 : Fin 5) := Fin.ne_of_lt i.castSucc_lt_last
        simp [Pi.single_apply, chartIndex, shiftDerivative, hne, hlast]
    · cases a with
      | none =>
        have hne : (i.succAbove b).castSucc ≠ (4 : Fin 5) :=
          Fin.ne_of_lt (i.succAbove b).castSucc_lt_last
        simp [Pi.single_apply, chartIndex, shiftDerivative, hne]
      | some a =>
        have hne : (i.succAbove b).castSucc ≠ (4 : Fin 5) :=
          Fin.ne_of_lt (i.succAbove b).castSucc_lt_last
        simp [Pi.single_apply, chartIndex, shiftDerivative, hne]

/-- The polynomial chain rule includes the actual shift by X2^2. -/
theorem pderiv_dehomogenize (i : Fin 4) (a : Option (Fin 3))
    (p : MvPolynomial (Fin 5) S) :
    pderiv a (dehomogenize i p) =
      dehomogenize i (pderiv (chartIndex i a) p) -
        shiftDerivative i a * dehomogenize i (pderiv (Fin.last 4) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [dehomogenize, pderiv_C]
  | add p r hp hr =>
    simp only [map_add, hp, hr]
    ring
  | mul_X p j hp =>
    simp only [map_mul, pderiv_mul, map_add, map_sub, hp, pderiv_dehomogenize_X]
    ring

theorem pderiv_dehomogenize_none (i : Fin 4) (p : MvPolynomial (Fin 5) S) :
    pderiv none (dehomogenize i p) = dehomogenize i (pderiv (Fin.last 4) p) := by
  simpa only [chartIndex, shiftDerivative, zero_mul, sub_zero] using
    pderiv_dehomogenize i none p

/-- The inverse triangular operation recovers each retained cone column. -/
theorem dehomogenize_pderiv_chartIndex (i : Fin 4) (a : Option (Fin 3))
    (p : MvPolynomial (Fin 5) S) :
    dehomogenize i (pderiv (chartIndex i a) p) =
      pderiv a (dehomogenize i p) +
        shiftDerivative i a * pderiv none (dehomogenize i p) := by
  have h := pderiv_dehomogenize i a p
  rw [← pderiv_dehomogenize_none i p] at h
  exact (eq_sub_iff_add_eq.mp h).symm

end CycleQ2IncidenceChartDerivatives


namespace CycleQ2IncidenceChartSeedFiber
open CycleQ2IncidenceDehomogenizedChart
@[simp] theorem map_linearCoordinate {R T : Type} [CommRing R] [CommRing T]
    (f : R →+* T) (i j : Fin 4) :
    MvPolynomial.map f (linearCoordinate (S := R) i j) =
      linearCoordinate (S := T) i j := by
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
  · simp [linearCoordinate]
  · simp [linearCoordinate]

/-- Coefficient maps commute with the exact shifted coordinate
substitution, including X4 ↦ X none - linearCoordinate i 2 ^ 2. -/
theorem map_dehomogenize {R T : Type} [CommRing R] [CommRing T]
    (f : R →+* T) (i : Fin 4) (p : MvPolynomial (Fin 5) R) :
    MvPolynomial.map f (dehomogenize (S := R) i p) =
      dehomogenize (S := T) i (MvPolynomial.map f p) := by
  have h :
      (MvPolynomial.map f).comp (dehomogenize (S := R) i).toRingHom =
        (dehomogenize (S := T) i).toRingHom.comp (MvPolynomial.map f) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [dehomogenize]
    · intro j
      induction j using Fin.lastCases with
      | last =>
        change MvPolynomial.map f (dehomogenize (S := R) i (X (Fin.last 4))) =
          dehomogenize (S := T) i (MvPolynomial.map f (X (Fin.last 4)))
        have hx {A : Type} [CommRing A] :
            dehomogenize (S := A) i (X (Fin.last 4)) = X none - linearCoordinate i 2 ^ 2 := by
          rw [dehomogenize, aeval_X, Fin.lastCases_last]
        rw [MvPolynomial.map_X f (Fin.last 4), hx (A := R), hx (A := T)]
        let g : ChartPolynomial R →+* ChartPolynomial T := MvPolynomial.map f
        exact (g.map_sub _ _).trans (congrArg₂ (· - ·) (MvPolynomial.map_X f none)
          ((g.map_pow _ 2).trans (congrArg (· ^ 2) (map_linearCoordinate f i 2))))
      | cast j =>
        change MvPolynomial.map f (dehomogenize (S := R) i (X j.castSucc)) =
          dehomogenize (S := T) i (MvPolynomial.map f (X j.castSucc))
        have hx {A : Type} [CommRing A] :
            dehomogenize (S := A) i (X j.castSucc) = linearCoordinate i j := by
          rw [dehomogenize, aeval_X, Fin.lastCases_castSucc]
        rw [MvPolynomial.map_X f j.castSucc, hx (A := R), hx (A := T), map_linearCoordinate]
  exact RingHom.congr_fun h p

end CycleQ2IncidenceChartSeedFiber

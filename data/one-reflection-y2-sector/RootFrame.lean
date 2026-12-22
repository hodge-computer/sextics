import Proposal.Sheet
import Proposal.PlaneLift
import HodgeComputer.Constructions.ResidueCalculus.FiniteDifferentials
import Mathlib.FieldTheory.SplittingField.Construction

/-!
The frame over a finite extension of the rational function field.
Both choices of the quadratic root belong to the same field and the
four derivations used in the calculation are independent of that choice.
-/

noncomputable section
namespace Reflection408
open MvPolynomial ResidueCalculus ReflectionLift

private abbrev F₀ := FractionRing Poly

private def quadratic : Polynomial F₀ :=
  Polynomial.X^2 + Polynomial.C (algebraMap Poly F₀ g)

def K := quadratic.SplittingField

instance : Field K := inferInstanceAs (Field quadratic.SplittingField)
instance : CharZero K := inferInstanceAs (CharZero quadratic.SplittingField)

private instance : Algebra F₀ K := inferInstanceAs (Algebra F₀ quadratic.SplittingField)
private instance : FiniteDimensional F₀ K :=
  inferInstanceAs (FiniteDimensional F₀ quadratic.SplittingField)

def φ : Poly →+* K := (algebraMap F₀ K).comp (algebraMap Poly F₀)

theorem inj : Function.Injective φ :=
  (algebraMap F₀ K).injective.comp (IsFractionRing.injective Poly F₀)

private theorem root_exists : ∃ r : K, r^2 = -φ g := by
  have split : (Polynomial.X^2 + Polynomial.C (φ g)).Splits := by
    have hs : ((Polynomial.X^2 + Polynomial.C (algebraMap Poly F₀ g)).map
        (algebraMap F₀ K)).Splits := Polynomial.SplittingField.splits quadratic
    rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C] at hs
    exact hs
  obtain ⟨r, hr⟩ := split.exists_eval_eq_zero (by
    rw [Polynomial.degree_eq_natDegree (Polynomial.monic_X_pow_add_C _ (by decide)).ne_zero, Polynomial.natDegree_X_pow_add_C]
    decide)
  exact ⟨r, eq_neg_of_add_eq_zero_left (by simpa using hr)⟩

def R : K := Classical.choose root_exists

theorem root_eq : R^2 = -φ g := Classical.choose_spec root_exists

theorem root_ne : R ≠ 0 := by
  intro h
  have hφ : φ g = 0 := by simpa [h] using root_eq.symm
  have hg : g = 0 := inj (hφ.trans (map_zero φ).symm)
  have := base_g
  rw [hg, map_zero] at this
  norm_num at this

theorem x_ne (i : Fin 6) : φ (X i) ≠ 0 :=
  fun h => X_ne_zero i (inj (h.trans (map_zero φ).symm))

private def δ (i : Fin 6) : Derivation ℤ K K :=
  extendFiniteDerivation (K := F₀) (L := K)
    (extendRingDerivation (P := Poly) ((pderiv i).restrictScalars ℤ))

private theorem δ_map (i : Fin 6) (f : Poly) : δ i (φ f) = φ (pderiv i f) := by
  rw [δ, φ, RingHom.comp_apply, extendFiniteDerivation_apply, extendRingDerivation_apply]
  rfl

def E : Derivation ℤ K K := φ (X 0) • δ 0 + φ (X 5) • δ 5
def Y : Derivation ℤ K K := δ 1
def P : Derivation ℤ K K := (φ (X 3)/3) • δ 3 + (2*φ (X 4)/3) • δ 4
def Q : Derivation ℤ K K :=
  (φ (X 2)/2) • δ 2 + (φ (X 3)/3) • δ 3 + (φ (X 4)/6) • δ 4

theorem E_map (f : Poly) :
    E (φ f) = φ (X 0)*φ (pderiv 0 f) + φ (X 5)*φ (pderiv 5 f) := by
  simp [E, δ_map]

theorem Y_map (f : Poly) : Y (φ f) = φ (pderiv 1 f) := δ_map 1 f

theorem P_map (f : Poly) :
    P (φ f) = φ (X 3)/3*φ (pderiv 3 f) + 2*φ (X 4)/3*φ (pderiv 4 f) := by
  simp [P, δ_map]

theorem Q_map (f : Poly) :
    Q (φ f) = φ (X 2)/2*φ (pderiv 2 f) + φ (X 3)/3*φ (pderiv 3 f) +
      φ (X 4)/6*φ (pderiv 4 f) := by
  simp [Q, δ_map]

private theorem root_jet {F : Type*} [Field F] [CharZero F] (x t r : F)
    (hr : r ≠ 0) (h : r^2 = -(x^6+t^6)) (D : Derivation ℤ F F) (c : F)
    (hx : D x = c*x) (ht : D t = c*t) : D r = 3*c*r := by
  have d := congrArg D h
  simp only [map_neg, map_add, Derivation.leibniz_pow, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat, hx, ht] at d
  apply mul_left_cancel₀ (mul_ne_zero (show (2:F) ≠ 0 by norm_num) hr)
  linear_combination d - 6*c*h

private theorem makeFrame (r : K) (hr : r ≠ 0) (h : r^2 = -φ g) :
    Frame E Y P Q (φ (X 0)) (φ (X 1)) (φ (X 2)) (φ (X 3)) (φ (X 4)) (φ (X 5)) r := by
  rw [g, map_add, map_pow, map_pow] at h
  have jet := root_jet _ _ _ hr h
  have er : E r = 3*r := by
    simpa using jet E 1 (by simp [E_map, pderiv_X]) (by simp [E_map, pderiv_X])
  have yr : Y r = 0 := by
    simpa using jet Y 0 (by simp [Y_map, pderiv_X]) (by simp [Y_map, pderiv_X])
  have pr : P r = 0 := by
    simpa using jet P 0 (by simp [P_map, pderiv_X]) (by simp [P_map, pderiv_X])
  have qr : Q r = 0 := by
    simpa using jet Q 0 (by simp [Q_map, pderiv_X]) (by simp [Q_map, pderiv_X])
  refine ⟨h, hr, x_ne 2, x_ne 3, x_ne 4, ?_, ?_, ?_, ?_⟩
  · simp [E_map, pderiv_X, er]
  · simp [Y_map, pderiv_X, yr]
  · simp [P_map, pderiv_X, pr]
  · simp [Q_map, pderiv_X, qr]

theorem posFrame :
    Frame E Y P Q (φ (X 0)) (φ (X 1)) (φ (X 2)) (φ (X 3)) (φ (X 4)) (φ (X 5)) R :=
  makeFrame R root_ne root_eq

theorem negFrame :
    Frame E Y P Q (φ (X 0)) (φ (X 1)) (φ (X 2)) (φ (X 3)) (φ (X 4)) (φ (X 5)) (-R) :=
  makeFrame (-R) (neg_ne_zero.mpr root_ne) (by rw [neg_sq, root_eq])

end Reflection408

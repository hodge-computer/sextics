import Proposal.PowerInitial
import Proposal.PowerCartier

/-!
# Excluding exactness along the surface

The two Taylor variables are the last two coordinates of the chart.
The whole sextic is constant along them. Its diagonal specialization gives
the Cartier identity, while the marked determinant at the origin starts
the recurrence.
-/

namespace Power.Contact.Directions
open Power.Hasse Power.Place Power.Sample Power.Eight
open DoubleOctic.Directions DoubleOctic.Homotopy MvPolynomial
noncomputable section

attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] series_char
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

abbrev Series := PowerSeries (PowerSeries (ZMod 7))

def liftConstant : ZMod 7 →+* Series :=
  PowerSeries.C.comp PowerSeries.C

variable (w : Directions) (L : Type) [Field L] [CharZero L]
  [Algebra (MvPolynomial Axis ℚ) L] [IsFractionRing (MvPolynomial Axis ℚ) L]

def special : localAt Axis L →+* Series :=
  two ((w.chart L).small (.inr 0)) ((w.chart L).small (.inr 1)) (π Axis L)

abbrev d₁ : Derivation ℤ Series Series := outer (PowerSeries (ZMod 7))
abbrev d₂ : Derivation ℤ Series Series := onCoeffs (outer (ZMod 7))

theorem special_d₁ (x : localAt Axis L) :
    w.special L (w.verticalD L 0 x) = d₁ (w.special L x) :=
  two_outer _ _ _ rfl

theorem special_d₂ (x : localAt Axis L) :
    w.special L (w.verticalD L 1 x) = d₂ (w.special L x) :=
  two_inner _ _ _ ((w.chart L).commute _ _) rfl

theorem expand :
    MvPolynomial.map (w.special L) (w.initial L) =
      determinant (w.special L ∘ w.sectionAt L) d₁ d₂ :=
  transport _ _ _ _ _ _ (w.special_d₁ L) (w.special_d₂ L)

def fieldPoint : Params L := (localAt Axis L).subtype ∘ w.sectionAt L

theorem ground :
    MvPolynomial.map (localAt Axis L).subtype (w.initial L) =
      determinant (w.fieldPoint L) (w.axisD L 0) (w.axisD L 1) :=
  transport _ _ _ _ _ _ (fun _ => rfl) (fun _ => rfl)

omit [CharZero L] in
theorem quad_nonzero : w.fieldPoint L 29 ≠ 0 := by
  intro h
  have hz : w.sectionAt L 29 = 0 := Subtype.ext h
  have hv := w.at_zero L 29
  rw [hz, map_zero] at hv
  exact (show (0 : ZMod 7) ≠ (center 29 : ZMod 7) by decide +kernel) hv

theorem special_constant (g : Ambient (localAt Axis L))
    (hg : ∀ i : Fin 2, vertical (w.axisD L i) (MvPolynomial.map (localAt Axis L).subtype g) = 0) :
    MvPolynomial.map (w.special L) g =
      MvPolynomial.map liftConstant (MvPolynomial.map (π Axis L) g) := by
  ext a : 1
  rw [coeff_map, coeff_map, coeff_map]
  have hd (i : Fin 2) : w.axisD L i (g.coeff a).val = 0 := by
    change w.axisD L i ((localAt Axis L).subtype (g.coeff a)) = 0
    rw [← coeff_map, vertical_coeff, hg, AddMonoidAlgebra.coeff_zero]
    rfl
  exact two_const ((w.chart L).small (.inr 0)) ((w.chart L).small (.inr 1))
    (π Axis L) (x := g.coeff a) (hd 0) (hd 1)

theorem diagonal (hf : ∀ i : Fin 2, vertical (w.axisD L i) (polynomial (w.fieldPoint L)) = 0) :
    MvPolynomial.map (w.special L) (polynomial (w.sectionAt L)) =
      ∑ i : Fin 6, C (Cartier.diagonal Series i) * X i ^ 6 := by
  have ht : π Axis L ∘ w.sectionAt L = value := funext (w.at_zero L)
  rw [w.special_constant L _ (by
    intro i
    rw [map_polynomial]
    exact hf i), map_polynomial, ht, polynomial_value, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, map_X, map_C]
  congr 2
  fin_cases i <;> simp [Cartier.diagonal, map_ofNat]

theorem cartier_at (hf : ∀ i : Fin 2, vertical (w.axisD L i) (polynomial (w.fieldPoint L)) = 0) :
    let U := (MvPolynomial.map (w.special L) (w.initial L)).coeff Cartier.mark
    d₁^[6] (d₂^[6] U) = -U^7 := by
  dsimp only
  rw [w.expand L]
  apply Cartier.cartier d₁ d₂ (commute_onCoeffs _) outer_nil onCoeffs_nil
    (presentation (w.special L ∘ w.sectionAt L))
  rw [equation, ← map_polynomial]
  exact w.diagonal L hf

theorem obstruction (hf : ∀ i : Fin 2,
    vertical (w.axisD L i) (polynomial (w.fieldPoint L)) = 0)
    (h0 : (jacobian Y V W).det.coeff Cartier.mark ≠ 0)
    (u : localAt Axis L)
    (hu : w.special L u = (MvPolynomial.map (w.special L) (w.initial L)).coeff Cartier.mark)
    (a b : L) : u.val ≠ w.axisD L 0 a + w.axisD L 1 b := by
  refine obstruct ((w.chart L).commute (.inr 0) (.inr 1)) ((w.chart L).small _)
    ((w.chart L).small _) (π Axis L) ((w.chart L).big _) ((w.chart L).big _)
    (bounded Axis L) π_div _ (w.cartier_at L hf) ?_ u hu a b
  rw [coeff_map, special, at_origin, ← coeff_map, w.initial_eq L]
  exact h0

end
end Power.Contact.Directions

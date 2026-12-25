import Proposal.PfChartPrimitive
import Proposal.PfCartCut

/-!
# The integral current and its Taylor expansion

All matrix entries and both coefficient derivations preserve the smaller
local ring. Thus passage to the generic point and Taylor expansion are
both base changes on a single integral current.
Prepared with OpenAI Codex assistance.
-/

set_option autoImplicit false

namespace PfaffianCurrent.Separation.Presentation

open Power.Place Power.Hasse MvPolynomial DoubleOctic.Directions
noncomputable section

attribute [local instance 2000] Ring.toIntAlgebra
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

variable {R S : Type} [CommRing R] [CommRing S]

def density (w : Input R) (t : R) (d e : Derivation ℤ R R) : Poly R :=
  theta (Power.Eight.eight d e) (Y w t) (padj (Y w t)) (q w) (Q w)

private theorem cochange (φ : R →+* S) (d : Derivation ℤ R R) (d' : Derivation ℤ S S)
    (hd : ∀ x, φ (d x) = d' (φ x)) (p : Poly R) :
    MvPolynomial.map φ (DoubleOctic.Directions.vertical d p) =
      DoubleOctic.Directions.vertical d' (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [hd]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [Derivation.leibniz, hp]

theorem map_density (φ : R →+* S) (w : Input R) (t : R) (d e : Derivation ℤ R R)
    (d' e' : Derivation ℤ S S)
    (hd : ∀ x, φ (d x) = d' (φ x)) (he : ∀ x, φ (e x) = e' (φ x)) :
    MvPolynomial.map φ (density w t d e) = density (φ ∘ w) (φ t) d' e' := by
  have h (i : Fin 8) (p : Poly R) :
      MvPolynomial.map φ (Power.Eight.eight d e i p) =
        Power.Eight.eight d' e' i (MvPolynomial.map φ p) := by
    cases i using Fin.lastCases with
    | last => simpa only [Power.Eight.eight_second] using cochange φ e e' he p
    | cast i =>
      cases i using Fin.lastCases with
      | last => simpa only [Power.Eight.eight_first] using cochange φ d d' hd p
      | cast i =>
        rw [Power.Eight.eight_spatial, Power.Eight.eight_spatial]
        exact pderiv_map.symm
  unfold density
  rw [map_theta _ _ _ _ _ _ _ h, map_padj, map_Y, map_q, map_Q]

variable (L : Type) [Field L] [CharZero L] [Algebra (MvPolynomial Parameters ℚ) L]
  [IsFractionRing (MvPolynomial Parameters ℚ) L]

def integral : Poly (localAt Parameters L) :=
  density (entry L) (invC L) (vertical L 0) (vertical L 1)

theorem integral_val :
    MvPolynomial.map (localAt Parameters L).subtype (integral L) = signal L := by
  rw [integral, map_density _ _ _ _ _ _ _ (vertical_val L 0) (vertical_val L 1)]
  rfl

def seriesAt : Input Series := expansion (chart L) ∘ entry L

def seriesInv : Series := expansion (chart L) (invC L)

def seriesSignal : Poly Series := density (seriesAt L) (seriesInv L) d₁ d₂

theorem integral_series :
    MvPolynomial.map (expansion (chart L)) (integral L) = seriesSignal L := by
  exact map_density _ _ _ _ _ _ _
    (fun x => first (chart L) (vertical_val L 0 x))
    (fun x => second (chart L) (vertical_val L 1 x))

theorem seriesInv_eq : seriesAt L 0 * seriesInv L = 1 := by
  simp only [seriesAt, seriesInv, Function.comp_apply, ← map_mul, invC_eq, map_one]

theorem series_output (j : Fin 40) :
    output (seriesAt L) j =
      PowerSeries.C (PowerSeries.C (output (fun a => (center a : ZMod 7)) j)) := by
  have hc : π Parameters L ∘ entry L = fun a => (center a : ZMod 7) := funext (at_zero L)
  rw [seriesAt, ← map_output, ← hc, ← map_output]
  exact two_const _ _ _ (vertical_fixed L 0 j) (vertical_fixed L 1 j)

def diagonalData : Fin 40 → ZMod 7 :=
  ![1,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,2,0,0,2,
    -3,0,0,0,0,0,0,0,0,0,0,0,0,-6,0,0,0,0,0,0]

theorem diagonal_output :
    ∀ j : Fin 40, output (fun a => (center a : ZMod 7)) j = diagonalData j := by
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem diagonal_eval :
    family diagonalData = ∑ i, C (Pivot.diagonal (ZMod 7) i) * X i ^ 6 := by
  simp [family, atForty, atCubic, atMixed, atForm, pairs, z, triples, diagonalData,
    Pivot.diagonal, Fin.sum_univ_succ, map_ofNat]
  ring

theorem series_polynomial :
    family (output (seriesAt L)) = ∑ i, C (Pivot.diagonal Series i) * X i ^ 6 := by
  let φ : ZMod 7 →+* Series := PowerSeries.C.comp PowerSeries.C
  have he : output (seriesAt L) = φ ∘ diagonalData := by
    funext j
    rw [series_output, diagonal_output]
    rfl
  have hφ (i : Fin 6) : φ (Pivot.diagonal (ZMod 7) i) = Pivot.diagonal Series i := by
    fin_cases i <;> simp [Pivot.diagonal, map_ofNat]
  rw [he, ← map_family, diagonal_eval]
  simp only [map_sum, map_mul, map_C, map_pow, map_X, hφ]

theorem series_presentation :
    pf (Y (seriesAt L) (seriesInv L)) + q (seriesAt L) * Q (seriesAt L) =
      ∑ i, C (Pivot.diagonal Series i) * X i ^ 6 := by
  rw [family_eq _ _ (seriesInv_eq L), series_polynomial]

end
end PfaffianCurrent.Separation.Presentation

import Proposal.PfChartClosing
import Proposal.PfCartSchur

/-!
# From a comparison on the Schur chart to the generic relation

The comparison only concerns the coefficient at the shifted target,
up to any nonzero scalar of the residue field. The nonvanishing test
only concerns its value at the centre.
Prepared with OpenAI Codex assistance.
-/

set_option autoImplicit false

namespace PfaffianCurrent.Separation.Presentation

open Power.Place Power.Hasse MvPolynomial DoubleOctic.Homotopy
noncomputable section

attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] series_char
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

variable {R S : Type} [CommRing R] [CommRing S]

theorem map_entries (φ : R →+* S) (w : Input R) (t : R) (i : Fin 8) :
    MvPolynomial.map φ (Pivot.entries w t i) = Pivot.entries (φ ∘ w) (φ t) i := by
  have hy (j k : Fin 6) :
      MvPolynomial.map φ (Y w t j k) = Y (φ ∘ w) (φ t) j k :=
    congrArg (fun M => M j k) (map_Y φ w t)
  fin_cases i <;> simp [Pivot.entries, Pivot.schur, Pivot.pivot, Pivot.minor, hy, map_q, map_Q]

theorem map_eight (φ : R →+* S) (d e : Derivation ℤ R R)
    (d' e' : Derivation ℤ S S)
    (hd : ∀ x, φ (d x) = d' (φ x)) (he : ∀ x, φ (e x) = e' (φ x))
    (p : Poly R) (i : Fin 8) :
    MvPolynomial.map φ (Power.Eight.eight d e i p) =
      Power.Eight.eight d' e' i (MvPolynomial.map φ p) := by
  cases i using Fin.lastCases with
  | last =>
    rw [Power.Eight.eight_second, Power.Eight.eight_second]
    ext a
    rw [coeff_map, Power.Extract.vertical_coeff, Power.Extract.vertical_coeff, he, coeff_map]
  | cast i =>
    cases i using Fin.lastCases with
    | last =>
      rw [Power.Eight.eight_first, Power.Eight.eight_first]
      ext a
      rw [coeff_map, Power.Extract.vertical_coeff, Power.Extract.vertical_coeff, hd, coeff_map]
    | cast i =>
      rw [Power.Eight.eight_spatial, Power.Eight.eight_spatial]
      exact pderiv_map.symm

def lift : ZMod 7 →+* Series := PowerSeries.C.comp PowerSeries.C

def atCentre : Series →+* ZMod 7 := PowerSeries.constantCoeff.comp PowerSeries.constantCoeff

theorem origin_lift (a : ZMod 7) : atCentre (lift a) = a := by simp [atCentre, lift]

theorem recur_scale (a : ZMod 7) (x : Series) (h : d₁^[6] (d₂^[6] x) = x^7) :
    Recurs (lift a * x) := by
  apply positive
  let g := (Power.Closed.iter d₁ 6).comp (Power.Closed.iter d₂ 6)
  have hg (z : Series) : g z = d₁^[6] (d₂^[6] z) := by
    rw [AddMonoidHom.comp_apply, Power.Closed.iter_apply, Power.Closed.iter_apply]
  have ha : lift a = (a.val : Series) := by
    rw [← map_natCast lift, ZMod.natCast_zmod_val]
  have ha' : lift a ^ 7 = lift a := by rw [← map_pow, ZMod.pow_card]
  rw [mul_pow, ha', ← hg, ha, ← nsmul_eq_mul, map_nsmul, hg, h, nsmul_eq_mul]

variable (L : Type) [Field L] [CharZero L] [Algebra (MvPolynomial Parameters ℚ) L]
  [IsFractionRing (MvPolynomial Parameters ℚ) L]

def localJac : Poly (localAt Parameters L) :=
  (jac (Power.Eight.eight (vertical L 0) (vertical L 1))
    (Pivot.entries (entry L) (invC L))).det

def seriesJac : Poly Series :=
  (jac (Power.Eight.eight d₁ d₂) (Pivot.entries (seriesAt L) (seriesInv L))).det

theorem localJac_series :
    MvPolynomial.map (expansion (chart L)) (localJac L) = seriesJac L := by
  rw [localJac, seriesJac, RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  exact (map_eight (expansion (chart L)) (vertical L 0) (vertical L 1) d₁ d₂
    (fun x => first (chart L) (vertical_val L 0 x))
    (fun x => second (chart L) (vertical_val L 1 x))
    (Pivot.entries (entry L) (invC L) i) j).trans
    (congrArg (Power.Eight.eight d₁ d₂ j) (map_entries _ _ _ _))

theorem reduce_coeff (U : Poly (localAt Parameters L)) (a : Normal.Exponent) :
    atCentre ((MvPolynomial.map (expansion (chart L)) U).coeff a) =
      π Parameters L (U.coeff a) := by
  rw [coeff_map]
  simpa only [atCentre, RingHom.comp_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply] using origin (chart L) (U.coeff a)

theorem jac_cartier (hJ : Pivot.pivot Series ^ 24 ∣ seriesJac L) :
    d₁^[6] (d₂^[6] ((seriesJac L).coeff Pivot.target)) = ((seriesJac L).coeff Pivot.target)^7 := by
  apply Pivot.cartier d₁ d₂ (commute_onCoeffs _) outer_nil onCoeffs_nil
    (Pivot.entries (seriesAt L) (seriesInv L)) _ (Pivot.entries_odd _ _) hJ
  rw [Pivot.entries_form _ _ (seriesInv_eq L), series_polynomial]

variable (K : Type) [Field K] [CharZero K] [Algebra (MvPolynomial (Fin 40) ℚ) K]
  [IsFractionRing (MvPolynomial (Fin 40) ℚ) K]

theorem of_comparison (hJ : Pivot.pivot Series ^ 24 ∣ seriesJac L)
    (a : ZMod 7) (ha : a ≠ 0)
    (hcomp : (seriesSignal L).coeff mark = lift a * (seriesJac L).coeff Pivot.target)
    (h0 : π Parameters L ((localJac L).coeff Pivot.target) ≠ 0) :
    ∃ g : Poly K, Relation (generic K) g := by
  let : Algebra K L := (embedding K (chart L)).toRingHom.toAlgebra
  apply relation L K (embedding_apply K (chart L))
  · rw [hcomp]
    exact recur_scale _ _ (jac_cartier L hJ)
  · have he := congrArg atCentre hcomp
    rw [map_mul, origin_lift, ← integral_series, reduce_coeff, ← localJac_series, reduce_coeff] at he
    rw [coeff_map, he]
    exact mul_ne_zero ha h0

end
end PfaffianCurrent.Separation.Presentation

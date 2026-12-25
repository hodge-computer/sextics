import Proposal.PfChartNormal
import Proposal.PfLocalDetected

/-!
# The projected row on the actual presentation

Multiply the adjugate row by eight. This clears the denominators of the
two commuting averages, and eight reduces to one modulo seven. The
resulting integral functional on the current specializes, even in the
two-variable Taylor expansion, to the single marked coefficient.
Prepared with OpenAI Codex assistance.
-/

set_option autoImplicit false

namespace PfaffianCurrent.Separation.Presentation

open PfaffianCurrent.Separation.Presentation.Normal Power.Place MvPolynomial
noncomputable section

attribute [local instance 2000] Ring.toIntAlgebra
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

variable (R : Type) [CommRing R]

def packet (a : Exponent) : Poly R :=
  if Sector.selected a then C 2 *
    (monomial a 1 + monomial (Finsupp.mapDomain Sector.perm0 a) 1 +
      monomial (Finsupp.mapDomain Sector.perm1 a) 1 +
      monomial (Finsupp.mapDomain (Sector.perm1 ∘ Sector.perm0) a) 1)
  else 0

variable {R} {S : Type} [CommRing S]

theorem packet_map (φ : R →+* S) (a : Exponent) :
    MvPolynomial.map φ (packet R a) = packet S a := by
  unfold packet
  split <;> simp [map_ofNat]

theorem packet_diagonal (a : Exponent) :
    row (family diagonalData) (packet (ZMod 7) a) = if a = mark then 1 else 0 := by
  rw [row_diagonal]
  by_cases h : a = mark
  · subst a
    have hm : Sector.selected mark := by rw [Sector.selected, mark_grade]; rfl
    rw [packet, ite_eq_left hm, Finsupp.mapDomain_comp, mark_perm0, mark_perm1, coeff_C_mul]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, ite_true]
    decide +kernel
  · have h0 : Finsupp.mapDomain Sector.perm0 a ≠ mark :=
      fun he => h (Finsupp.mapDomain_injective Sector.perm0.injective (he.trans mark_perm0.symm))
    have h1 : Finsupp.mapDomain Sector.perm1 a ≠ mark :=
      fun he => h (Finsupp.mapDomain_injective Sector.perm1.injective (he.trans mark_perm1.symm))
    have h2 : Finsupp.mapDomain Sector.perm1 (Finsupp.mapDomain Sector.perm0 a) ≠ mark :=
      fun he => h0 (Finsupp.mapDomain_injective Sector.perm1.injective (he.trans mark_perm1.symm))
    unfold packet
    rw [Finsupp.mapDomain_comp]
    split <;> simp [coeff_monomial, h, h0, h1, h2]

theorem packet_project (K : Type) [Field K] [CharZero K] (a : Exponent) :
    packet K a = (8 : K) • Sector.project (monomial a 1) := by
  rw [Sector.project_monomial, packet]
  split
  · rw [C_mul', C_mul', smul_smul, show (8 : K) * 4⁻¹ = 2 by norm_num]
  · rw [smul_zero]

def evaluateRow (f U : Poly R) : R :=
  ∑ a ∈ U.support, row f (packet R a) * U.coeff a

theorem evaluateRow_specializes (φ : R →+* S) (ν : ZMod 7 →+* S)
    (f U : Poly R) (hf : MvPolynomial.map φ f = MvPolynomial.map ν (family diagonalData)) :
    φ (evaluateRow f U) = (MvPolynomial.map φ U).coeff mark := by
  have h (a : Exponent) :
      φ (row f (packet R a)) = if a = mark then 1 else 0 := by
    rw [row_map, hf, packet_map, ← packet_map ν, ← row_map, packet_diagonal]
    split <;> simp
  simp only [evaluateRow, map_sum, map_mul, h, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', coeff_map]
  split
  · rfl
  · rename_i hn
    rw [notMem_support_iff.mp hn, map_zero]

variable (L : Type) [Field L] [CharZero L] [Algebra (MvPolynomial Parameters ℚ) L]
  [IsFractionRing (MvPolynomial Parameters ℚ) L]

def localFamily : Poly (localAt Parameters L) := family (output (entry L))

def beta : localAt Parameters L := evaluateRow (localFamily L) (integral L)

omit [CharZero L] in
theorem reduce_family : MvPolynomial.map (π Parameters L) (localFamily L) = family diagonalData := by
  have hc : π Parameters L ∘ entry L = fun a => (center a : ZMod 7) := funext (at_zero L)
  rw [localFamily, map_family, show (π Parameters L) ∘ output (entry L) = diagonalData by
    funext j
    rw [Function.comp_apply, map_output, hc, diagonal_output]]

theorem beta_origin :
    π Parameters L (beta L) = (MvPolynomial.map (π Parameters L) (integral L)).coeff mark := by
  apply evaluateRow_specializes _ (RingHom.id (ZMod 7))
  rw [reduce_family, MvPolynomial.map_id]

theorem beta_series : expansion (chart L) (beta L) = (seriesSignal L).coeff mark := by
  rw [← integral_series]
  apply evaluateRow_specializes _ (PowerSeries.C.comp PowerSeries.C)
  rw [localFamily, map_family, map_family]
  congr 1
  funext j
  rw [Function.comp_apply, map_output, ← seriesAt, series_output, diagonal_output]
  rfl

variable (K : Type) [Field K] [CharZero K] [Algebra (MvPolynomial (Fin 40) ℚ) K]
  [IsFractionRing (MvPolynomial (Fin 40) ℚ) K] [Algebra K L]

def testRow : Poly K →ₗ[K] K := (8 : K) • row (generic K)

variable (he : ∀ p, algebraMap K L (algebraMap (MvPolynomial (Fin 40) ℚ) K p) =
  MvPolynomial.aeval (ground (coord L)) p)

omit [CharZero K] [IsFractionRing (MvPolynomial (Fin 40) ℚ) K] in
include he in
theorem generic_local :
    MvPolynomial.map (algebraMap K L) (generic K) =
      MvPolynomial.map (localAt Parameters L).subtype (localFamily L) := by
  rw [← generic_eq L K he, family_eq _ _ (invC_val L), localFamily, map_family]
  congr 1
  funext j
  exact (map_output (localAt Parameters L).subtype (entry L) j).symm

omit [IsFractionRing (MvPolynomial (Fin 40) ℚ) K] in
include he in
theorem test_gradient : ∀ p ∈ gradient (generic K), testRow K p = 0 := by
  intro p hp
  have hf : (generic K).IsHomogeneous 6 := Sector.degree_of_grade (family_grade _)
  have hu := units_of_reduction _ _ _
    (show Function.Injective (localAt Parameters L).subtype from Subtype.val_injective)
    (reduce_family L) _ (generic_local L K he)
  rw [testRow, LinearMap.smul_apply, annihilates hf hu p hp, smul_zero]

omit [IsFractionRing (MvPolynomial (Fin 40) ℚ) K] in
include he in
theorem test_signal :
    liftRow ((testRow K).comp Sector.project) (signal L) = (beta L).val := by
  have h (a : Exponent) :
      algebraMap K L (((testRow K).comp Sector.project) (monomial a 1)) =
        (localAt Parameters L).subtype (row (localFamily L) (packet _ a)) := by
    rw [LinearMap.comp_apply, testRow, LinearMap.smul_apply, ← map_smul, ← packet_project,
      row_map, generic_local L K he, packet_map, row_map, packet_map]
  have hi : Function.Injective (localAt Parameters L).subtype := Subtype.val_injective
  change _ = (localAt Parameters L).subtype (evaluateRow (localFamily L) (integral L))
  simp only [liftRow, ← integral_val, support_map_of_injective _ hi, Algebra.smul_def,
    h, coeff_map, evaluateRow, map_sum, map_mul]

include he in
theorem relation
    (hrec : Recurs ((seriesSignal L).coeff mark))
    (h0 : (MvPolynomial.map (π Parameters L) (integral L)).coeff mark ≠ 0) :
    ∃ g : Poly K, Relation (generic K) g := by
  rw [← beta_origin] at h0
  rw [← beta_series] at hrec
  obtain ⟨g, _, hg⟩ := detected_projected L K he (testRow K) (test_gradient L K he)
    (beta L) (test_signal L K he) hrec h0
  exact ⟨g, hg⟩

end
end PfaffianCurrent.Separation.Presentation

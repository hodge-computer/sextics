import Proposal.PfLocalAction
import Proposal.PfChartField
import Proposal.PfChartBlock

/-!
# The Pfaffian primitive on the paired-exchange family

Use the rational function field of the 39 non-pivot coefficients for
the leading block. It embeds into the same presentation field that
carries the two vertical derivations.
Prepared with OpenAI Codex assistance.
-/

set_option autoImplicit false

namespace PfaffianCurrent.Separation.Presentation

open Power.Place DoubleOctic.Differential MvPolynomial
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
noncomputable section

variable (L : Type) [Field L] [CharZero L] [Algebra (MvPolynomial Parameters ℚ) L]
  [IsFractionRing (MvPolynomial Parameters ℚ) L]

omit [CharZero L] in
theorem c_unit : IsUnit (entry L 0) := by
  apply unit_of_residue (fromInt_injective Parameters L)
  change π Parameters L (entry L 0) ≠ 0
  rw [at_zero]
  decide +kernel

def invC : localAt Parameters L := ↑(c_unit L).unit⁻¹

omit [CharZero L] in
theorem invC_eq : entry L 0 * invC L = 1 := Units.mul_inv (c_unit L).unit

omit [CharZero L] in
theorem invC_val : dataAt L 0 * (invC L).val = 1 := congrArg Subtype.val (invC_eq L)

omit [CharZero L] in
theorem c_ne : dataAt L 0 ≠ 0 := left_ne_zero_of_mul_eq_one (invC_val L)

def normalized (w : Input L) (i : Fin 42) : L :=
  if i = 0 ∨ i = 27 ∨ i = 31 then 0 else w i

section
variable (B : Type) [Field B] [Algebra (MvPolynomial (Fin 39) ℚ) B] [Algebra B L]

def missing (i : Fin 42) : B :=
  if i = 0 ∨ i = 27 ∨ i = 31 then 0 else variableAt B (unpivot i)

def initial (i : Fin 3) (j : Fin 2) : Poly B :=
  atN z (C ∘ missing B) i j.castSucc

def freeColumn : Fin 5 → Poly L :=
  last (C (invC L).val) pairs (atN z (C ∘ dataAt L))

variable (hmap : ∀ i : Fin 39, algebraMap B L (variableAt B i) = dataAt L (other i))

omit [CharZero L] [IsFractionRing (MvPolynomial Parameters ℚ) L] in
include hmap in
theorem base_change :
    algebraMap B L ∘ missing B = normalized L (dataAt L) := by
  funext i
  simp only [missing, normalized, Function.comp_apply]
  split
  · exact map_zero _
  · rename_i h
    push Not at h
    rw [hmap, other_unpivot i h.1 h.2.1 h.2.2]

omit [CharZero L] [Algebra (MvPolynomial Parameters ℚ) L] [IsFractionRing (MvPolynomial Parameters ℚ) L] in
private theorem leading (w : Input L) (i : Fin 3) (j : Fin 2) :
    atN z (C ∘ normalized L w) i j.castSucc +
      (if i = 2 then C (w (slot 2 j.castSucc 2)) * X 2^2 else 0) =
      atN (R := Poly L) z (C ∘ w) i j.castSucc := by
  fin_cases i <;> fin_cases j <;>
    simp [atN, atForm, n, normalized, slot, z] <;> ring

omit [CharZero L] in
include hmap in
theorem block_eq :
    block (dataAt L 0) (dataAt L 27) (dataAt L 31) (initial B) (freeColumn L) =
      Y (dataAt L) (invC L).val := by
  have h (i : Fin 3) (j : Fin 2) :
      MvPolynomial.map (algebraMap B L) (initial B i j) +
        (if i = 2 then C (dataAt L (slot 2 j.castSucc 2)) * X 2^2 else 0) =
        atN z (C ∘ dataAt L) i j.castSucc := by
    rw [initial, map_N, base_change L B hmap]
    exact leading L _ _ _
  have h00 := h 0 0
  have h01 := h 0 1
  have h10 := h 1 0
  have h11 := h 1 1
  have h20 := h 2 0
  have h21 := h 2 1
  simp only [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
    ite_false, ite_true, add_zero] at h00 h01 h10 h11 h20 h21
  change MvPolynomial.map (algebraMap B L) (initial B 2 0) + C (dataAt L 27) * X 2^2 = _ at h20
  change MvPolynomial.map (algebraMap B L) (initial B 2 1) + C (dataAt L 31) * X 2^2 = _ at h21
  simp only [block, h00, h01, h10, h11, h20, h21]
  rfl

end

variable (K : Type) [Field K] [Algebra (MvPolynomial (Fin 40) ℚ) K]
  [IsFractionRing (MvPolynomial (Fin 40) ℚ) K] [Algebra K L]

def generic : Poly K := family (variableAt K)

omit [CharZero L] [IsFractionRing (MvPolynomial Parameters ℚ) L]
  [IsFractionRing (MvPolynomial (Fin 40) ℚ) K] in
theorem ground_eq : ground (coord L) = output (dataAt L) := by
  funext i
  exact map_output (localAt Parameters L).subtype (entry L) i

variable (he : ∀ p, algebraMap K L (algebraMap (MvPolynomial (Fin 40) ℚ) K p) =
  MvPolynomial.aeval (ground (coord L)) p)

omit [IsFractionRing (MvPolynomial (Fin 40) ℚ) K] in
include he in
theorem generic_eq :
    pf (Y (dataAt L) (invC L).val) + q (dataAt L)*Q (dataAt L) =
      MvPolynomial.map (algebraMap K L) (generic K) := by
  have hx : algebraMap K L ∘ variableAt K = ground (coord L) := by
    funext i
    rw [Function.comp_apply, variableAt, he, aeval_X]
  rw [family_eq _ _ (invC_val L), generic, map_family, hx, ground_eq]

attribute [local instance 2000] Ring.toIntAlgebra

def mark : Fin 6 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![4,1,4,4,1,4]

def signal : Poly L :=
  current (coord L) (Y (dataAt L) (invC L).val) (q (dataAt L)) (Q (dataAt L))

include he in
theorem detected [CharZero K]
    (ρ : Poly K →ₗ[K] K) (hρ : ∀ p ∈ gradient (generic K), ρ p = 0)
    (β : localAt Parameters L)
    (hβ : liftRow ρ (signal L) = β.val)
    (hrec : Recurs (expansion (chart L) β)) (h0 : π Parameters L β ≠ 0) :
    ∃ g : Poly K, ρ g = 1 ∧ g ∉ gradient (generic K) ∧
      g.support ⊆ (signal L).support ∧ Exact (generic K) g := by
  let B := FractionRing (MvPolynomial (Fin 39) ℚ)
  let : Algebra B L := (pivotEmbedding L B).toRingHom.toAlgebra
  have hb : ∀ i : Fin 39, algebraMap B L (variableAt B i) = dataAt L (other i) :=
    pivotEmbedding_apply L B
  have hm := block_eq L B hb
  have heq := generic_eq L K he
  unfold signal at hβ ⊢
  rw [← hm] at hβ heq ⊢
  exact detected_primitive (F := RatFunc K) (chart L) he _ _ _ (initial B) (freeColumn L)
    pivot_dimension (generate L B hb) (c_ne L) _ _ _ heq ρ hρ β hβ hrec h0

end
end PfaffianCurrent.Separation.Presentation

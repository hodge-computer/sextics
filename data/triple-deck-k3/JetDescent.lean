import Proposal.JetCoordinates
import Proposal.JetLift
import Proposal.JetField
import HodgeComputer.Constructions.ResidueCalculus.FiniteTrace

/-!
# The primitive on the labelled conic

Divide the first Taylor coefficients by the level polynomial and take
normalized trace, as in the jet construction of `cyclic-triple-fano`.
The only derivatives used are those in x, z, t with y, h, d fixed.
Prepared with OpenAI Codex assistance.
-/

noncomputable section
namespace TripleDeckDP
open ResidueCalculus Jets

private theorem quotient_div {L : Type} [Field L] (D : Fin 3 → Derivation ℤ L L)
    (v : Fin 3 → L) (F A : L) (hF : F ≠ 0)
    (hdiv : fieldDivergence D v = 0) (hn : ∑ i, v i * D i F = -A) :
    fieldDivergence D (fun i => v i / F) = A / F^2 := by
  have h := fieldDivergence_smul D F (fun i => v i / F)
  simp only [mul_div_cancel₀ _ hF, hdiv, div_mul_eq_mul_div, ← Finset.sum_div, hn] at h
  apply (eq_div_iff (pow_ne_zero 2 hF)).mpr
  field_simp at h
  linear_combination -h

private theorem fixed_coefficients {K : Type} [Field K] (D : Derivation ℤ K K) (h d : K)
    (hh : D h = 0) (hd : D d = 0) (j : Fin 5) : D (coefficients h d j) = 0 := by
  have h5 : D 5 = 0 := D.map_natCast 5
  have h7 : D 7 = 0 := D.map_natCast 7
  fin_cases j <;> simp [coefficients, Derivation.leibniz, Derivation.leibniz_pow,
    Derivation.leibniz_inv, Derivation.leibniz_div, Derivation.map_one_eq_zero, h5, h7, hh, hd]

/-- A primitive in the three moving coordinates x, z, t on the resolvent. -/
theorem solveDP {K : Type} [Field K] [CharZero K] (D : I → Derivation ℤ K K)
    (x : I → K) (hd : Jets.den (x 5) ≠ 0)
    (hx : ∀ i j, D i (x j) = if j = i then 1 else 0)
    (hne : form (Jets.coefficients (x 4) (x 5)) (x 1) (x 0) (x 2) (x 3) 0 ≠ 0) :
    ∃ w : Fin 3 → K, fieldDivergence ![D 0, D 2, D 3] w =
      ((x 0)^3 * x 2) / (form (Jets.coefficients (x 4) (x 5)) (x 1) (x 0) (x 2) (x 3) 0)^2 := by
  apply lifted x hd (eval_injective D x hx)
  intro L _ _ _ _ _ u f k v hp hj
  let R : Fin 3 → Derivation ℤ K K := ![D 0, D 2, D 3]
  let E := fun i => extendFiniteDerivation (L := L) (R i)
  have hE (i : Fin 3) (a : K) : E i (f a) = f (R i a) := extendFiniteDerivation_apply _ _
  have hv (i j : Fin 3) : E i (v j) = if j = i then 1 else 0 := by
    fin_cases i <;> fin_cases j <;> simp [v, hE, R, hx]
  have hy (i : Fin 3) : E i (f (x 1)) = 0 := by
    fin_cases i <;> simp [hE, R, hx]
  have hk (i : Fin 3) (j : Fin 5) : E i (k j) = 0 := by
    have h4 : R i (x 4) = 0 := by fin_cases i <;> simp [R, hx]
    have h5 : R i (x 5) = 0 := by fin_cases i <;> simp [R, hx]
    rw [show k j = f (coefficients (x 4) (x 5) j) from rfl, hE,
      fixed_coefficients _ _ _ h4 h5, map_zero]
  obtain ⟨hdiv, hn⟩ := primitive E k (f (x 1)) v u hv hk hy
    (fun i j => by rw [hp j, map_zero]) (hp 0) hj
  let F := form (coefficients (x 4) (x 5)) (x 1) (x 0) (x 2) (x 3) 0
  have hf : f F = form k (f (x 1)) (v 0) (v 1) (v 2) 0 := by simp [F, form, v, k]
  rw [← hf] at hn
  have hF : f F ≠ 0 := (map_ne_zero_iff f f.injective).mpr hne
  let w := fun i => velocity u i / f F
  let A := (x 0)^3 * x 2 / F^2
  have hw : fieldDivergence E w = f A := by
    unfold w A
    simp [quotient_div E _ _ _ hF hdiv hn, v]
  refine ⟨fun i => Algebra.normalizedTrace K L (w i), ?_⟩
  change fieldDivergence R _ = A
  simpa [fieldDivergence] using finiteNormalizedTrace_firstOrder R E hE (fun _ => 0) A w
    (by simpa [fieldDivergence] using hw)

end TripleDeckDP

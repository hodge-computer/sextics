import Proposal.DeckSextic
import Proposal.Resolvent

/-!
# The three cubic decks

Split the cubic of slopes over a finite extension, integrate on its
three charts and return by normalized trace. Use the pole reduction
and homogeneous extraction of the DoubleOctic library as in the
earlier proof by kejace. Prepared with OpenAI Codex assistance.
-/

noncomputable section
namespace Submission

open ResidueCalculus DoubleOctic.Legal MvPolynomial HodgeSubmission
open TripleDeckDP hiding dz

variable (K : Type) [Field K] [Algebra R K]

private def z (j : Fin 6) := algebraMap R K (X j)

private theorem polynomial : sextic (z K) = algebraMap R K F := by
  have h₇ : algebraMap R K (C (1 / 7 : ℂ)) = (1 : K) / 7 := by
    change ((algebraMap R K).comp (C : ℂ →+* R)) (1/7) = _
    rw [map_div₀, map_one, map_ofNat]
  simp only [sextic, z, F, map_pow, map_mul, map_add, map_ofNat, h₇]
  simp only [div_eq_mul_inv]
  ring

variable [IsFractionRing R K] [CharZero K]

private theorem primitive_over_base :
    ∃ v : Fin 6 → K, fieldDivergence (dz K) v =
      algebraMap R K A / (algebraMap R K F)^2 := by
  have ne (j : Fin 6) : z K j ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (X_ne_zero _)
  have coord (i j : Fin 6) : dz K i (z K j) = if j = i then 1 else 0 := by
    simp [z, dz_map, pderiv_X, Pi.single_apply, apply_ite]
  apply split_cubic K (z K 4^3) (z K 5^3) (5/7*z K 3*z K 0^2) (5/7*z K 3*z K 1^2)
    (pow_ne_zero 3 (ne 4)) (pow_ne_zero 3 (ne 5))
  intro L _ _ _ _ _ d he hv
  let E := fun i => extendFiniteDerivation (L := L) (dz K i)
  let x := fun i => algebraMap K L (z K i)
  have hE (i : Fin 6) (a : K) : E i (algebraMap K L a) = algebraMap K L (dz K i a) :=
    extendFiniteDerivation_apply _ _
  have hx (i j : Fin 6) : E i (x j) = if j = i then 1 else 0 := by
    simp [x, hE, coord, apply_ite]
  have hn (j : Fin 6) : x j ≠ 0 := (map_ne_zero_iff _ (algebraMap K L).injective).mpr (ne j)
  have hc (i j : Fin 6) : Function.Commute (E i) (E j) :=
    extendFiniteDerivation_commute _ _ (mixed K i j)
  have hf : sextic x = algebraMap K L (algebraMap R K F) := by
    rw [← polynomial K]
    simp [sextic, x, map_ofNat]
  have hF : sextic x ≠ 0 := by
    rw [hf, map_ne_zero_iff _ (algebraMap K L).injective,
      map_ne_zero_iff _ (IsFractionRing.injective R K)]
    exact DeckInput.prime_F.ne_zero
  have hs (i) : slope x (d i) = 0 := by simpa [slope, x, map_ofNat] using he i
  have hp : d 0*d 1*d 2 = x 4^3/x 5^3 := by simpa [x] using hv
  obtain ⟨w, hw⟩ := three_sheets E x hx (hn 2) (hn 3) (hn 4) (hn 5) hc hF d hs hp
  have ha : x 0^3*x 3^3 = algebraMap K L (algebraMap R K A) := by simp [x, z, A]
  rw [ha, hf, ← map_pow, ← map_div₀] at hw
  refine ⟨fun i => Algebra.normalizedTrace K L (w i), ?_⟩
  simpa [fieldDivergence] using finiteNormalizedTrace_firstOrder (dz K) E hE (fun _ => 0)
    (algebraMap R K A / (algebraMap R K F)^2) w (by simpa [fieldDivergence] using hw)

/-- The prescribed numerator on the original sextic at pole order two. -/
theorem certificate :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  obtain ⟨v, hv⟩ := primitive_over_base (FractionRing R)
  exact DoubleOctic.PoleReduction.certificate DeckInput.degree_F DeckInput.degree_A
    DeckInput.prime_F v hv

end Submission

import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import HodgeComputer.Constructions.DoubleOctic.PoleReduction
import HodgeComputer.Constructions.ResidueCalculus.FiniteDifferentials
import HodgeComputer.Constructions.ResidueCalculus.FiniteTrace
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

open Polynomial in
/-- Vieta's formula on the splitting field, with multiplicities. -/
private theorem split_cubic (K : Type) [Field K] [CharZero K] (u v b c : K)
    (hv : v ≠ 0) {P : Prop}
    (solve : ∀ (L : Type) [Field L] [CharZero L] [Algebra K L] [Module.Finite K L]
      [Algebra.IsSeparable K L] (d : Fin 3 → L),
      (∀ i, (1 - d i ^ 2) * (algebraMap K L u + d i * algebraMap K L v) +
        d i * (algebraMap K L b - d i * algebraMap K L c) = 0) →
      (d 0 * d 1 * d 2 = algebraMap K L u / algebraMap K L v) → P) : P := by
  let p : K[X] := C (-v) * X^3 +
    (C (-u-c) * X^2 + C (v+b) * X + C u)
  have hp : p.natDegree = 3 := by
    have hlo : (C (-u-c) * X^2 + C (v+b) * X + C u).natDegree ≤ 2 := by
      compute_degree
    have hhi := natDegree_C_mul_X_pow 3 (-v) (neg_ne_zero.mpr hv)
    exact (natDegree_add_eq_left_of_natDegree_lt
      (hlo.trans_lt (by rw [hhi]; decide))).trans hhi
  let L := p.SplittingField
  let ι := algebraMap K L
  let q := p.map ι
  have hs : q.Splits := SplittingField.splits p
  have hq : q.natDegree = 3 := by
    unfold q
    rw [natDegree_map_eq_of_injective ι.injective, hp]
  have hl : q.leadingCoeff = -ι v := by
    rw [leadingCoeff, hq, show q = p.map ι from rfl, coeff_map]
    simp only [p, coeff_add, coeff_C_mul]
    simp [coeff_X_pow, coeff_X]
  have hcard : q.roots.card = 3 := hs.natDegree_eq_card_roots.symm.trans hq
  obtain ⟨x, y, z, hr⟩ := Multiset.card_eq_three.mp hcard
  change q.roots = x ::ₘ y ::ₘ z ::ₘ 0 at hr
  have fact (a : L) :
      (1-a^2)*(ι u+a*ι v) + a*(ι b-a*ι c) = -ι v * (a-x)*(a-y)*(a-z) := by
    have h := hs.eval_eq_prod_roots a
    rw [hl, hr] at h
    simp only [q, p, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, Multiset.map_cons, Multiset.map_zero,
      Multiset.prod_cons, Multiset.prod_zero, eval_add, eval_mul, eval_pow,
      eval_C, eval_X] at h
    simp only [_root_.map_sub, _root_.map_add, _root_.map_neg] at h
    linear_combination h
  refine solve L ![x,y,z] ?_ ?_
  · intro i
    change (1-(![x,y,z] i)^2)*(ι u + ![x,y,z] i*ι v) +
      ![x,y,z] i*(ι b - ![x,y,z] i*ι c) = 0
    rw [fact]
    fin_cases i <;> simp
  · change x*y*z = ι u / ι v
    have hi : ι v ≠ 0 := fun e => hv (ι.injective (e.trans (map_zero ι).symm))
    apply (eq_div_iff hi).mpr
    linear_combination -fact 0

open ResidueCalculus DoubleOctic.Legal MvPolynomial HodgeSubmission
open TripleDeckDP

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
    (pow_ne_zero 3 (ne 5))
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
  have hs (i) : slope x (d i) = 0 := by simpa [slope, x, map_ofNat] using he i
  have hp : d 0*d 1*d 2 = x 4^3/x 5^3 := by simpa [x] using hv
  obtain ⟨w, hw⟩ := three_sheets E x hx (hn 2) (hn 3) (hn 4) (hn 5) hc d hs hp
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

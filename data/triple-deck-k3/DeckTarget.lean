import Proposal.DeckPencil
import Proposal.DeckPresent

/-!
# The source and equation of the weighted chart
-/

namespace DeckProof
open MvPolynomial Deck.Grading Deck.OddFrame DeckData Deck.Twist TwistedDeRham

theorem source : Pure (pole 1) A :=
  (((pure_X 0).pow 3).mul ((pure_X 2).pow 3)).regrade (by simp [varWt, wt]; decide)

theorem equation : Pure degree H :=
  let x := pure_X (K := k) 0
  let y := pure_X (K := k) 1
  let a := pure_X (K := k) 2
  let U := pure_X (K := k) 3
  let V := pure_X (K := k) 4
  let c := pure_C h
  let b : Pure degree (X 0 ^ 6 + X 1 ^ 6 + X 2 ^ 6 + X 3 ^ 4 +
      X 3 ^ 2 * X 4 ^ 2 + C h ^ 6 * X 4 ^ 4 : P) :=
    ((((((x.pow 6).regrade (by simp [varWt, wt]; decide)).add ((y.pow 6).regrade (by simp [varWt, wt]; decide))).add
      ((a.pow 6).regrade (by simp [varWt, wt]; decide))).add ((U.pow 4).regrade (by simp [varWt, wt]; decide))).add
      (((U.pow 2).mul (V.pow 2)).regrade (by simp [varWt, wt]; decide))).add
      (((c.pow 6).mul (V.pow 4)).regrade (by simp [varWt, wt]; decide))
  let d : Pure degree (X 0*X 1^3*X 2^2 + X 0*X 1*X 2^4 + X 0*X 2^2*X 3*X 4 +
      X 1^2*X 2*X 3^2 + C h^3*X 0^2*X 2*X 4^2 : P) :=
    ((((((x.mul (y.pow 3)).mul (a.pow 2)).regrade (by simp [varWt, wt]; decide)).add
      (((x.mul y).mul (a.pow 4)).regrade (by simp [varWt, wt]; decide))).add
      ((((x.mul (a.pow 2)).mul U).mul V).regrade (by simp [varWt, wt]; decide))).add
      ((((y.pow 2).mul a).mul (U.pow 2)).regrade (by simp [varWt, wt]; decide))).add
      (((((c.pow 3).mul (x.pow 2)).mul a).mul (V.pow 2)).regrade (by simp [varWt, wt]; decide))
  b.add (((pure_C (5/7 : k)).mul d).regrade (zero_add _))

theorem nonzero : H ≠ 0 :=
  fun e => one_ne_zero (α := k) (by
    simpa [H, Pi.single_apply] using congrArg (MvPolynomial.eval (Pi.single (0 : Fin 5) (1 : k))) e)

theorem divide {F : Type*} [Field F] (d : Derivation ℤ F F)
    (x t : F) (ht : t ≠ 0) : d (x / t) = op 1 t d x / t := by
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, op_apply, Rat.cast_one]
  field_simp

theorem ordinary {K : Type} [Field K] [CharZero K] (F : Type*) [Field F] [CharZero F]
    [Algebra (Poly K) F] [IsFractionRing (Poly K) F] (seed : SeedInput)
    (f p : Poly K) (hf : Pure degree f) (hn : f ≠ 0) (hp : Pure (pole 1) p) :
    ∃ w : Fin 5 → F, (∑ i, DeckData.spatial K F i (w i)) =
      algebraMap (Poly K) F p / (algebraMap (Poly K) F f)^2 := by
  obtain ⟨w, hw⟩ := (Deck.Specialization.all F seed hf hn 1 p hp).neg
  refine ⟨fun i => w i / (algebraMap (Poly K) F f), ?_⟩
  simpa only [divide _ _ _ ((map_ne_zero_iff _ (IsFractionRing.injective (Poly K) F)).mpr hn),
    ← Finset.sum_div, neg_neg, pow_one, div_div, sq] using
      congrArg (· / algebraMap (Poly K) F f) hw

theorem of_seed (seed : SeedInput) : DeckData.Exact :=
  ordinary B seed H A equation nonzero source

end DeckProof

import HodgeComputer.Constructions.EllipticPoints.ResidueExists
import HodgeComputer.Constructions.EllipticPoints.ResidueUnique

/-!
# Taking a residue in a divergence

When a parameter u occurs in the target only through du/u, exactness
implies exactness of its coefficient over the smaller field. This argument
uses rational functions throughout and allows arbitrary pole orders.
-/

noncomputable section
namespace EllipticPoints
open RatFunc
variable {K : Type} [Field K] [CharZero K]

private theorem regular_lift (d : Derivation ℚ K K) (g : RatFunc K) (hg : g ∈ regularAt 0) :
    liftD d 0 g ∈ regularAt 0 := by
  have hp (p : Polynomial K) :
      liftD d 0 (algebraMap (Polynomial K) (RatFunc K) p) ∈ regularAt 0 := by
    induction p using Polynomial.induction_on' with
    | add p q h k => rw [map_add, map_add]; exact add_mem h k
    | monomial n a =>
      rw [algebraMap_monomial, Derivation.leibniz, Derivation.leibniz_pow, liftD_X, liftD_C,
        smul_zero, smul_zero, smul_zero, zero_add, smul_eq_mul]
      exact mul_mem (pow_mem (regular_X 0) _) (regular_C _ _)
  have hi := regular_inv 0 g.denom ((mem_regularAt _ _).mp hg)
  rw [← g.num_div_denom, div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  exact add_mem (mul_mem (regular_poly _ _) (mul_mem (neg_mem (pow_mem hi _)) (hp _)))
    (mul_mem hi (hp _))

private theorem differentiate_part (d : Derivation ℚ K K) (u : RatFunc K) :
    ∃ (a : K) (h g : RatFunc K), g ∈ regularAt 0 ∧
      liftD d 0 u = C (d a) / X + coord K h + g := by
  obtain ⟨a,h,g,hg,hu⟩ := residue_exists u
  refine ⟨a, liftD d 0 h, _, regular_lift d g hg, ?_⟩
  rw [hu, map_add, map_add, show liftD d 0 (coord K h) = coord K (liftD d 0 h) from commute_dx d h]
  simp only [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv,
    liftD_X, liftD_C, smul_eq_mul]
  ring

theorem remove_variable (d e : Derivation ℚ K K) (a : K) (h u v : RatFunc K)
    (he : C a / X = coord K h + liftD d 0 u + liftD e 0 v) :
    ∃ b c : K, a = d b + e c := by
  obtain ⟨b, p, f, hf, hu⟩ := differentiate_part d u
  obtain ⟨c, q, g, hg, hv⟩ := differentiate_part e v
  refine ⟨b, c, sub_eq_zero.mp (residue_unique _ (h + p + q) (f + g) (add_mem hf hg) ?_)⟩
  rw [map_sub, map_add, sub_div, add_div, he, hu, hv, map_add, map_add]
  ring

end EllipticPoints

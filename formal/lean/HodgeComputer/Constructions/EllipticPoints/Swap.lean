import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.Polynomial.Bivariate

/-!
# Exchanging the two rational parameters

The quartic argument treats λ⁻¹ as the outer rational parameter. For
specialization at b = 0 we want b as the outer rational parameter. Both
fields are fraction fields of the bivariate polynomial ring.
-/

noncomputable section
namespace EllipticPoints.Swap
open Polynomial
variable {F : Type} [Field F]

private abbrev T (F : Type) [Field F] := RatFunc (RatFunc F)

private def ι : F[X][X] →+* T F :=
  (algebraMap (RatFunc F)[X] _).comp (mapRingHom (algebraMap F[X] (RatFunc F)))

private theorem injective_ι : Function.Injective (ι (F := F)) :=
  (IsFractionRing.injective (RatFunc F)[X] (T F)).comp
    (map_injective _ (IsFractionRing.injective F[X] (RatFunc F)))

private theorem ι_X : ι (X : F[X][X]) = RatFunc.X := by
  simp [ι, coe_mapRingHom]

private theorem ι_C (p : F[X]) : ι (C p) = RatFunc.C (algebraMap F[X] (RatFunc F) p) := by
  simp [ι, coe_mapRingHom]

private theorem fractions (p : (RatFunc F)[X]) :
    ∃ a b : F[X][X], ι b ≠ 0 ∧ algebraMap (RatFunc F)[X] (T F) p = ι a / ι b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, b, hb, ha⟩ := hp
    obtain ⟨c, d, hd, hc⟩ := hq
    exact ⟨a*d+b*c, b*d, by rw [map_mul]; exact mul_ne_zero hb hd, by
      rw [map_add, ha, hc, div_add_div _ _ hb hd, map_add, map_mul, map_mul, map_mul]⟩
  | monomial n r =>
    refine ⟨C r.num * X^n, C r.denom, ?_, ?_⟩
    · rw [ι_C]
      exact (_root_.map_ne_zero RatFunc.C).mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr r.denom_ne_zero)
    · rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_X,
        RatFunc.algebraMap_C, map_mul, map_pow, ι_X, ι_C, ι_C, ← div_mul_eq_mul_div,
        ← map_div₀, RatFunc.num_div_denom]

local instance : Algebra F[X][X] (T F) := ι.toAlgebra

local instance : IsFractionRing F[X][X] (T F) := by
  let : FaithfulSMul F[X][X] (T F) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr injective_ι
  apply IsFractionRing.of_field
  intro r
  induction r using RatFunc.induction_on with
  | f p q _ =>
    obtain ⟨a,b,_,ha⟩ := fractions p
    obtain ⟨c,d,_,hc⟩ := fractions q
    refine ⟨a*d, b*c, ?_⟩
    rw [ha, hc, map_mul, map_mul]
    change _ = (ι a * ι d) / (ι b * ι c)
    rw [div_div_eq_mul_div, div_mul_eq_mul_div, div_div]

private def extend (s : F[X][X] ≃ₐ[F] F[X][X]) : T F →+* T F :=
  IsFractionRing.lift (K := T F) (g := ι.comp s.toRingHom)
    (by rw [RingHom.coe_comp]; exact injective_ι.comp s.injective)

private theorem extend_ι (s : F[X][X] ≃ₐ[F] F[X][X]) (p : F[X][X]) :
    extend s (ι p) = ι (s p) := by
  change extend s ((algebraMap F[X][X] (T F)) p) = ι (s p)
  rw [extend, IsFractionRing.lift_algebraMap, RingHom.comp_apply]
  rfl

/-- Interchange b and z by extending the permutation of polynomial variables. -/
def swap : RatFunc (RatFunc F) →+* RatFunc (RatFunc F) :=
  extend (Bivariate.swap (R := F))

private theorem swap_ι (p : F[X][X]) : swap (ι p) = ι (Bivariate.swap p) :=
  extend_ι Bivariate.swap p

theorem swap_X : swap (RatFunc.X : RatFunc (RatFunc F)) = RatFunc.C (RatFunc.X : RatFunc F) := by
  simpa only [ι_X, ι_C, Bivariate.swap_Y, RatFunc.algebraMap_X] using swap_ι (X : F[X][X])

theorem swap_C_X : swap (RatFunc.C RatFunc.X : RatFunc (RatFunc F)) = RatFunc.X := by
  simpa only [ι_C, ι_X, Bivariate.swap_X, RatFunc.algebraMap_X] using swap_ι (C (X : F[X]))

theorem swap_C_C (c : F) :
    swap (RatFunc.C (RatFunc.C c)) = RatFunc.C (RatFunc.C c) := by
  simpa only [ι_C, Bivariate.swap_C_C, RatFunc.algebraMap_C] using swap_ι (C (C c))

end EllipticPoints.Swap

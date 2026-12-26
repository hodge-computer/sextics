import HodgeComputer.Constructions.EllipticPoints.ExplicitSupport
import HodgeComputer.Constructions.EllipticPoints.RegularContraction

/-!
# The criterion with a fixed supporting divisor

For every nonzero polynomial S, support on av Sʰ = 0 is equivalent to
a solution whose denominators are powers of GS. No a priori bound on
the exponent is assumed. The extra factor G is a unit on w ≠ 0.
-/

noncomputable section
namespace EllipticPoints.Explicit
open AlgebraicGeometry CategoryTheory CyclicCover.Skew Forms HodgeComputer.CechDeRham
open Projective EllipticPoints.Affine Analytic

theorem unit_g : IsUnit (polyMap g) := by
  change IsUnit (j (AdjoinRoot.of J g))
  rw [← W_six,map_pow]
  exact unit_W.pow 6

variable {S : Poly} (hs : S ≠ 0)

theorem same_complement :
    (divisor (mul_ne_zero g_ne hs)).complement = (divisor hs).complement := by
  obtain ⟨χ,hχ⟩ := root_exists
  rw [complement,complement,← open_eq χ hχ (g*S),← open_eq χ hχ S,
    Scheme.Hom.opensRange_comp,Scheme.Hom.opensRange_comp,principal_range,principal_range,
    map_mul,unit_factor unit_g]

theorem primitive_iff (χ : ℂ) (hχ : χ^6 = -1) :
    (divisor hs).restriction 4 residue = 0 ↔
      HasPrimitive (deRhamMap (loc S) 4 (form χ)) := by
  refine Iff.trans ?_ ((restrict_chart _ (embedding_over χ hχ) residue _ (pull_residue χ hχ)
    (polyMap S)).trans (map_zero_iff (p := 3) (loc S) (form χ) (closed_form χ)))
  have e : (specMap (away ℂ (polyMap S)) ≫ embedding χ hχ).opensRange =
      (divisor hs).complement.ι.opensRange := by
    rw [Scheme.Opens.opensRange_ι,complement,open_eq]
  let hi : (specMap (away ℂ (polyMap S)) ≫ embedding χ hχ) ≫ Projective.base =
      specBase ℂ (Principal S) := by rw [Category.assoc,embedding_over,specOver]
  let Y := cover (Principal S)
  exact ⟨fun h => vanishes_mono (divisor hs).overBase hi Y e.le (u := residue) h,
    fun h => vanishes_mono hi (divisor hs).overBase (divisor hs).covered e.ge (u := residue) h⟩

def RestrictedPair (S : Poly) : Prop :=
  ∃ m : ℕ, ∃ a b : Poly, Solves (frac (g*S) m a) (frac (g*S) m b)

/-- A two-sided criterion for the actual fixed effective Cartier divisor. -/
theorem fixed_divisor_criterion :
    (divisor hs).restriction 4 residue = 0 ↔ RestrictedPair S := by
  constructor
  · intro hv
    obtain ⟨χ,hχ⟩ := root_exists
    exact pair_of_primitive hs χ (root_ne hχ) ((primitive_iff hs χ hχ).mp hv)
  · rintro ⟨m,a,b,h⟩
    refine vanishes_mono (divisor (mul_ne_zero g_ne hs)).overBase (divisor hs).overBase
      (divisor hs).covered ?_ (support (mul_ne_zero g_ne hs) m a b h)
    rw [Scheme.Opens.opensRange_ι,Scheme.Opens.opensRange_ι,same_complement hs]

theorem fixed_lift_criterion :
    (∃ z : H_dR_support (divisor hs).overBase covered (divisor hs).covered 4,
      H_dR_support_to_H_dR (divisor hs).overBase covered (divisor hs).covered 4 z = residue) ↔
        RestrictedPair S :=
  (supported_iff (divisor hs).overBase (divisor hs).covered residue).trans
    (fixed_divisor_criterion hs)

theorem fixed_betti_criterion (C : DeRhamComparison) :
    bettiRes (divisor hs).complement (bettiResidue C) = 0 ↔ RestrictedPair S :=
  (compare_cartier C _ _).trans (fixed_divisor_criterion hs)

include hs in
/-- The exact locus in ordinary complex projective space. -/
theorem fixed_polynomial_criterion (C : DeRhamComparison) :
    Singular.pull (Singular.inc {z : Points | MvPolynomial.aeval z.val.rep (polynomial S) ≠ 0})
      4 (bettiResidue C) = 0 ↔ RestrictedPair S := by
  have h := fixed_betti_criterion hs C
  have e : complexOpen (divisor hs).complement =
      {z : Points | MvPolynomial.aeval z.val.rep (polynomial S) ≠ 0} := by
    rw [complement]
    exact Set.ext fun z => complex_patch z (homogeneous S)
  rwa [bettiRes,e] at h

end EllipticPoints.Explicit

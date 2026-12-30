import HodgeComputer.Constructions.EllipticPoints.CyclicDescent
import HodgeComputer.Constructions.EllipticPoints.ExplicitSupport

/-!
# Refining any section by a divisor from the base

Restrict a degree-d section to a = 1 and take the product on all six
sheets. The nonvanishing locus of this polynomial, intersected with
the branch-free chart, is contained in the original section complement.
-/

noncomputable section
namespace EllipticPoints.Explicit.Cyclic
open MvPolynomial EllipticPoints.Projective EllipticPoints.Affine CyclicCover.Skew
open AlgebraicGeometry CategoryTheory Forms

theorem eval_rotate (χ t : ℂ) (p : P) :
    aeval (chartCoord χ) (rotate t p) = aeval (chartCoord (t*χ)) p := by
  have e : aeval (chartCoord χ) ∘ scaled t = chartCoord (t*χ) := by
    funext i
    fin_cases i <;> simp [scaled,chartCoord,atOne,mul_assoc]
  rw [rotate,Projective.eval_map,e]

theorem eval_ne (χ : ℂ) (hχ : χ^6 = -1) (s : Section) :
    aeval (chartCoord χ) s.poly ≠ 0 := by
  intro h
  apply s.nonzero
  apply dehom_faithful χ hχ s.value_mem
  have ht := congrArg toField h
  rw [← chart_origin,← Projective.eval_map,toField_j,map_zero] at ht
  exact embed_injective (ht.trans (map_zero _).symm)

def ζ : ℂ := Complex.exp ((2 : ℂ) * Real.pi * Complex.I / 6)

theorem primitive : IsPrimitiveRoot ζ 6 := by
  simpa only [ζ,Nat.cast_ofNat] using Complex.isPrimitiveRoot_exp 6 (by decide)

def normPoly (s : Section) : Poly := descend (product ζ s.poly)

theorem degree_bound (s : Section) : (normPoly s).totalDegree ≤ 6 * s.degree :=
  degree_descend (product_homogeneous s.homogeneous ζ)

theorem eval_norm (χ : ℂ) (hχ : χ^6 = -1) (s : Section) :
    polyMap (normPoly s) = ∏ k ∈ Finset.range 6, aeval (chartCoord (ζ^k * χ)) s.poly := by
  rw [normPoly,eval_product χ hχ primitive,product,map_prod]
  exact Finset.prod_congr rfl fun _ _ => eval_rotate _ _ _

theorem norm_ne (s : Section) : normPoly s ≠ 0 := by
  obtain ⟨χ,hχ⟩ := root_exists
  intro h
  have ht := eval_norm χ hχ s
  rw [h,map_zero] at ht
  refine (Finset.prod_ne_zero_iff.mpr fun k _ => eval_ne _ ?_ s) ht.symm
  rw [mul_pow,pow_right_comm,primitive.pow_eq_one,one_pow,one_mul,hχ]

theorem divides (χ : ℂ) (hχ : χ^6 = -1) (s : Section) :
    aeval (chartCoord χ) s.poly ∣ polyMap (normPoly s) := by
  rw [eval_norm χ hχ]
  simpa only [pow_zero,one_mul] using Finset.dvd_prod_of_mem
    (fun k : ℕ => aeval (chartCoord (ζ^k * χ)) s.poly) (show 0 ∈ Finset.range 6 by decide)

theorem smaller (s : Section) : (divisor (norm_ne s)).complement ≤ s.complement := by
  obtain ⟨χ,hχ⟩ := root_exists
  rw [complement,← open_eq χ hχ]
  rintro x ⟨y,rfl⟩
  have he : embedding χ hχ ⁻¹ᵁ s.complement =
      PrimeSpectrum.basicOpen (aeval (chartCoord χ) s.poly) := by
    rw [Section.complement,Section.value,embedding_eq,pull_poly _ s.homogeneous s.pos,chart_map_ratio]
  change specMap (away ℂ (polyMap (normPoly s))) y ∈ embedding χ hχ ⁻¹ᵁ s.complement
  rw [he]
  have h : specMap (away ℂ (polyMap (normPoly s))) y ∈
      PrimeSpectrum.basicOpen (polyMap (normPoly s)) := by
    rw [← principal_range ℂ]
    exact ⟨_,rfl⟩
  obtain ⟨a,ha⟩ := divides χ hχ s
  have hl : PrimeSpectrum.basicOpen (polyMap (normPoly s)) ≤
      PrimeSpectrum.basicOpen (aeval (chartCoord χ) s.poly) := by
    rw [ha,PrimeSpectrum.basicOpen_mul]
    exact inf_le_left
  exact hl h

theorem cofinal {V : Projective.X.Opens} (hV : V ≠ ⊥) :
    ∃ (S : Poly) (hS : S ≠ 0), (divisor hS).complement ≤ V := by
  obtain ⟨s,hs⟩ := refine_open hV
  exact ⟨_,norm_ne s,(smaller s).trans (hs.trans (inf_le_left.trans inf_le_left))⟩

end EllipticPoints.Explicit.Cyclic

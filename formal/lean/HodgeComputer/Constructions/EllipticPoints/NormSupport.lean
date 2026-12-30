import HodgeComputer.Constructions.EllipticPoints.NormDivisor
import HodgeComputer.Constructions.EllipticPoints.FixedDivisor

/-!
# The denominator that a given support allows

If the residue is supported by a hypersurface s of degree d, let S be
the cyclic norm of s on a = 1. A solution exists with denominator (GS)ᵐ
where deg S ≤ 6d. The exponent m is not bounded. These results also
identify a cofinal family of opens for every singular class.
-/

noncomputable section
namespace EllipticPoints.Explicit.Cyclic
open AlgebraicGeometry CategoryTheory Forms HodgeComputer.CechDeRham
open EllipticPoints.Projective CyclicCover.Skew Analytic

theorem cofinal_algebraic {n : ℤ} (r : Cohomology n) :
    DivisorSupport r ↔ ∃ (S : Poly) (hS : S ≠ 0), (divisor hS).restriction n r = 0 := by
  rw [cartier_iff]
  constructor
  · rintro ⟨D,hD⟩
    obtain ⟨S,hS,h⟩ := cofinal D.nonempty
    refine ⟨S,hS,vanishes_mono D.overBase (divisor hS).overBase (divisor hS).covered ?_ hD⟩
    rwa [Scheme.Opens.opensRange_ι,Scheme.Opens.opensRange_ι]
  · rintro ⟨S,hS,h⟩
    exact ⟨_,h⟩

theorem cofinal_singular (R : Betti) :
    BettiSupport R ↔ ∃ (S : Poly) (hS : S ≠ 0), bettiRes (divisor hS).complement R = 0 := by
  constructor
  · rintro ⟨D,hD⟩
    obtain ⟨S,hS,h⟩ := cofinal D.nonempty
    exact ⟨S,hS,betti_shrink h hD⟩
  · rintro ⟨S,hS,h⟩
    exact ⟨_,h⟩

theorem recover_section (s : Section) (h : s.divisor.restriction 4 residue = 0) :
    normPoly s ≠ 0 ∧ (normPoly s).totalDegree ≤ 6*s.degree ∧ RestrictedPair (normPoly s) := by
  refine ⟨norm_ne s,degree_bound s,(fixed_divisor_criterion (norm_ne s)).mp ?_⟩
  refine vanishes_mono s.divisor.overBase (divisor (norm_ne s)).overBase
    (divisor (norm_ne s)).covered ?_ h
  rw [Scheme.Opens.opensRange_ι,Scheme.Opens.opensRange_ι,s.divisor_complement]
  exact smaller s

theorem recover_section_betti (C : DeRhamComparison) (s : Section)
    (h : bettiRes s.complement (bettiResidue C) = 0) :
    normPoly s ≠ 0 ∧ (normPoly s).totalDegree ≤ 6*s.degree ∧ RestrictedPair (normPoly s) :=
  ⟨norm_ne s,degree_bound s,(fixed_betti_criterion (norm_ne s) C).mp (betti_shrink (smaller s) h)⟩

theorem recover_cartier (D : EffectiveCartier) (h : D.restriction 4 residue = 0) :
    ∃ (S : Poly) (hS : S ≠ 0), (divisor hS).complement ≤ D.complement ∧ RestrictedPair S := by
  obtain ⟨S,hS,hsub⟩ := cofinal D.nonempty
  refine ⟨S,hS,hsub,(fixed_divisor_criterion hS).mp
    (vanishes_mono D.overBase (divisor hS).overBase (divisor hS).covered ?_ h)⟩
  rwa [Scheme.Opens.opensRange_ι,Scheme.Opens.opensRange_ι]

end EllipticPoints.Explicit.Cyclic

import HodgeComputer.Constructions.EllipticPoints.DenominatorOpen
import HodgeComputer.Constructions.EllipticPoints.RegularPair
import HodgeComputer.Constructions.EllipticPoints.BettiCriterion

/-!
# A supporting divisor of degree deg S + 2

For u = U/Sᵐ, v = V/Sᵐ satisfying equation (1), the complement of
av Sʰ = 0 supports an explicit primitive. The projective residue thus
lifts to cohomology supported on this very divisor. The statement
applies to the inputs of Theorems B and C with m = 2.
-/

noncomputable section
namespace EllipticPoints.Explicit
open AlgebraicGeometry CategoryTheory CyclicCover.Skew Forms HodgeComputer.CechDeRham
open Projective EllipticPoints.Affine Analytic

theorem polynomial_ne {S : Poly} (hs : S ≠ 0) : q (polynomial S) ≠ 0 := by
  obtain ⟨χ,hχ⟩ := root_exists
  apply (patch_nonempty _).mp
  rw [← open_eq χ hχ S]
  exact chart_range _ (poly_ne hs)

def sectionOf {S : Poly} (hs : S ≠ 0) : Section where
  degree := S.totalDegree + 2
  pos := by omega
  poly := polynomial S
  homogeneous := homogeneous S
  nonzero := polynomial_ne hs

def divisor {S : Poly} (hs : S ≠ 0) : EffectiveCartier := (sectionOf hs).divisor

theorem complement {S : Poly} (hs : S ≠ 0) :
    (divisor hs).complement = patch (q (polynomial S)) := (sectionOf hs).divisor_complement

theorem complement_nonempty {S : Poly} (hs : S ≠ 0) :
    (complexOpen (divisor hs).complement).Nonempty :=
  complexOpen_nonempty (divisor hs).nonempty

variable {S : Poly} (hs : S ≠ 0) (m : ℕ) (a b : Poly)
    (h : Solves (frac S m a) (frac S m b))

include h in
theorem support : (divisor hs).restriction 4 residue = 0 := by
  obtain ⟨χ,hχ⟩ := root_exists
  have hv := (restrict_chart _ (embedding_over χ hχ) residue _ (pull_residue χ hχ)
    (polyMap S)).mpr (regular_vanishing χ hs m a b h)
  refine vanishes_mono _ (divisor hs).overBase (divisor hs).covered ?_ hv
  rw [Scheme.Opens.opensRange_ι,complement,open_eq]

include h in
theorem lift : ∃ z : H_dR_support (divisor hs).overBase covered (divisor hs).covered 4,
    H_dR_support_to_H_dR (divisor hs).overBase covered (divisor hs).covered 4 z = residue :=
  (supported_iff _ _ _).mpr (support hs m a b h)

include h in
theorem betti_support (C : DeRhamComparison) :
    bettiRes (divisor hs).complement (bettiResidue C) = 0 :=
  (compare_cartier C (divisor hs) residue).mpr (support hs m a b h)

include hs h in
theorem betti_polynomial (C : DeRhamComparison) :
    Singular.pull (Singular.inc {z : Points | MvPolynomial.aeval z.val.rep (polynomial S) ≠ 0})
      4 (bettiResidue C) = 0 := by
  have hv := betti_support hs m a b h C
  have eq : complexOpen (divisor hs).complement =
      {z : Points | MvPolynomial.aeval z.val.rep (polynomial S) ≠ 0} := by
    rw [complement]
    exact Set.ext fun z => complex_patch z (homogeneous S)
  rwa [bettiRes,eq] at hv

theorem common_denominator (u v : Base) :
    ∃ S a b : Poly, S ≠ 0 ∧ u = frac S 1 a ∧ v = frac S 1 b := by
  obtain ⟨p,q,hq,rfl⟩ := IsFractionRing.div_surjective Poly u
  obtain ⟨r,s,hs,rfl⟩ := IsFractionRing.div_surjective Poly v
  replace hq := nonZeroDivisors.ne_zero hq
  replace hs := nonZeroDivisors.ne_zero hs
  have hq' : algebraMap Poly Base q ≠ 0 := (map_ne_zero_iff _
    (IsFractionRing.injective Poly Base)).mpr hq
  have hs' : algebraMap Poly Base s ≠ 0 := (map_ne_zero_iff _
    (IsFractionRing.injective Poly Base)).mpr hs
  refine ⟨q*s,p*s,r*q,mul_ne_zero hq hs,?_,?_⟩ <;>
    rw [frac,pow_one,map_mul,map_mul] <;> field_simp

theorem explicit_criterion :
    Solvable ↔ ∃ (S : Poly) (hs : S ≠ 0), (divisor hs).restriction 4 residue = 0 := by
  constructor
  · rintro ⟨u,v,huv⟩
    obtain ⟨S,a,b,hs,rfl,rfl⟩ := common_denominator u v
    exact ⟨S,hs,support hs 1 a b huv⟩
  · rintro ⟨S,hs,hv⟩
    exact cartier_criterion.mpr ⟨_,hv⟩

theorem explicit_betti_criterion (C : DeRhamComparison) :
    Solvable ↔ ∃ (S : Poly) (hs : S ≠ 0), bettiRes (divisor hs).complement (bettiResidue C) = 0 :=
  explicit_criterion.trans (exists_congr fun _ => exists_congr fun hs =>
    (compare_cartier C (divisor hs) residue).symm)

end EllipticPoints.Explicit

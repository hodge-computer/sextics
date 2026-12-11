import HodgeComputer.Sextic
import HodgeComputer.Constructions.FermatCover.ConicResidue
import HodgeComputer.Constructions.FermatCover.CoverDeck
import HodgeComputer.Constructions.FermatCover.CoverQuotientCompatibility
import HodgeComputer.Constructions.ResidueCalculus.FiniteResidueClearing
import HodgeComputer.Constructions.ResidueCalculus.HomogeneousCertificate
import HodgeComputer.Constructions.ResidueCalculus.ResiduePiolaPullback

/-!
Target- and coupling-parameterized certificate assembly for the Fermat-cover
and moving-conic construction.

Given a coupling `c : Coupling` (`Coupling.split` or `Coupling.paired`), a
conic seed `p : Seed.ConicSeed c`, a homogeneous degree-6 target `A`, a
companion polynomial `C`, a quotient polynomial `B`, and a trace-zero element
`t` of `CommonCoverFunctionField c` satisfying the cover-source and
normal-partial bindings, `certificate_of_source_pair` produces
`HodgeComputer.HasCertificate (physicalSextic c) 1 A`.

The Fermat-cover and moving-conic construction is due to `fqlx` (with OpenAI
ChatGPT assistance); the target-parameterized assembly and additional trace
characters were prepared for `benediamond` (with OpenAI Codex assistance); and
the paired-coupling specialization was adapted for `DiamondJM` (with Claude
Code assistance).
-/

noncomputable section

namespace FermatCover

open ResidueCalculus FermatCover.Conic FermatCover.Seed MvPolynomial
open scoped BigOperators

attribute [local instance] fermatCurve_adjoinRoot_isDomain fermat_base_charZero
attribute [local instance] physicalCoordinateRing_isDomain genericCommonCoverRing_isDomain
attribute [local instance] quotient_adjoinRoot_isDomain quotient_charZero
attribute [local instance] commonCoverFunctionField_finite

local instance generalizedCover_intPhysicalAlgebra (c : Coupling) :
    Algebra ℤ (PhysicalFunctionField c) := Ring.toIntAlgebra _
local instance generalizedCover_intCommonAlgebra (c : Coupling) :
    Algebra ℤ (CommonCoverFunctionField c) := Ring.toIntAlgebra _
local instance generalizedCover_intQuotientAlgebra (c : Coupling) :
    Algebra ℤ (GenericQuotientField c) := Ring.toIntAlgebra _

local instance generalizedCover_physicalCharZero (c : Coupling) :
    CharZero (PhysicalFunctionField c) :=
  charZero_of_injective_ringHom (f := algebraMap ℂ (PhysicalFunctionField c))
    (algebraMap ℂ (PhysicalFunctionField c)).injective

local instance generalizedCover_commonCharZero (c : Coupling) :
    CharZero (CommonCoverFunctionField c) :=
  charZero_of_injective_ringHom (f := algebraMap ℂ (CommonCoverFunctionField c))
    (algebraMap ℂ (CommonCoverFunctionField c)).injective

/-- The distinguished normal derivative of `physicalSextic c` in its function field. -/
def physicalNormal (c : Coupling) : PhysicalFunctionField c :=
  physicalResidueMap c (integerPartial 0 (physicalSextic c))

/-- The normalized residue source `(A_0 g - A g_0) / g^2` for a physical numerator `A`. -/
def normalSource (c : Coupling) (A : HodgeComputer.Sextic.Poly) : PhysicalFunctionField c :=
  (physicalResidueMap c (integerPartial 0 A) * physicalNormal c -
    physicalResidueMap c A *
      physicalResidueMap c (integerPartial 0 (integerPartial 0 (physicalSextic c)))) /
        physicalNormal c ^ 2

theorem trace_difference (c : Coupling) (r s : PhysicalFunctionField c)
    (t : CommonCoverFunctionField c)
    (ht : Algebra.normalizedTrace (PhysicalFunctionField c) (CommonCoverFunctionField c) t = 0) :
    Algebra.normalizedTrace (PhysicalFunctionField c) (CommonCoverFunctionField c)
      (algebraMap (PhysicalFunctionField c) (CommonCoverFunctionField c) r -
        algebraMap (PhysicalFunctionField c) (CommonCoverFunctionField c) s * t) = r :=
  normalizedTrace_deck_difference t ht r s

/-- Build a degree-6 `q = 1` certificate for `physicalSextic c` and target `A`
from a conic seed `p`, quotient source `B`, companion `C`, and trace-zero
correction `t`. -/
theorem certificate_of_source_pair {c : Coupling} (p : ConicSeed c)
    (A C : HodgeComputer.Sextic.Poly)
    (B : MvPolynomial (Fin 5) (FermatCoefficientField ℂ))
    (t : CommonCoverFunctionField c)
    (hA : A.IsHomogeneous 6)
    (ht : Algebra.normalizedTrace (PhysicalFunctionField c) (CommonCoverFunctionField c) t = 0)
    (hsource : (actualCoverJacobian c).det *
        quotientCoverFieldMap c
          (quotientResidueMap (genericBaseAlpha ℂ) (genericSecond ℂ c) B) =
      physicalCoverFieldMap c (physicalResidueMap c A) -
        physicalCoverFieldMap c (physicalResidueMap c C) * t)
    (hpartial : (actualCoverJacobian c).det *
        quotientCoverFieldMap c
          (quotientResidueMap (genericBaseAlpha ℂ) (genericSecond ℂ c) (integerPartial 0 B)) =
      physicalCoverFieldMap c (physicalResidueMap c (integerPartial 0 A)) -
        physicalCoverFieldMap c (physicalResidueMap c (integerPartial 0 C)) * t) :
    HodgeComputer.HasCertificate (physicalSextic c) 1 A := by
  let ρq := quotientResidueMap (genericBaseAlpha ℂ) (genericSecond ℂ c)
  let G := weightedHypersurface (genericBaseAlpha ℂ) (genericSecond ℂ c)
  let ρp := physicalResidueMap c
  obtain ⟨wq, hq⟩ := conic_target_residue_solution p B
  let gq := ρq (integerPartial 0 G)
  let rq := (ρq (integerPartial 0 B) * gq - ρq B * ρq (integerPartial 0 (integerPartial 0 G))) / gq ^ 2
  have hq' : rq + residueDivergence
      (quotientTangent (genericBaseAlpha ℂ) (genericSecond ℂ c)) gq wq = 0 := by
    have hq_eq : residueDivergence (quotientTangent (genericBaseAlpha ℂ) (genericSecond ℂ c)) gq wq =
        -(ρq (integerPartial 0 B) / gq -
          ρq B * ρq (integerPartial 0 (integerPartial 0 G)) / gq ^ 2) := hq
    rw [hq_eq]
    dsimp [rq, gq]
    field_simp [quotient_normal_ne_zero (genericBaseAlpha ℂ) (genericSecond ℂ c)]
    ring
  let w : Fin 5 → CommonCoverFunctionField c :=
    Fin.lastCases 0 (fun i => quotientCoverFieldMap c (wq i))
  let v : Fin 5 → CommonCoverFunctionField c :=
    fun i => (actualCoverJacobian c).det * ((inverseCoverJacobian c).mulVec w) i
  have hmap : quotientCoverFieldMap c rq +
      residueDivergence (coverQuotientTangent c) (quotientCoverFieldMap c gq) w = 0 := by
    have hcomp := residueDivergence_map (quotientCoverFieldMap c)
      (quotientTangent (genericBaseAlpha ℂ) (genericSecond ℂ c))
      (fun i : Fin 4 => coverQuotientTangent c i.castSucc)
      (coverQuotientTangent_compatible c) gq wq
    have hzero := residueDivergence_append_zero (coverQuotientTangent c)
      (quotientCoverFieldMap c gq) (fun i => quotientCoverFieldMap c (wq i))
    have hsum := congrArg (quotientCoverFieldMap c) hq'
    rw [map_add, map_zero, ← hcomp, ← hzero] at hsum
    exact hsum
  have hp := residue_solution_piola_pullback (coverPhysicalTangent c) (coverQuotientTangent c)
    (actualCoverJacobian c) (inverseCoverJacobian c)
    (actualCoverJacobian_mul_inverse c) (inverseCoverJacobian_mul_actual c)
    (actualCoverJacobian_det_ne_zero c) (coverQuotientTangent_apply c)
    (actualCoverJacobian_mixed c)
    (quotientCoverFieldMap c gq) (quotientCoverFieldMap c rq) w hmap
  have hs : (actualCoverJacobian c).det * quotientCoverFieldMap c rq =
      physicalCoverFieldMap c (normalSource c A) -
        physicalCoverFieldMap c (normalSource c C) * t := by
    dsimp only [rq, gq, normalSource, physicalNormal]
    simp only [map_div₀, map_sub, map_mul, map_pow]
    rw [cover_normal_binding c, cover_second_normal_binding c]
    calc
      _ = (((actualCoverJacobian c).det * quotientCoverFieldMap c (ρq (integerPartial 0 B))) *
          physicalCoverFieldMap c (ρp (integerPartial 0 (physicalSextic c))) -
          ((actualCoverJacobian c).det * quotientCoverFieldMap c (ρq B)) *
          physicalCoverFieldMap c (ρp (integerPartial 0 (integerPartial 0 (physicalSextic c))))) /
          physicalCoverFieldMap c (ρp (integerPartial 0 (physicalSextic c))) ^ 2 := by ring
      _ = _ := by rw [hpartial, hsource]; ring
  have hg : quotientCoverFieldMap c gq = physicalCoverFieldMap c (physicalNormal c) :=
    cover_normal_binding c
  rw [hs, hg] at hp
  have hi : (Complex.I : ℂ) ^ 6 = -1 := by
    rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, Complex.I_sq]
    norm_num
  have heq :
      algebraMap (PhysicalFunctionField c) (CommonCoverFunctionField c) (normalSource c A) -
      algebraMap (PhysicalFunctionField c) (CommonCoverFunctionField c) (normalSource c C) * t +
      ∑ i, (extendFiniteDerivation (L := CommonCoverFunctionField c) (physicalTangent c i) (v i) -
        v i * extendFiniteDerivation (L := CommonCoverFunctionField c) (physicalTangent c i)
          (algebraMap (PhysicalFunctionField c) (CommonCoverFunctionField c) (physicalNormal c)) /
            algebraMap (PhysicalFunctionField c) (CommonCoverFunctionField c) (physicalNormal c)) = 0 := by
    change physicalCoverFieldMap c (normalSource c A) -
      physicalCoverFieldMap c (normalSource c C) * t +
      ∑ i, (coverPhysicalTangent c i (v i) - v i * coverPhysicalTangent c i
        (physicalCoverFieldMap c (physicalNormal c)) /
          physicalCoverFieldMap c (physicalNormal c)) = 0
    simpa only [residueDivergence, fieldDivergence, Finset.sum_sub_distrib,
      div_eq_mul_inv, Finset.sum_mul] using hp
  obtain ⟨D, N₀, N, Q, _hD, hlegal, hnormal, hdiv, _hdefect⟩ :=
    finite_residue_solution_clearing_value
      (K := PhysicalFunctionField c) (L := CommonCoverFunctionField c)
      (physicalProjection c) (physicalProjection_surjective c)
      (integerPartial 0) (fun i : Fin 5 => integerPartial i.succ)
      (physicalTangent c)
      (fun i => extendFiniteDerivation (L := CommonCoverFunctionField c) (physicalTangent c i))
      (physicalSextic c) A
      (algebraMap (PhysicalFunctionField c) (CommonCoverFunctionField c) (normalSource c A) -
       algebraMap (PhysicalFunctionField c) (CommonCoverFunctionField c) (normalSource c C) * t) v
      (physicalSextic_irreducible c Complex.I hi) (physicalProjection_kernel c)
      (physical_normal_ne_zero c) (fun i => integerPartial_commute i.succ 0 _)
      (physicalTangent_apply c) (fun i x => extendFiniteDerivation_apply (physicalTangent c i) x)
      (trace_difference c (normalSource c A) (normalSource c C) t ht) heq
  apply hasCertificate_of_normalized (physicalSextic c) A D (Fin.cases N₀ N) Q
    (physicalSextic_isHomogeneous c) hA (physicalSextic_irreducible c Complex.I hi).prime hlegal
    ?_ ?_ 0 (physicalSextic_not_dvd_pderiv_zero c)
  · simp only [HodgeTestbed.directional, Fin.sum_univ_succ,
      Fin.cases_zero, Fin.cases_succ, integerPartial, mul_comm] at hnormal ⊢
    exact hnormal
  · simp only [HodgeTestbed.divergenceNumerator, HodgeTestbed.divergence,
      HodgeTestbed.directional, residueDivNum, Fin.sum_univ_succ,
      Fin.cases_zero, Fin.cases_succ, integerPartial, mul_comm] at hdiv ⊢
    exact hdiv

end FermatCover
end

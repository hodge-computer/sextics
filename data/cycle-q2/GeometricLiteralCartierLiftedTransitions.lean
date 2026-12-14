import Proposal.GeometricCartierDeformation
import Proposal.GeometricLiteralSurfaceSmooth

/-!
# Splittings and lifted transition functions on the Cartier cover

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
## Actual smooth rings on the original Cartier cover

The original four Cartier functions are positive-degree polynomials.
Their nonempty principal intersections avoid the cone vertex. The
literal seed Jacobian certificate therefore proves smoothness of each
actual localization used by the original Cartier cochain. The actual
closed rings of F - epsilon B* are compared with those localizations
through the original polynomial-preserving equivalences.

The algebra splittings below are chosen from this proved smoothness,
the genuine reduction, and its already constructed square-zero kernel.
No splitting or Chern/Kodaira--Spencer comparison is assumed.
-/

noncomputable section

namespace CycleQ2LiteralCartierSplittings

open MvPolynomial
open CycleQ2SeedTrace CycleQ2NormalConnecting CycleQ2ConormalJacobian
  CycleQ2GeometricCartierNormalLift CycleQ2LiteralSurfaceSmooth
  CycleQ2LiteralCartierTransitionBinding CycleQ2GeometricSurfaceFirstOrder
  CycleQ2GeometricKernelLocalization

attribute [local instance] CycleQ2LiteralCartierTransitionBinding.cubicSelfModule
  CycleQ2LiteralCartierTransitionBinding.cubicOppositeModule
  CycleQ2LiteralCartierTransitionBinding.cubicCentralScalar
  CycleQ2LiteralCartierTransitionBinding.cubicSmulCommClass
  CycleQ2GeometricSurfaceFirstOrder.reducedAlgebra
  CycleQ2GeometricKernelLocalization.localReductionAlgebra

def coverPolynomial : Fin 4 → WeightedPoly :=
  ![originalG1 57, originalG2, originalF1 57, originalF2]

def polynomialProduct (s : Finset (Fin 4)) : WeightedPoly :=
  ∏ i ∈ s, coverPolynomial i

theorem coverPolynomial_mem (P : Ideal WeightedPoly)
    (hx : ∀ j : Fin 5, X j ∈ P) (i : Fin 4) : coverPolynomial i ∈ P := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have hX (j : Fin 5) : Ideal.Quotient.mk P (X j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hx j)
  fin_cases i <;>
    simp [coverPolynomial, originalG1, originalG2, originalF1, originalF2, hX]

theorem polynomialProduct_relevant (s : Finset (Fin 4)) (hs : s.Nonempty)
    (P : Ideal WeightedPoly) (ht : polynomialProduct s ∉ P) :
    ∃ j : Fin 5, X j ∉ P := by
  by_contra! hx
  apply ht
  obtain ⟨i, hi⟩ := hs
  have hdiv : coverPolynomial i ∣ polynomialProduct s :=
    Finset.dvd_prod_of_mem coverPolynomial hi
  obtain ⟨q, hq⟩ := hdiv
  rw [hq]
  exact P.mul_mem_right q (coverPolynomial_mem P hx i)

theorem polynomialProduct_map (s : Finset (Fin 4)) :
    surfaceQuotient 57 1 (polynomialProduct s) = coverProduct 57 1 s := by
  simp only [polynomialProduct, coverProduct, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  fin_cases i <;> rfl

/-- Smoothness of every nonempty intersection of the original four
Cartier cone opens, with the literal complex parameter 57. -/
theorem coverLocal_smooth (s : Finset (Fin 4)) (hs : s.Nonempty) :
    Algebra.Smooth ℂ (CoverLocal 57 1 s) := by
  change Algebra.Smooth ℂ (Localization.Away (coverProduct 57 1 s))
  rw [← polynomialProduct_map]
  apply coneLocalization_smooth_of_minor_cover (surfaceEquations 57 1) (polynomialProduct s)
  intro P hP hv ht
  have : P.IsPrime := hP
  obtain ⟨j, k, hm⟩ := CycleQ2SeedSurfaceGradient.actual_prime_normal_cover P
    (hv 0) (hv 1) (polynomialProduct_relevant s hs P ht)
  have hjk : j ≠ k := by
    intro he
    subst k
    apply hm
    simp only [CycleQ2SeedSurfaceGradient.actualNormalMinor, Matrix.det_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, sub_self]
    exact P.zero_mem
  let p : Fin 2 → Fin 5 := ![j, k]
  refine ⟨p, ?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [p]
  · simpa only [equationMinor, p, surfaceEquations,
      CycleQ2SeedSurfaceGradient.actualNormalMinor, Matrix.det_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] using hm

def denominator (s : Finset (Fin 4)) : CubicRing := cubicMap (polynomialProduct s)

theorem denominator_binding (s : Finset (Fin 4)) :
    closedEquiv (closedCoordinate (denominator s)) = coverProduct 57 1 s := by
  rw [denominator, closedCoordinate_polynomial, polynomialProduct_map]

abbrev Thick (s : Finset (Fin 4)) := LocalDeformation equation perturbation (denominator s)
abbrev ClosedRing (s : Finset (Fin 4)) := LocalClosed equation perturbation (denominator s)

def closedRingEquiv (s : Finset (Fin 4)) : ClosedRing s ≃+* CoverLocal 57 1 s :=
  localizedClosedEquiv (denominator s) s (denominator_binding s)

theorem closedRingEquiv_polynomial (s : Finset (Fin 4)) (p : WeightedPoly) :
    closedRingEquiv s
      (localClosedPolynomialMap equation perturbation (denominator s) (cubicMap p)) =
      coverPolyMap 57 1 s p :=
  localizedClosedEquiv_polynomial (denominator s) s (denominator_binding s) p

/-- The original ring comparison preserves the actual complex constants. -/
def closedRingAlgEquiv (s : Finset (Fin 4)) : ClosedRing s ≃ₐ[ℂ] CoverLocal 57 1 s where
  __ := closedRingEquiv s
  commutes' z := by
    exact closedRingEquiv_polynomial s (C z)

theorem closedRing_formallySmooth (s : Finset (Fin 4)) (hs : s.Nonempty) :
    Algebra.FormallySmooth ℂ (ClosedRing s) := by
  have : Algebra.Smooth ℂ (CoverLocal 57 1 s) := coverLocal_smooth s hs
  exact Algebra.FormallySmooth.of_equiv (closedRingAlgEquiv s).symm

local instance complexReductionTower (s : Finset (Fin 4)) :
    IsScalarTower ℂ (Thick s) (ClosedRing s) := by
  apply IsScalarTower.of_algebraMap_eq
  intro z
  change algebraMap ℂ (ClosedRing s) z =
    localReduction (Deformation equation perturbation) (Closed equation)
      (deformationCoordinate equation perturbation (denominator s))
        (algebraMap ℂ (Thick s) z)
  rw [IsScalarTower.algebraMap_apply ℂ (Deformation equation perturbation) (Thick s),
    localReduction_base]
  rfl

/-- The genuine localized epsilon kernel, with its original coefficient action. -/
def kernelEquiv (s : Finset (Fin 4)) :
    ClosedRing s ≃ₗ[Thick s] RingHom.ker (algebraMap (Thick s) (ClosedRing s)) :=
  localKernelEquiv equation perturbation (denominator s) equation_regular

theorem reduction_surjective (s : Finset (Fin 4)) :
    Function.Surjective (algebraMap (Thick s) (ClosedRing s)) :=
  localReduction_surjective (Deformation equation perturbation) (Closed equation)
    (CycleQ2GeometricSurfaceFirstOrder.reduction_surjective equation perturbation)
    (deformationCoordinate equation perturbation (denominator s))

/-- A constructed complex-algebra splitting of the actual ambient-test
deformation on every nonempty original Cartier intersection. -/
def splitting (s : Finset (Fin 4)) (hs : s.Nonempty) : ClosedRing s →ₐ[ℂ] Thick s := by
  have : Algebra.FormallySmooth ℂ (ClosedRing s) := closedRing_formallySmooth s hs
  exact CycleQ2GeometricSquareZeroSplittings.smoothSplitting
    (K := ℂ) (kernelEquiv s) (reduction_surjective s)

theorem splitting_reduction (s : Finset (Fin 4)) (hs : s.Nonempty)
    (x : ClosedRing s) :
    algebraMap (Thick s) (ClosedRing s) (splitting s hs x) = x := by
  have : Algebra.FormallySmooth ℂ (ClosedRing s) := closedRing_formallySmooth s hs
  exact CycleQ2GeometricSquareZeroSplittings.reduction_smoothSplitting
    (K := ℂ) (kernelEquiv s) (reduction_surjective s) x

end CycleQ2LiteralCartierSplittings

end

/-!
## Compatible overlap extensions of the original Cartier-cover splittings

Restriction maps below are the actual localization maps of the original
ambient-test deformation and its actual reduction. A singleton splitting
extends to an intersection by the localization universal property. Its
new denominators are units because their reductions are units and the
actual reduction kernel is square zero. The extension is unique on the
original closed numerators, and commutes with further restriction.
-/

noncomputable section

namespace CycleQ2LiteralCartierOverlapSplittings

open MvPolynomial
open CycleQ2SeedTrace CycleQ2NormalConnecting
open CycleQ2LiteralCartierTransitionBinding CycleQ2GeometricSurfaceFirstOrder
  CycleQ2GeometricKernelLocalization CycleQ2LiteralCartierSplittings

attribute [local instance] CycleQ2LiteralCartierTransitionBinding.cubicSelfModule
  CycleQ2LiteralCartierTransitionBinding.cubicOppositeModule
  CycleQ2LiteralCartierTransitionBinding.cubicCentralScalar
  CycleQ2LiteralCartierTransitionBinding.cubicSmulCommClass
  CycleQ2GeometricSurfaceFirstOrder.reducedAlgebra
  CycleQ2GeometricKernelLocalization.localReductionAlgebra
  CycleQ2LiteralCartierSplittings.complexReductionTower

abbrev ThickBase : Type := Deformation equation perturbation
abbrev ClosedBase : Type := Closed equation

local instance baseReductionAlgebra : Algebra ThickBase ClosedBase :=
  CycleQ2GeometricSurfaceFirstOrder.reducedAlgebra equation perturbation

abbrev thickDenominator (s : Finset (Fin 4)) : ThickBase :=
  deformationCoordinate equation perturbation (denominator s)

abbrev closedDenominator (s : Finset (Fin 4)) : ClosedBase :=
  @Algebra.algebraMap ThickBase ClosedBase
    (inferInstance : CommSemiring ThickBase) (inferInstance : Semiring ClosedBase)
    baseReductionAlgebra (thickDenominator s)

def polynomialToThick : WeightedPoly →+* ThickBase :=
  (Algebra.algebraMap CubicRing ThickBase).comp cubicMap

theorem thickDenominator_divides {s t : Finset (Fin 4)} (hst : s ⊆ t) :
    thickDenominator s ∣ thickDenominator t :=
  map_dvd polynomialToThick (Finset.prod_dvd_prod_of_subset s t coverPolynomial hst)

theorem closedDenominator_divides {s t : Finset (Fin 4)} (hst : s ⊆ t) :
    closedDenominator s ∣ closedDenominator t :=
  map_dvd (@Algebra.algebraMap ThickBase ClosedBase
    (inferInstance : CommSemiring ThickBase) (inferInstance : Semiring ClosedBase)
    baseReductionAlgebra) (thickDenominator_divides hst)

def thickRestrictionOverBase {s t : Finset (Fin 4)} (hst : s ⊆ t) :
    Thick s →ₐ[ThickBase] Thick t :=
  CycleQ2GeometricKernelLocalization.thickRestriction ThickBase
    (thickDenominator_divides hst)

def thickRestriction {s t : Finset (Fin 4)} (hst : s ⊆ t) :
    Thick s →ₐ[ℂ] Thick t := (thickRestrictionOverBase hst).restrictScalars ℂ

theorem thickRestriction_base {s t : Finset (Fin 4)} (hst : s ⊆ t) (z : ThickBase) :
    thickRestriction hst (@Algebra.algebraMap ThickBase (Thick s)
      (inferInstance : CommSemiring ThickBase) (inferInstance : Semiring (Thick s))
      inferInstance z) =
      @Algebra.algebraMap ThickBase (Thick t)
      (inferInstance : CommSemiring ThickBase) (inferInstance : Semiring (Thick t))
      inferInstance z :=
  (thickRestrictionOverBase hst).commutes z

def closedRestrictionOverBase {s t : Finset (Fin 4)} (hst : s ⊆ t) :
    ClosedRing s →ₐ[ClosedBase] ClosedRing t :=
  CycleQ2GeometricKernelLocalization.closedRestriction ThickBase ClosedBase
    (thickDenominator_divides hst)

def closedRestriction {s t : Finset (Fin 4)} (hst : s ⊆ t) :
    ClosedRing s →ₐ[ℂ] ClosedRing t := (closedRestrictionOverBase hst).restrictScalars ℂ

theorem closedRestriction_base {s t : Finset (Fin 4)} (hst : s ⊆ t) (z : ClosedBase) :
    closedRestriction hst (Algebra.algebraMap ClosedBase (ClosedRing s) z) =
      Algebra.algebraMap ClosedBase (ClosedRing t) z :=
  (closedRestrictionOverBase hst).commutes z

def reductionMap (s : Finset (Fin 4)) : Thick s →ₐ[ℂ] ClosedRing s :=
  IsScalarTower.toAlgHom ℂ (Thick s) (ClosedRing s)

theorem reductionMap_base (s : Finset (Fin 4)) (z : ThickBase) :
    reductionMap s (@Algebra.algebraMap ThickBase (Thick s)
      (inferInstance : CommSemiring ThickBase) (inferInstance : Semiring (Thick s))
      inferInstance z) =
      Algebra.algebraMap ClosedBase (ClosedRing s) (@Algebra.algebraMap ThickBase ClosedBase
    (inferInstance : CommSemiring ThickBase) (inferInstance : Semiring ClosedBase)
    baseReductionAlgebra z) :=
  localReduction_base ThickBase ClosedBase (thickDenominator s) z

theorem reductionMap_restriction {s t : Finset (Fin 4)} (hst : s ⊆ t)
    (z : Thick s) :
    closedRestriction hst (reductionMap s z) = reductionMap t (thickRestriction hst z) := by
  have h : (closedRestriction hst).toRingHom.comp (reductionMap s).toRingHom =
      (reductionMap t).toRingHom.comp (thickRestriction hst).toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (thickDenominator s))
    apply RingHom.ext
    intro x
    change closedRestriction hst (reductionMap s _) =
      reductionMap t (thickRestriction hst _)
    rw [reductionMap_base, thickRestriction_base, reductionMap_base, closedRestriction_base]
  exact RingHom.congr_fun h z

theorem thickRestriction_comp {s t u : Finset (Fin 4)} (hst : s ⊆ t) (htu : t ⊆ u)
    (z : Thick s) :
    thickRestriction htu (thickRestriction hst z) = thickRestriction (hst.trans htu) z := by
  have h : (thickRestriction htu).comp (thickRestriction hst) =
      thickRestriction (hst.trans htu) := by
    apply AlgHom.coe_ringHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers (thickDenominator s))
    apply RingHom.ext
    intro x
    change thickRestriction htu (thickRestriction hst _) =
      thickRestriction (hst.trans htu) _
    rw [thickRestriction_base, thickRestriction_base, thickRestriction_base]
  exact AlgHom.congr_fun h z

/-- A unit of the actual closed intersection lifts to a unit in its
actual ambient-test thickening; the proof uses the genuine square-zero kernel. -/
theorem isUnit_of_reduction (s : Finset (Fin 4)) (z : Thick s)
    (hz : IsUnit (reductionMap s z)) : IsUnit z := by
  obtain ⟨u, hu⟩ := hz
  obtain ⟨b, hb⟩ := CycleQ2LiteralCartierSplittings.reduction_surjective s
    (↑(u⁻¹) : ClosedRing s)
  have hkernel : Algebra.algebraMap (Thick s) (ClosedRing s) (z * b - 1) = 0 := by
    rw [map_sub, map_mul, map_one, hb]
    change reductionMap s z * (↑(u⁻¹) : ClosedRing s) - 1 = 0
    rw [← hu, Units.mul_inv, sub_self]
  have hn : IsNilpotent (z * b - 1) := by
    refine ⟨2, ?_⟩
    rw [pow_two]
    exact CycleQ2GeometricSquareZeroSplittings.kernel_mul_zero
      (CycleQ2LiteralCartierSplittings.kernelEquiv s) _ _ hkernel hkernel
  have hp : IsUnit (z * b) := by
    have h := hn.isUnit_add_left_of_commute
      (isUnit_one : IsUnit (1 : Thick s)) (Commute.all _ _)
    have he : (1 : Thick s) + (z * b - 1) = z * b := by ring
    rwa [he] at h
  exact isUnit_of_mul_isUnit_left hp

/-- The original singleton/intersection splitting, restricted on its
deformed side, before extending its closed side to a larger intersection. -/
def splittingBase {s t : Finset (Fin 4)} (hs : s.Nonempty) (hst : s ⊆ t) :
    ClosedBase →ₐ[ℂ] Thick t :=
  (thickRestriction hst).comp ((CycleQ2LiteralCartierSplittings.splitting s hs).comp
    (IsScalarTower.toAlgHom ℂ ClosedBase (ClosedRing s)))

theorem splittingBase_reduction {s t : Finset (Fin 4)} (hs : s.Nonempty)
    (hst : s ⊆ t) (z : ClosedBase) :
    reductionMap t (splittingBase hs hst z) = Algebra.algebraMap ClosedBase (ClosedRing t) z := by
  change reductionMap t (thickRestriction hst
    (CycleQ2LiteralCartierSplittings.splitting s hs
      (Algebra.algebraMap ClosedBase (ClosedRing s) z))) = _
  rw [← reductionMap_restriction]
  change closedRestriction hst (Algebra.algebraMap (Thick s) (ClosedRing s)
    (CycleQ2LiteralCartierSplittings.splitting s hs
      (Algebra.algebraMap ClosedBase (ClosedRing s) z))) = _
  rw [CycleQ2LiteralCartierSplittings.splitting_reduction, closedRestriction_base]

theorem splittingBase_denominator_unit {s t : Finset (Fin 4)} (hs : s.Nonempty)
    (hst : s ⊆ t) : IsUnit (splittingBase hs hst (closedDenominator t)) := by
  apply isUnit_of_reduction
  rw [splittingBase_reduction]
  exact IsLocalization.Away.algebraMap_isUnit (closedDenominator t)

/-- The canonical overlap extension of the already chosen original splitting. -/
def overlapSplitting {s t : Finset (Fin 4)} (hs : s.Nonempty) (hst : s ⊆ t) :
    ClosedRing t →ₐ[ℂ] Thick t where
  __ := IsLocalization.Away.lift (S := ClosedRing t) (g := (splittingBase hs hst).toRingHom)
    (closedDenominator t) (splittingBase_denominator_unit hs hst)
  commutes' z := by
    rw [IsScalarTower.algebraMap_apply ℂ ClosedBase (ClosedRing t)]
    change IsLocalization.Away.lift (S := ClosedRing t)
      (g := (splittingBase hs hst).toRingHom) (closedDenominator t)
      (splittingBase_denominator_unit hs hst)
        (Algebra.algebraMap ClosedBase (ClosedRing t) (Algebra.algebraMap ℂ ClosedBase z)) = _
    rw [IsLocalization.Away.lift_eq]
    exact (splittingBase hs hst).commutes z

theorem overlapSplitting_base {s t : Finset (Fin 4)} (hs : s.Nonempty)
    (hst : s ⊆ t) (z : ClosedBase) :
    overlapSplitting hs hst (Algebra.algebraMap ClosedBase (ClosedRing t) z) =
      splittingBase hs hst z :=
  IsLocalization.Away.lift_eq (closedDenominator t)
    (splittingBase_denominator_unit hs hst) z

theorem overlapSplitting_reduction {s t : Finset (Fin 4)} (hs : s.Nonempty)
    (hst : s ⊆ t) (x : ClosedRing t) :
    reductionMap t (overlapSplitting hs hst x) = x := by
  have h : (reductionMap t).comp (overlapSplitting hs hst) = AlgHom.id ℂ (ClosedRing t) := by
    apply AlgHom.coe_ringHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers (closedDenominator t))
    apply RingHom.ext
    intro z
    change reductionMap t (overlapSplitting hs hst _) = _
    rw [overlapSplitting_base, splittingBase_reduction]
    rfl
  exact AlgHom.congr_fun h x

/-- Extending the same original splitting commutes with each further localization. -/
theorem overlapSplitting_restrict {s t u : Finset (Fin 4)} (hs : s.Nonempty)
    (hst : s ⊆ t) (htu : t ⊆ u) (x : ClosedRing t) :
    thickRestriction htu (overlapSplitting hs hst x) =
      overlapSplitting hs (hst.trans htu) (closedRestriction htu x) := by
  have h : (thickRestriction htu).comp (overlapSplitting hs hst) =
      (overlapSplitting hs (hst.trans htu)).comp (closedRestriction htu) := by
    apply AlgHom.coe_ringHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers (closedDenominator t))
    apply RingHom.ext
    intro z
    change thickRestriction htu (overlapSplitting hs hst _) =
      overlapSplitting hs (hst.trans htu) (closedRestriction htu _)
    rw [overlapSplitting_base, closedRestriction_base, overlapSplitting_base]
    change thickRestriction htu (thickRestriction hst _) =
      thickRestriction (hst.trans htu) _
    exact thickRestriction_comp hst htu _
  exact AlgHom.congr_fun h x

end CycleQ2LiteralCartierOverlapSplittings

end

/-!
## Actual splitting differences on the literal original Cartier cover

The four singleton splittings are constructed from the proved smoothness
of the original literal r=57 localizations. On every overlap they are
extended by the genuine localization maps of F - epsilon B*. Their
normalized differences are actual complex derivations of the original
closed rings. The derivations commute with restriction and obey the
Cech cocycle equation with the explicit sign sigma_j - sigma_i.

These are cone-ring representatives. This file does not identify them
with a projective Kodaira--Spencer or Hodge class.
-/

noncomputable section

namespace CycleQ2LiteralCartierKodairaSpencer

open CycleQ2LiteralCartierTransitionBinding CycleQ2GeometricSurfaceFirstOrder
  CycleQ2LiteralCartierSplittings CycleQ2LiteralCartierOverlapSplittings
  CycleQ2GeometricSquareZeroSplittings

attribute [local instance] CycleQ2LiteralCartierTransitionBinding.cubicSelfModule
  CycleQ2LiteralCartierTransitionBinding.cubicOppositeModule
  CycleQ2LiteralCartierTransitionBinding.cubicCentralScalar
  CycleQ2LiteralCartierTransitionBinding.cubicSmulCommClass
  CycleQ2GeometricSurfaceFirstOrder.reducedAlgebra
  CycleQ2GeometricKernelLocalization.localReductionAlgebra
  CycleQ2LiteralCartierSplittings.complexReductionTower
  CycleQ2LiteralCartierOverlapSplittings.baseReductionAlgebra

/-- The original faithful epsilon normalization commutes with the actual
restriction maps of both the deformed and the closed intersection. -/
theorem epsilon_restriction {s t : Finset (Fin 4)} (hst : s ⊆ t)
    (x : ClosedRing s) :
    thickRestriction hst (epsilon (kernelEquiv s) x) =
      epsilon (kernelEquiv t) (closedRestriction hst x) := by
  change thickRestriction hst ((kernelEquiv s) x).val =
    ((kernelEquiv t) (closedRestriction hst x)).val
  unfold CycleQ2LiteralCartierOverlapSplittings.thickRestriction
    CycleQ2LiteralCartierOverlapSplittings.thickRestrictionOverBase
    CycleQ2LiteralCartierOverlapSplittings.closedRestriction
    CycleQ2LiteralCartierOverlapSplittings.closedRestrictionOverBase
    CycleQ2LiteralCartierSplittings.kernelEquiv
    CycleQ2GeometricSurfaceFirstOrder.localKernelEquiv
  let e0 : ClosedBase ≃ₗ[ThickBase] RingHom.ker
      (@algebraMap ThickBase ClosedBase (inferInstance : CommSemiring ThickBase)
        (inferInstance : Semiring ClosedBase) baseReductionAlgebra) :=
    kernelEquivOverDeformation equation perturbation equation_regular
  have h := @CycleQ2GeometricKernelLocalization.localizedKernelEquiv_restriction
    ThickBase ClosedBase (inferInstance : CommRing ThickBase)
    (inferInstance : CommRing ClosedBase) baseReductionAlgebra e0
    (thickDenominator s) (thickDenominator t) (thickDenominator_divides hst) x
  set_option backward.isDefEq.respectTransparency true in
    exact h

/-- Extend the same chosen singleton splitting to each overlap containing it. -/
def splittingOn (i : Fin 4) (s : Finset (Fin 4)) (hi : i ∈ s) :
    ClosedRing s →ₐ[ℂ] Thick s :=
  overlapSplitting (s := {i}) (by simp) (by simpa only [Finset.singleton_subset_iff] using hi)

theorem splittingOn_reduction (i : Fin 4) (s : Finset (Fin 4)) (hi : i ∈ s)
    (x : ClosedRing s) :
    algebraMap (Thick s) (ClosedRing s) (splittingOn i s hi x) = x :=
  overlapSplitting_reduction (s := {i}) (by simp)
    (by simpa only [Finset.singleton_subset_iff] using hi) x

theorem splittingOn_restrict (i : Fin 4) {s t : Finset (Fin 4)} (hst : s ⊆ t)
    (hi : i ∈ s) (x : ClosedRing s) :
    thickRestriction hst (splittingOn i s hi x) =
      splittingOn i t (hst hi) (closedRestriction hst x) :=
  overlapSplitting_restrict (s := {i}) (by simp)
    (by simpa only [Finset.singleton_subset_iff] using hi) hst x

/-- The genuine epsilon coefficient of sigma_j - sigma_i. No derivation
on the ambient polynomial ring is asserted to descend to the surface. -/
def kodairaSpencer (s : Finset (Fin 4)) (i j : Fin 4) (hi : i ∈ s) (hj : j ∈ s) :
    Derivation ℂ (ClosedRing s) (ClosedRing s) :=
  difference (kernelEquiv s) (splittingOn i s hi) (splittingOn j s hj)
    (splittingOn_reduction i s hi) (splittingOn_reduction j s hj)

theorem epsilon_kodairaSpencer (s : Finset (Fin 4)) (i j : Fin 4)
    (hi : i ∈ s) (hj : j ∈ s) (x : ClosedRing s) :
    epsilon (kernelEquiv s) (kodairaSpencer s i j hi hj x) =
      splittingOn j s hj x - splittingOn i s hi x :=
  epsilon_difference _ _ _ _ _ _

/-- The actual normalized derivations agree after restriction. -/
theorem kodairaSpencer_restrict {s t : Finset (Fin 4)} (hst : s ⊆ t)
    (i j : Fin 4) (hi : i ∈ s) (hj : j ∈ s) (x : ClosedRing s) :
    closedRestriction hst (kodairaSpencer s i j hi hj x) =
      kodairaSpencer t i j (hst hi) (hst hj) (closedRestriction hst x) := by
  apply epsilon_injective (kernelEquiv t)
  rw [← epsilon_restriction, epsilon_kodairaSpencer, map_sub,
    splittingOn_restrict, splittingOn_restrict, epsilon_kodairaSpencer]

/-- The Cech law uses the actual original epsilon identification on
all three splitting differences. -/
theorem kodairaSpencer_trans (s : Finset (Fin 4)) (i j k : Fin 4)
    (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s) :
    kodairaSpencer s i k hi hk =
      kodairaSpencer s i j hi hj + kodairaSpencer s j k hj hk :=
  difference_trans _ _ _ _ _ _ _

theorem kodairaSpencer_self (s : Finset (Fin 4)) (i : Fin 4) (hi : i ∈ s) :
    kodairaSpencer s i i hi hi = 0 := by
  ext x
  apply epsilon_injective (kernelEquiv s)
  rw [epsilon_kodairaSpencer, sub_self]
  exact (map_zero _).symm

theorem kodairaSpencer_reverse (s : Finset (Fin 4)) (i j : Fin 4)
    (hi : i ∈ s) (hj : j ∈ s) :
    kodairaSpencer s j i hj hi = -kodairaSpencer s i j hi hj := by
  have h := kodairaSpencer_trans s i j i hi hj hi
  rw [kodairaSpencer_self] at h
  exact eq_neg_of_add_eq_zero_right h.symm

end CycleQ2LiteralCartierKodairaSpencer

end

/-!
## The two original Cartier defect faces with constructed splittings

All units and splittings below belong to the actual literal r=57
localizations of F - epsilon B*. The two nonzero original Cartier
faces are expressed as the sum of actual unit-correction terms and
contraction of the actual splitting difference with universal dlog.
The closed-ring comparison retains the original polynomial coordinates
and the already proved sign of the original Cartier obstruction.

These are cone-ring two-face identities. Their projective normalization,
assembly into a global Chern/KS cup class, and Hodge comparison are
separate obligations.
-/

noncomputable section

namespace CycleQ2LiteralCartierAtiyahFaces

open CycleQ2SeedTrace CycleQ2NormalConnecting CycleQ2GeometricCartierNormalLift
  CycleQ2LiteralCartierTransitionBinding CycleQ2GeometricSurfaceFirstOrder
  CycleQ2LiteralCartierSplittings CycleQ2LiteralCartierOverlapSplittings
  CycleQ2LiteralCartierKodairaSpencer CycleQ2GeometricSquareZeroSplittings
  CycleQ2GeometricCartierTransitionUnits

attribute [local instance] CycleQ2LiteralCartierTransitionBinding.cubicSelfModule
  CycleQ2LiteralCartierTransitionBinding.cubicOppositeModule
  CycleQ2LiteralCartierTransitionBinding.cubicCentralScalar
  CycleQ2LiteralCartierTransitionBinding.cubicSmulCommClass
  CycleQ2GeometricSurfaceFirstOrder.reducedAlgebra
  CycleQ2GeometricKernelLocalization.localReductionAlgebra
  CycleQ2LiteralCartierSplittings.complexReductionTower
  CycleQ2LiteralCartierOverlapSplittings.baseReductionAlgebra

def polynomialMap (s : Finset (Fin 4)) : WeightedPoly →+* Thick s :=
  (localPolynomialMap equation perturbation (denominator s)).comp cubicMap

theorem polynomialMap_cover_isUnit (s : Finset (Fin 4)) (i : Fin 4) (hi : i ∈ s) :
    IsUnit (polynomialMap s (coverPolynomial i)) := by
  exact IsLocalization.Away.isUnit_of_dvd (S := Thick s) (thickDenominator s)
    (map_dvd polynomialToThick (Finset.dvd_prod_of_mem coverPolynomial hi))

def perturbationSection (s : Finset (Fin 4)) : ClosedRing s :=
  localClosedPolynomialMap equation perturbation (denominator s) perturbation

theorem perturbationSection_binding (s : Finset (Fin 4)) :
    closedRingEquiv s (perturbationSection s) = coverPolyMap 57 1 s derivativeA :=
  closedRingEquiv_polynomial s derivativeA

theorem actual_factorization (s : Finset (Fin 4)) :
    polynomialMap s (originalF1 57) * polynomialMap s (originalG1 57) +
      polynomialMap s originalF2 * polynomialMap s originalG2 =
        epsilon (kernelEquiv s) (perturbationSection s) :=
  local_factored_deformation_equation equation perturbation (denominator s)
    firstEquation secondEquation firstCofactor secondCofactor
    equation_regular equation_factorization

/-- All four original factors really are units on either nonzero
triple face. The extra unit is deduced from the square-zero equation. -/
theorem factors_are_units (s : Finset (Fin 4)) (h0 : 0 ∈ s) (h1 : 1 ∈ s)
    (hf : 2 ∈ s ∨ 3 ∈ s) :
    IsUnit (polynomialMap s (originalF1 57)) ∧
      IsUnit (polynomialMap s originalF2) ∧
      IsUnit (polynomialMap s (originalG1 57)) ∧
      IsUnit (polynomialMap s originalG2) := by
  have hg1 : IsUnit (polynomialMap s (originalG1 57)) := polynomialMap_cover_isUnit s 0 h0
  have hg2 : IsUnit (polynomialMap s originalG2) := polynomialMap_cover_isUnit s 1 h1
  rcases hf with h2 | h3
  · have hf1 : IsUnit (polynomialMap s (originalF1 57)) := polynomialMap_cover_isUnit s 2 h2
    have h := complementary_factors_are_units (kernelEquiv s)
      (polynomialMap s (originalF1 57)) (polynomialMap s originalF2)
      (polynomialMap s (originalG1 57)) (polynomialMap s originalG2)
      (perturbationSection s) (actual_factorization s) (hf1.mul hg1)
    exact ⟨hf1, h.1, hg1, hg2⟩
  · have hf2 : IsUnit (polynomialMap s originalF2) := polynomialMap_cover_isUnit s 3 h3
    have he : polynomialMap s originalF2 * polynomialMap s originalG2 +
        polynomialMap s (originalF1 57) * polynomialMap s (originalG1 57) =
          epsilon (kernelEquiv s) (perturbationSection s) := by
      rw [add_comm]
      exact actual_factorization s
    have h := complementary_factors_are_units (kernelEquiv s)
      (polynomialMap s originalF2) (polynomialMap s (originalF1 57))
      (polynomialMap s originalG2) (polynomialMap s (originalG1 57))
      (perturbationSection s) he (hf2.mul hg2)
    exact ⟨h.1, hf2, hg1, hg2⟩

def factorPolynomial : Fin 4 → WeightedPoly :=
  ![originalF1 57, originalF2, originalG1 57, originalG2]

def factors (s : Finset (Fin 4)) (h0 : 0 ∈ s) (h1 : 1 ∈ s)
    (hf : 2 ∈ s ∨ 3 ∈ s) : Fin 4 → (Thick s)ˣ :=
  let h := factors_are_units s h0 h1 hf
  ![h.1.unit, h.2.1.unit, h.2.2.1.unit, h.2.2.2.unit]

theorem factors_value (s : Finset (Fin 4)) (h0 : 0 ∈ s) (h1 : 1 ∈ s)
    (hf : 2 ∈ s ∨ 3 ∈ s) (i : Fin 4) :
    (factors s h0 h1 hf i : Thick s) = polynomialMap s (factorPolynomial i) := by
  fin_cases i
  · exact (factors_are_units s h0 h1 hf).1.unit_spec
  · exact (factors_are_units s h0 h1 hf).2.1.unit_spec
  · exact (factors_are_units s h0 h1 hf).2.2.1.unit_spec
  · exact (factors_are_units s h0 h1 hf).2.2.2.unit_spec

theorem factors_relation (s : Finset (Fin 4)) (h0 : 0 ∈ s) (h1 : 1 ∈ s)
    (hf : 2 ∈ s ∨ 3 ∈ s) :
    (factors s h0 h1 hf 0 : Thick s) * factors s h0 h1 hf 2 +
      (factors s h0 h1 hf 1 : Thick s) * factors s h0 h1 hf 3 =
        epsilon (kernelEquiv s) (perturbationSection s) := by
  simpa only [factors_value, factorPolynomial, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons] using actual_factorization s

theorem reduced_factors_binding (s : Finset (Fin 4)) (h0 : 0 ∈ s) (h1 : 1 ∈ s)
    (hf : 2 ∈ s ∨ 3 ∈ s) (i : Fin 4) :
    closedRingEquiv s (reducedUnit (C := ClosedRing s) (factors s h0 h1 hf i) : ClosedRing s) =
      coverPolyMap 57 1 s (factorPolynomial i) := by
  rw [reducedUnit_val, factors_value]
  change closedRingEquiv s (algebraMap (Thick s) (ClosedRing s)
    (localPolynomialMap equation perturbation (denominator s) (cubicMap (factorPolynomial i)))) = _
  rw [localPolynomialMap_reduction, closedRingEquiv_polynomial]

theorem reduced_factor_inverse_binding (s : Finset (Fin 4)) (h0 : 0 ∈ s) (h1 : 1 ∈ s)
    (hf : 2 ∈ s ∨ 3 ∈ s) (i j : Fin 4) (hj : j ∈ s)
    (hij : factorPolynomial i = coverPolynomial j) :
    closedRingEquiv s (↑((reducedUnit (C := ClosedRing s) (factors s h0 h1 hf i))⁻¹) :
        ClosedRing s) =
      (↑((coverUnit 57 1 s j hj)⁻¹) : CoverLocal 57 1 s) := by
  have hu : Units.map (closedRingEquiv s).toRingHom.toMonoidHom
      (reducedUnit (C := ClosedRing s) (factors s h0 h1 hf i)) = coverUnit 57 1 s j hj := by
    apply Units.ext
    change closedRingEquiv s
      (reducedUnit (C := ClosedRing s) (factors s h0 h1 hf i) : ClosedRing s) = _
    rw [reduced_factors_binding, hij, coverUnit_value]
    fin_cases j <;> rfl
  change (↑((Units.map (closedRingEquiv s).toRingHom.toMonoidHom
    (reducedUnit (C := ClosedRing s) (factors s h0 h1 hf i)))⁻¹) : CoverLocal 57 1 s) = _
  rw [hu]

def sourceDefect (s : Finset (Fin 4)) (h0 : 0 ∈ s) (h1 : 1 ∈ s)
    (hf : 2 ∈ s ∨ 3 ∈ s) : ClosedRing s :=
  cartierUnitDefect (kernelEquiv s) (factors s h0 h1 hf 0) (factors s h0 h1 hf 1)
    (factors s h0 h1 hf 2) (factors s h0 h1 hf 3)
    (perturbationSection s) (factors_relation s h0 h1 hf)

def correction (s : Finset (Fin 4)) (h0 : 0 ∈ s) (h1 : 1 ∈ s)
    (hf : 2 ∈ s ∨ 3 ∈ s) : ClosedRing s :=
  unitCorrection (kernelEquiv s) (splittingOn 1 s h1) (splittingOn_reduction 1 s h1)
      (factors s h0 h1 hf 0) -
    unitCorrection (kernelEquiv s) (splittingOn 0 s h0) (splittingOn_reduction 0 s h0)
      (factors s h0 h1 hf 1) +
    unitCorrection (kernelEquiv s) (splittingOn 0 s h0) (splittingOn_reduction 0 s h0)
      (transition01 (factors s h0 h1 hf 2) (factors s h0 h1 hf 3))

/-- Evaluation of the genuine splitting difference on the genuine
universal dlog of the reduced first-equation transition. -/
def cup (s : Finset (Fin 4)) (h0 : 0 ∈ s) (h1 : 1 ∈ s)
    (hf : 2 ∈ s ∨ 3 ∈ s) : ClosedRing s :=
  (kodairaSpencer s 0 1 h0 h1).liftKaehlerDifferential
    (logDifferential (K := ℂ) (reducedUnit (C := ClosedRing s) (factors s h0 h1 hf 0)))

theorem sourceDefect_eq_correction_add_cup (s : Finset (Fin 4)) (h0 : 0 ∈ s) (h1 : 1 ∈ s)
    (hf : 2 ∈ s ∨ 3 ∈ s) :
    sourceDefect s h0 h1 hf = correction s h0 h1 hf + cup s h0 h1 hf :=
  unitDefect_eq_boundary_add_contraction (kernelEquiv s)
    (splittingOn 0 s h0) (splittingOn 1 s h1)
    (splittingOn_reduction 0 s h0) (splittingOn_reduction 1 s h1)
    (transition01 (factors s h0 h1 hf 2) (factors s h0 h1 hf 3))
    (factors s h0 h1 hf 0) (factors s h0 h1 hf 1)
    (transition_reduced_cocycle (kernelEquiv s) _ _ _ _ _ (factors_relation s h0 h1 hf))

theorem sourceDefect012_binding :
    closedRingEquiv {0,1,2} (sourceDefect {0,1,2} (by simp) (by simp) (by simp)) =
      -boundary012 57 1 derivativeA 0 := by
  unfold sourceDefect
  rw [cartierUnitDefect_first, map_mul, map_mul]
  rw [reduced_factor_inverse_binding _ _ _ _ 2 0 (by simp) rfl,
    reduced_factor_inverse_binding _ _ _ _ 0 2 (by simp) rfl]
  rw [perturbationSection_binding, boundary012_formula]
  simp only [mul_zero, zero_sub, map_neg]
  ring

theorem sourceDefect013_binding :
    closedRingEquiv {0,1,3} (sourceDefect {0,1,3} (by simp) (by simp) (by simp)) =
      -boundary013 57 1 derivativeA 0 := by
  unfold sourceDefect
  rw [cartierUnitDefect_second, map_mul, map_mul, map_neg]
  rw [reduced_factor_inverse_binding _ _ _ _ 3 1 (by simp) rfl,
    reduced_factor_inverse_binding _ _ _ _ 1 3 (by simp) (by
      simp only [factorPolynomial, coverPolynomial, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons])]
  rw [perturbationSection_binding, boundary013_formula]
  simp only [mul_zero, zero_sub, map_neg]
  ring

/-- Source-specific 012 face identity, with constructed original
splittings and the unchanged original Cartier obstruction. -/
theorem atiyah_face012 :
    closedRingEquiv {0,1,2}
      (correction {0,1,2} (by simp) (by simp) (by simp) +
        cup {0,1,2} (by simp) (by simp) (by simp)) =
      -boundary012 57 1 derivativeA 0 := by
  rw [← sourceDefect_eq_correction_add_cup, sourceDefect012_binding]

/-- The complementary source-specific 013 face, retaining the same
sigma_1 - sigma_0 and the original opposite boundary sign. -/
theorem atiyah_face013 :
    closedRingEquiv {0,1,3}
      (correction {0,1,3} (by simp) (by simp) (by simp) +
        cup {0,1,3} (by simp) (by simp) (by simp)) =
      -boundary013 57 1 derivativeA 0 := by
  rw [← sourceDefect_eq_correction_add_cup, sourceDefect013_binding]

end CycleQ2LiteralCartierAtiyahFaces

end

/-!
## Naturality of the actual Cartier correction terms

The original polynomial maps, closed-ring comparison, normalized units,
and their genuine epsilon coefficients all commute with the actual
localization restrictions. These equalities use the same constructed
singleton splittings and the same original epsilon identification.
-/

noncomputable section

namespace CycleQ2LiteralCartierCochainNaturality

open CycleQ2SeedTrace CycleQ2NormalConnecting CycleQ2ConormalJacobian
  CycleQ2GeometricSeedNormalIdeals CycleQ2GeometricCartierNormalLift
  CycleQ2LiteralCartierTransitionBinding CycleQ2GeometricSurfaceFirstOrder
  CycleQ2LiteralCartierSplittings CycleQ2LiteralCartierOverlapSplittings
  CycleQ2LiteralCartierKodairaSpencer CycleQ2LiteralCartierAtiyahFaces
  CycleQ2GeometricSquareZeroSplittings

attribute [local instance] CycleQ2LiteralCartierTransitionBinding.cubicSelfModule
  CycleQ2LiteralCartierTransitionBinding.cubicOppositeModule
  CycleQ2LiteralCartierTransitionBinding.cubicCentralScalar
  CycleQ2LiteralCartierTransitionBinding.cubicSmulCommClass
  CycleQ2GeometricSurfaceFirstOrder.reducedAlgebra
  CycleQ2GeometricKernelLocalization.localReductionAlgebra
  CycleQ2LiteralCartierSplittings.complexReductionTower
  CycleQ2LiteralCartierOverlapSplittings.baseReductionAlgebra

theorem polynomialMap_restrict {s t : Finset (Fin 4)} (hst : s ⊆ t) (p : WeightedPoly) :
    thickRestriction hst (polynomialMap s p) = polynomialMap t p :=
  thickRestriction_base hst (polynomialToThick p)

theorem closedRingEquiv_base (s : Finset (Fin 4)) (x : ClosedBase) :
    closedRingEquiv s (algebraMap ClosedBase (ClosedRing s) x) =
      algebraMap (SurfaceRing 57 1) (CoverLocal 57 1 s) (closedEquiv x) :=
  localizedClosedEquiv_base (denominator s) s (denominator_binding s) x

/-- The original polynomial-preserving ring equivalences form a
commuting square with the two actual closed restriction maps. -/
theorem closedRingEquiv_restrict {s t : Finset (Fin 4)} (hst : s ⊆ t) (x : ClosedRing s) :
    coverRestriction 57 1 hst (closedRingEquiv s x) =
      closedRingEquiv t (closedRestriction hst x) := by
  have h : (coverRestriction 57 1 hst).toRingHom.comp (closedRingEquiv s).toRingHom =
      (closedRingEquiv t).toRingHom.comp (closedRestriction hst).toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (closedDenominator s))
    apply RingHom.ext
    intro z
    change coverRestriction 57 1 hst (closedRingEquiv s _) =
      closedRingEquiv t (closedRestriction hst _)
    rw [closedRingEquiv_base, coverRestriction_base, closedRestriction_base, closedRingEquiv_base]
  exact RingHom.congr_fun h x

def restrictUnit {s t : Finset (Fin 4)} (hst : s ⊆ t) (u : (Thick s)ˣ) : (Thick t)ˣ :=
  Units.map (thickRestriction hst).toMonoidHom u

theorem restrictUnit_value {s t : Finset (Fin 4)} (hst : s ⊆ t) (u : (Thick s)ˣ) :
    (restrictUnit hst u : Thick t) = thickRestriction hst (u : Thick s) := rfl

theorem reducedUnit_restrict {s t : Finset (Fin 4)} (hst : s ⊆ t) (u : (Thick s)ˣ) :
    Units.map (closedRestriction hst).toMonoidHom (reducedUnit (C := ClosedRing s) u) =
      reducedUnit (C := ClosedRing t) (restrictUnit hst u) := by
  apply Units.ext
  exact reductionMap_restriction hst (u : Thick s)

theorem reducedUnit_inverse_restrict {s t : Finset (Fin 4)} (hst : s ⊆ t)
    (u : (Thick s)ˣ) :
    closedRestriction hst (↑((reducedUnit (C := ClosedRing s) u)⁻¹) : ClosedRing s) =
      (↑((reducedUnit (C := ClosedRing t) (restrictUnit hst u))⁻¹) : ClosedRing t) := by
  have h := congrArg (fun v : (ClosedRing t)ˣ => (↑(v⁻¹) : ClosedRing t))
    (reducedUnit_restrict hst u)
  exact h

theorem normalizedUnitValue_restrict {s t : Finset (Fin 4)} (hst : s ⊆ t)
    (i : Fin 4) (hi : i ∈ s) (u : (Thick s)ˣ) :
    thickRestriction hst (normalizedUnitValue (splittingOn i s hi) u) =
      normalizedUnitValue (splittingOn i t (hst hi)) (restrictUnit hst u) := by
  unfold normalizedUnitValue
  rw [map_mul, splittingOn_restrict, reducedUnit_inverse_restrict]
  rfl

/-- A correction coefficient is restricted through the original
faithful epsilon maps; it is not chosen afresh on an overlap. -/
theorem unitCorrection_restrict {s t : Finset (Fin 4)} (hst : s ⊆ t)
    (i : Fin 4) (hi : i ∈ s) (u : (Thick s)ˣ) :
    closedRestriction hst
      (unitCorrection (kernelEquiv s) (splittingOn i s hi) (splittingOn_reduction i s hi) u) =
    unitCorrection (kernelEquiv t) (splittingOn i t (hst hi))
      (splittingOn_reduction i t (hst hi)) (restrictUnit hst u) := by
  apply epsilon_injective (kernelEquiv t)
  rw [← epsilon_restriction, epsilon_unitCorrection, map_sub,
    normalizedUnitValue_restrict, map_one, epsilon_unitCorrection]

/-- The coefficient identity after passage to the original surface
localization rings used by the original Cech complex. -/
theorem comparedCorrection_restrict {s t : Finset (Fin 4)} (hst : s ⊆ t)
    (i : Fin 4) (hi : i ∈ s) (u : (Thick s)ˣ) :
    coverRestriction 57 1 hst (closedRingEquiv s
      (unitCorrection (kernelEquiv s) (splittingOn i s hi) (splittingOn_reduction i s hi) u)) =
    closedRingEquiv t (unitCorrection (kernelEquiv t) (splittingOn i t (hst hi))
      (splittingOn_reduction i t (hst hi)) (restrictUnit hst u)) := by
  rw [closedRingEquiv_restrict, unitCorrection_restrict]

theorem factors_restrict {s t : Finset (Fin 4)} (hst : s ⊆ t)
    (h0 : 0 ∈ s) (h1 : 1 ∈ s) (hf : 2 ∈ s ∨ 3 ∈ s) (i : Fin 4) :
    restrictUnit hst (factors s h0 h1 hf i) =
      factors t (hst h0) (hst h1) (hf.imp (fun h => hst h) (fun h => hst h)) i := by
  apply Units.ext
  rw [restrictUnit_value, factors_value, polynomialMap_restrict, factors_value]

end CycleQ2LiteralCartierCochainNaturality

end

/-!
## The six actual lifted transitions of the original Cartier cone cover

The 01 transition is -g1/g2; the 02 and 03 transitions lift f2;
the 12 and 13 transitions lift f1; the 23 transition is one.
The two complementary units are constructed from F - epsilon B*.
All comparisons are in the original localized deformed rings.
-/

noncomputable section

namespace CycleQ2LiteralCartierLiftedTransitions

open CycleQ2SeedTrace CycleQ2NormalConnecting CycleQ2LiteralCartierTransitionBinding
  CycleQ2GeometricSurfaceFirstOrder CycleQ2LiteralCartierSplittings
  CycleQ2LiteralCartierOverlapSplittings CycleQ2LiteralCartierKodairaSpencer
  CycleQ2LiteralCartierAtiyahFaces CycleQ2LiteralCartierCochainNaturality
  CycleQ2GeometricSquareZeroSplittings CycleQ2GeometricCartierTransitionUnits

attribute [local instance] CycleQ2LiteralCartierTransitionBinding.cubicSelfModule
  CycleQ2LiteralCartierTransitionBinding.cubicOppositeModule
  CycleQ2LiteralCartierTransitionBinding.cubicCentralScalar
  CycleQ2LiteralCartierTransitionBinding.cubicSmulCommClass
  CycleQ2GeometricSurfaceFirstOrder.reducedAlgebra
  CycleQ2GeometricKernelLocalization.localReductionAlgebra
  CycleQ2LiteralCartierSplittings.complexReductionTower
  CycleQ2LiteralCartierOverlapSplittings.baseReductionAlgebra

def coveredUnit (s : Finset (Fin 4)) (i : Fin 4) (hi : i ∈ s) : (Thick s)ˣ :=
  (polynomialMap_cover_isUnit s i hi).unit

theorem coveredUnit_value (s : Finset (Fin 4)) (i : Fin 4) (hi : i ∈ s) :
    (coveredUnit s i hi : Thick s) = polynomialMap s (coverPolynomial i) :=
  IsUnit.unit_spec _

theorem restrictUnit_mul {s t : Finset (Fin 4)} (hst : s ⊆ t) (u v : (Thick s)ˣ) :
    restrictUnit hst (u * v) = restrictUnit hst u * restrictUnit hst v :=
  map_mul _ u v

theorem restrictUnit_inv {s t : Finset (Fin 4)} (hst : s ⊆ t) (u : (Thick s)ˣ) :
    restrictUnit hst u⁻¹ = (restrictUnit hst u)⁻¹ := map_inv _ u

theorem restrictUnit_neg {s t : Finset (Fin 4)} (hst : s ⊆ t) (u : (Thick s)ˣ) :
    restrictUnit hst (-u) = -restrictUnit hst u := by
  apply Units.ext
  change thickRestriction hst (-(u : Thick s)) = -thickRestriction hst (u : Thick s)
  exact map_neg _ _

theorem restrict_covered_to_factor {s t : Finset (Fin 4)} (hst : s ⊆ t)
    (j : Fin 4) (hj : j ∈ s) (h0 : 0 ∈ t) (h1 : 1 ∈ t) (hf : 2 ∈ t ∨ 3 ∈ t)
    (i : Fin 4) (hij : coverPolynomial j = factorPolynomial i) :
    restrictUnit hst (coveredUnit s j hj) = factors t h0 h1 hf i := by
  apply Units.ext
  rw [restrictUnit_value, coveredUnit_value, polynomialMap_restrict, factors_value, hij]

theorem secondEquation_unit_on02 : IsUnit (polynomialMap {0,2} originalF2) := by
  have h := complementary_factors_are_units (kernelEquiv {0,2})
    (polynomialMap {0,2} (originalF1 57)) (polynomialMap {0,2} originalF2)
    (polynomialMap {0,2} (originalG1 57)) (polynomialMap {0,2} originalG2)
    (perturbationSection {0,2}) (actual_factorization {0,2})
    ((polynomialMap_cover_isUnit {0,2} 2 (by simp)).mul
      (polynomialMap_cover_isUnit {0,2} 0 (by simp)))
  exact h.1

theorem firstEquation_unit_on13 : IsUnit (polynomialMap {1,3} (originalF1 57)) := by
  have he : polynomialMap {1,3} originalF2 * polynomialMap {1,3} originalG2 +
      polynomialMap {1,3} (originalF1 57) * polynomialMap {1,3} (originalG1 57) =
        epsilon (kernelEquiv {1,3}) (perturbationSection {1,3}) := by
    rw [add_comm]
    exact actual_factorization {1,3}
  have h := complementary_factors_are_units (kernelEquiv {1,3})
    (polynomialMap {1,3} originalF2) (polynomialMap {1,3} (originalF1 57))
    (polynomialMap {1,3} originalG2) (polynomialMap {1,3} (originalG1 57))
    (perturbationSection {1,3}) he
    ((polynomialMap_cover_isUnit {1,3} 3 (by simp)).mul
      (polynomialMap_cover_isUnit {1,3} 1 (by simp)))
  exact h.1

def lifted01 : (Thick {0,1})ˣ :=
  transition01 (coveredUnit {0,1} 0 (by simp)) (coveredUnit {0,1} 1 (by simp))

def lifted02 : (Thick {0,2})ˣ := secondEquation_unit_on02.unit

def lifted03 : (Thick {0,3})ˣ := coveredUnit {0,3} 3 (by simp)

def lifted12 : (Thick {1,2})ˣ := coveredUnit {1,2} 2 (by simp)

def lifted13 : (Thick {1,3})ˣ := firstEquation_unit_on13.unit

def lifted23 : (Thick {2,3})ˣ := 1

theorem lifted02_value : (lifted02 : Thick {0,2}) = polynomialMap {0,2} originalF2 :=
  IsUnit.unit_spec _

theorem lifted03_value : (lifted03 : Thick {0,3}) = polynomialMap {0,3} originalF2 :=
  coveredUnit_value {0,3} 3 (by simp)

theorem lifted12_value : (lifted12 : Thick {1,2}) = polynomialMap {1,2} (originalF1 57) :=
  coveredUnit_value {1,2} 2 (by simp)

theorem lifted13_value : (lifted13 : Thick {1,3}) = polynomialMap {1,3} (originalF1 57) :=
  IsUnit.unit_spec _

theorem restrict_lifted01 {s : Finset (Fin 4)} (h01 : {0,1} ⊆ s)
    (hf : 2 ∈ s ∨ 3 ∈ s) :
    restrictUnit h01 lifted01 =
      transition01 (factors s (h01 (by simp)) (h01 (by simp)) hf 2)
        (factors s (h01 (by simp)) (h01 (by simp)) hf 3) := by
  unfold lifted01 transition01
  rw [restrictUnit_mul, restrictUnit_neg, restrictUnit_inv,
    restrict_covered_to_factor h01 0 (by simp) _ _ hf 2 rfl,
    restrict_covered_to_factor h01 1 (by simp) _ _ hf 3 rfl]

theorem restrict_lifted02 {s : Finset (Fin 4)} (h02 : {0,2} ⊆ s)
    (h0 : 0 ∈ s) (h1 : 1 ∈ s) (hf : 2 ∈ s ∨ 3 ∈ s) :
    restrictUnit h02 lifted02 = factors s h0 h1 hf 1 := by
  apply Units.ext
  rw [restrictUnit_value, lifted02_value, polynomialMap_restrict, factors_value]
  rfl

theorem restrict_lifted03 {s : Finset (Fin 4)} (h03 : {0,3} ⊆ s)
    (h0 : 0 ∈ s) (h1 : 1 ∈ s) (hf : 2 ∈ s ∨ 3 ∈ s) :
    restrictUnit h03 lifted03 = factors s h0 h1 hf 1 := by
  apply Units.ext
  rw [restrictUnit_value, lifted03_value, polynomialMap_restrict, factors_value]
  rfl

theorem restrict_lifted12 {s : Finset (Fin 4)} (h12 : {1,2} ⊆ s)
    (h0 : 0 ∈ s) (h1 : 1 ∈ s) (hf : 2 ∈ s ∨ 3 ∈ s) :
    restrictUnit h12 lifted12 = factors s h0 h1 hf 0 := by
  apply Units.ext
  rw [restrictUnit_value, lifted12_value, polynomialMap_restrict, factors_value]
  rfl

theorem restrict_lifted13 {s : Finset (Fin 4)} (h13 : {1,3} ⊆ s)
    (h0 : 0 ∈ s) (h1 : 1 ∈ s) (hf : 2 ∈ s ∨ 3 ∈ s) :
    restrictUnit h13 lifted13 = factors s h0 h1 hf 0 := by
  apply Units.ext
  rw [restrictUnit_value, lifted13_value, polynomialMap_restrict, factors_value]
  rfl

theorem second_transition_consistent {s : Finset (Fin 4)}
    (h02 : {0,2} ⊆ s) (h03 : {0,3} ⊆ s) :
    restrictUnit h02 lifted02 = restrictUnit h03 lifted03 := by
  apply Units.ext
  rw [restrictUnit_value, restrictUnit_value, lifted02_value, lifted03_value,
    polynomialMap_restrict, polynomialMap_restrict]

theorem first_transition_consistent {s : Finset (Fin 4)}
    (h12 : {1,2} ⊆ s) (h13 : {1,3} ⊆ s) :
    restrictUnit h12 lifted12 = restrictUnit h13 lifted13 := by
  apply Units.ext
  rw [restrictUnit_value, restrictUnit_value, lifted12_value, lifted13_value,
    polynomialMap_restrict, polynomialMap_restrict]

theorem restrict_lifted23 {s : Finset (Fin 4)} (h23 : {2,3} ⊆ s) :
    restrictUnit h23 lifted23 = 1 := map_one _

/-- The actual reductions of the three restricted pair transitions
satisfy the original multiplicative cocycle on face 012. -/
theorem reduced_cocycle012 :
    reducedUnit (C := ClosedRing {0,1,2})
        (restrictUnit (s := {0,1}) (t := {0,1,2}) (by decide) lifted01) *
      reducedUnit (C := ClosedRing {0,1,2})
        (restrictUnit (s := {1,2}) (t := {0,1,2}) (by decide) lifted12) =
      reducedUnit (C := ClosedRing {0,1,2})
        (restrictUnit (s := {0,2}) (t := {0,1,2}) (by decide) lifted02) := by
  rw [restrict_lifted01 _ (by simp),
    restrict_lifted12 _ (by simp) (by simp) (by simp),
    restrict_lifted02 _ (by simp) (by simp) (by simp)]
  exact transition_reduced_cocycle (kernelEquiv {0,1,2}) _ _ _ _ _
    (factors_relation {0,1,2} (by simp) (by simp) (by simp))

theorem reduced_cocycle013 :
    reducedUnit (C := ClosedRing {0,1,3})
        (restrictUnit (s := {0,1}) (t := {0,1,3}) (by decide) lifted01) *
      reducedUnit (C := ClosedRing {0,1,3})
        (restrictUnit (s := {1,3}) (t := {0,1,3}) (by decide) lifted13) =
      reducedUnit (C := ClosedRing {0,1,3})
        (restrictUnit (s := {0,3}) (t := {0,1,3}) (by decide) lifted03) := by
  rw [restrict_lifted01 _ (by simp),
    restrict_lifted13 _ (by simp) (by simp) (by simp),
    restrict_lifted03 _ (by simp) (by simp) (by simp)]
  exact transition_reduced_cocycle (kernelEquiv {0,1,3}) _ _ _ _ _
    (factors_relation {0,1,3} (by simp) (by simp) (by simp))

theorem reduced_cocycle023 :
    reducedUnit (C := ClosedRing {0,2,3})
        (restrictUnit (s := {0,2}) (t := {0,2,3}) (by decide) lifted02) *
      reducedUnit (C := ClosedRing {0,2,3})
        (restrictUnit (s := {2,3}) (t := {0,2,3}) (by decide) lifted23) =
      reducedUnit (C := ClosedRing {0,2,3})
        (restrictUnit (s := {0,3}) (t := {0,2,3}) (by decide) lifted03) := by
  rw [restrict_lifted23, show reducedUnit (C := ClosedRing {0,2,3})
    (1 : (Thick {0,2,3})ˣ) = 1 from map_one _, mul_one,
    second_transition_consistent _ (by decide)]

theorem reduced_cocycle123 :
    reducedUnit (C := ClosedRing {1,2,3})
        (restrictUnit (s := {1,2}) (t := {1,2,3}) (by decide) lifted12) *
      reducedUnit (C := ClosedRing {1,2,3})
        (restrictUnit (s := {2,3}) (t := {1,2,3}) (by decide) lifted23) =
      reducedUnit (C := ClosedRing {1,2,3})
        (restrictUnit (s := {1,3}) (t := {1,2,3}) (by decide) lifted13) := by
  rw [restrict_lifted23, show reducedUnit (C := ClosedRing {1,2,3})
    (1 : (Thick {1,2,3})ˣ) = 1 from map_one _, mul_one,
    first_transition_consistent _ (by decide)]

end CycleQ2LiteralCartierLiftedTransitions

end

import Proposal.GeometricSeedSectionIdealComparison
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Set.Finite.Lattice
import Proposal.GeometricSeedSectionAffineInjective
import Proposal.GeometricSeedSectionSheafLocal
import Proposal.GeometricSeedSectionSheafCurveBinding
import Proposal.GeometricIntrinsicNormal

/-!
# Identifying the twisted ideal with the ideal sheaf of the seed curve

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-!
## The original regular section parameters meet every principal open

The earlier associated-prime argument chooses one regular vector.  Here
the same actual regularity conditions can be imposed together with any
nonzero polynomial condition on the three section parameters.  This is
the algebraic density statement needed to intersect the regular-section
conditions with a later smooth-section open; no smoothness assertion is
assumed or deduced in this file.

The proof moves along an affine line in one already regular direction.
Each associated-prime obstruction excludes at most one scalar, while a
nonzero polynomial on the line has only finitely many roots.

Prepared for fqlx with OpenAI ChatGPT assistance; see solution.md for
attribution and the unchanged protected exactness obligation.
-/

noncomputable section

namespace CycleQ2RegularSectionDensity

universe u v w

variable {k : Type u} [Field k]

/-- A line in a direction outside a subspace meets it at most once. -/
theorem finite_bad_scalars {V : Type v} [AddCommGroup V] [Module k V]
    (W : Submodule k V) (v w : V) (hv : v ∉ W) :
    Set.Finite {a : k | w + a • v ∈ W} := by
  apply Set.Subsingleton.finite
  intro a ha b hb
  by_contra hab
  have hmem : (a - b) • v ∈ W := by
    simpa only [sub_smul, add_sub_add_left_eq_sub] using W.sub_mem ha hb
  have hmul := W.smul_mem (a - b)⁻¹ hmem
  rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hab), one_smul] at hmul
  exact hv hmul

/-- Restriction of an actual multivariate polynomial to an affine line. -/
def linePolynomial {σ : Type v} (P : MvPolynomial σ k) (w v : σ → k) :
    Polynomial k :=
  MvPolynomial.eval₂Hom Polynomial.C
    (fun j => Polynomial.C (w j) + Polynomial.C (v j) * Polynomial.X) P

theorem linePolynomial_eval {σ : Type v} (P : MvPolynomial σ k)
    (w v : σ → k) (a : k) :
    (linePolynomial P w v).eval a = MvPolynomial.eval (w + a • v) P := by
  change (Polynomial.evalRingHom a)
      (MvPolynomial.eval₂Hom Polynomial.C
        (fun j => Polynomial.C (w j) + Polynomial.C (v j) * Polynomial.X) P) = _
  rw [MvPolynomial.map_eval₂Hom]
  have hC : (Polynomial.evalRingHom a).comp Polynomial.C = RingHom.id k := by
    ext c
    simp
  rw [hC]
  apply congrArg (fun z : σ → k => MvPolynomial.eval₂Hom (RingHom.id k) z P)
  funext j
  change (Polynomial.C (w j) + Polynomial.C (v j) * Polynomial.X).eval a =
    w j + a * v j
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_C, Polynomial.eval_X, mul_comm (v j) a]

/-- Avoid finitely many subspaces and a prescribed polynomial zero set,
using one direction already outside every subspace. -/
theorem exists_avoiding_polynomial [Infinite k]
    {ι : Type v} [Finite ι] {σ : Type w}
    (bad : ι → Submodule k (σ → k)) (v : σ → k)
    (hv : ∀ i, v ∉ bad i) (P : MvPolynomial σ k) (hP : P ≠ 0) :
    ∃ t : σ → k, MvPolynomial.eval t P ≠ 0 ∧ ∀ i, t ∉ bad i := by
  classical
  obtain ⟨w, hw⟩ : ∃ w : σ → k, MvPolynomial.eval w P ≠ 0 := by
    by_contra! h
    apply hP
    apply MvPolynomial.funext
    intro w
    simpa using h w
  let Q := linePolynomial P w v
  have hQ : Q ≠ 0 := by
    intro h
    apply hw
    calc
      MvPolynomial.eval w P = Q.eval 0 := by
        simpa only [Q, zero_smul, add_zero] using
          (linePolynomial_eval P w v 0).symm
      _ = 0 := by rw [h]; simp
  let forbidden : Set k :=
    (⋃ i, {a : k | w + a • v ∈ bad i}) ∪ {a : k | Q.IsRoot a}
  have hfinite : forbidden.Finite :=
    (Set.finite_iUnion (fun i => finite_bad_scalars (bad i) v w (hv i))).union
      (Polynomial.finite_setOfPred_isRoot hQ)
  obtain ⟨a, ha⟩ := hfinite.exists_notMem
  refine ⟨w + a • v, ?_, ?_⟩
  · intro hz
    apply ha
    right
    change Q.eval a = 0
    rw [show Q = linePolynomial P w v from rfl, linePolynomial_eval]
    exact hz
  · intro i hi
    apply ha
    left
    exact Set.mem_iUnion.mpr ⟨i, hi⟩

open CycleQ2SimultaneousRegularSection

/-- Simultaneous regularity can be required inside every nonempty
principal open of the original three-dimensional coefficient space. -/
theorem exists_nonzero_simultaneous_regular_avoiding_polynomial [Infinite k]
    {ι : Type v} [Finite ι] (R : ι → Type w)
    [∀ i, CommRing (R i)] [∀ i, Algebra k (R i)]
    [∀ i, IsNoetherianRing (R i)] (c : ∀ i, Fin 3 → R i)
    (hunit : ∀ i, ∃ j, IsUnit (c i j))
    (P : MvPolynomial (Fin 3) k) (hP : P ≠ 0) :
    ∃ t : Fin 3 → k, MvPolynomial.eval t P ≠ 0 ∧ t ≠ 0 ∧
      ∀ i, IsSMulRegular (R i) (∑ j, t j • c i j) := by
  classical
  obtain ⟨v, hv, hreg⟩ := exists_nonzero_simultaneous_regular (k := k) R c hunit
  letI : Fintype ι := Fintype.ofFinite ι
  letI : ∀ i, Fintype (associatedPrimes (R i) (R i)) :=
    fun i => (associatedPrimes.finite (R i) (R i)).fintype
  let Index := Σ i : ι, associatedPrimes (R i) (R i)
  let bad : Option Index → Subspace k (Fin 3 → k) := fun a =>
    match a with
    | none => ⊥
    | some a =>
      (a.2.val.restrictScalars k).comap (coefficientCombination (c a.1))
  have hvbad (a : Option Index) : v ∉ bad a := by
    cases a with
    | none => simpa only [bad, Submodule.mem_bot] using hv
    | some a =>
      intro hm
      have hmem : (∑ j, v j • c a.1 j) ∈
          ⋃ p ∈ associatedPrimes (R a.1) (R a.1), (p : Set (R a.1)) :=
        Set.mem_iUnion.mpr ⟨a.2.val,
          Set.mem_iUnion.mpr ⟨a.2.property, hm⟩⟩
      rw [biUnion_associatedPrimes_eq_compl_regular (R a.1) (R a.1)] at hmem
      exact hmem (hreg a.1)
  obtain ⟨t, htP, ht⟩ := exists_avoiding_polynomial bad v hvbad P hP
  refine ⟨t, htP, ?_, ?_⟩
  · simpa only [bad, Submodule.mem_bot] using ht none
  · intro i
    by_contra hregular
    have hmem : (∑ j, t j • c i j) ∈
        ⋃ p ∈ associatedPrimes (R i) (R i), (p : Set (R i)) := by
      rw [biUnion_associatedPrimes_eq_compl_regular (R i) (R i)]
      exact hregular
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hmem
    obtain ⟨hp, hpt⟩ := Set.mem_iUnion.mp hp
    exact ht (some ⟨i, ⟨p, hp⟩⟩) hpt

end CycleQ2RegularSectionDensity

namespace CycleQ2SeedSectionDensity

open CategoryTheory AlgebraicGeometry Matrix
open scoped DualNumber
open CycleQ2SeedSectionIdealComparison CycleQ2SeedSectionInverse
  CycleQ2FirstOrderCurveChartFlat CycleQ2FirstOrderCurvePivotCover
  CycleQ2FirstOrderCurveCharts CycleQ2FirstOrderCurve
  CycleQ2FirstOrderCurveSeedFiber CycleQ2SpecializedProjectiveCurve
  CycleQ2SeedSectionNonempty CycleQ2IncidencePolynomialJacobianBinding

attribute [local instance] CycleQ2FirstOrderTensorReduction.parameterFirstOrderAlgebra
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderModule
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderSMul
  CycleQ2FirstOrderTensorReduction.parameterFirstOrderTower
  CycleQ2FirstOrderTensorReduction.firstOrderTensorCommRing
  CycleQ2FirstOrderChartFlatness.firstOrderTensorModule
  CycleQ2FirstOrderChartFlatness.firstOrderTensorSMul
  CycleQ2RelativeCurveChartFiber.incidenceCurveChartCommRing

/-- The actual 63 regularity conditions meet any nonzero polynomial
condition; no independent section vector is substituted. -/
theorem exists_one_vector_regular_in_principal_open
    (P : MvPolynomial (Fin 3) ℂ) (hP : P ≠ 0) :
    ∃ t : Fin 3 → ℂ, MvPolynomial.eval t P ≠ 0 ∧ t ≠ 0 ∧
      (∀ (i : Fin 4) (p : Pivot),
        IsSMulRegular (SeedRefinement i p) (seedRefinedEquation t i p)) ∧
      (∀ (i : Fin 3) (p : Pivot), IsSMulRegular (LinkageRefinement i p)
        (((refinedFactorData i p).matrix *ᵥ refinedVector t i p) p.1)) := by
  obtain ⟨t, htP, ht, hreg⟩ :=
    CycleQ2RegularSectionDensity.exists_nonzero_simultaneous_regular_avoiding_polynomial
      (k := ℂ) RegularityRing regularityCoefficient regularityCoefficient_hasUnit P hP
  refine ⟨t, htP, ht, ?_, ?_⟩
  · intro i p
    rw [seedRefinedEquation_eq_sum]
    exact hreg (.inl (i, p))
  · intro i p
    have h := hreg (.inr (i, p))
    change IsSMulRegular (LinkageRefinement i p)
      (∑ j, t j • (refinedFactorData i p).matrix p.1 j) at h
    have he : ((refinedFactorData i p).matrix *ᵥ refinedVector t i p) p.1 =
        ∑ j, t j • (refinedFactorData i p).matrix p.1 j := by
      simp only [Matrix.mulVec, dotProduct, refinedVector, Algebra.smul_def]
      apply Finset.sum_congr rfl
      intro j _
      exact mul_comm _ _
    rw [he]
    exact h

/-- CLOSED SOURCE-LEVEL ENDPOINT: the original proper flat nonempty
first-order curve and its original local ideal maps can use one parameter
inside any prescribed nonempty principal open. Smoothness of such an
open, and the global geometric trace, remain separate constructions. -/
theorem exists_nonempty_flat_curve_in_principal_open
    (P : MvPolynomial (Fin 3) ℂ) (hP : P ≠ 0) :
    ∃ t : Fin 3 → ℂ, MvPolynomial.eval t P ≠ 0 ∧ t ≠ 0 ∧
      AlgebraicGeometry.Flat (firstOrderCurveToBase t) ∧
      AlgebraicGeometry.IsProper (firstOrderCurveToBase t) ∧
      Nonempty (specializedCurve
        (seedPoint (57 : ℂ) Complex.I) t ≅ FirstOrderCurveSeedFiber t) ∧
      Nonempty (specializedCurve (seedPoint (57 : ℂ) Complex.I) t) ∧
      Nonempty (FirstOrderCurveSeedFiber t) ∧
      (∀ (i : Fin 4) (p : Pivot),
        IsSMulRegular (SeedRefinement i p) (seedRefinedEquation t i p)) ∧
      ∀ (i : Fin 3) (p : Pivot),
        IsSMulRegular (LinkageRefinement i p)
          (((refinedFactorData i p).matrix *ᵥ refinedVector t i p) p.1) ∧
        ∃ e : (refinedFactorData i p).leftIdeal ≃ₗ[LinkageRefinement i p]
            rowIdeal (refinedFactorData i p) (refinedVector t i p),
          ∀ x, (e x : LinkageRefinement i p) =
            sectionFunctional (refinedFactorData i p) (refinedVector t i p) x := by
  obtain ⟨t, htP, ht, hfirst, hlinkage⟩ :=
    exists_one_vector_regular_in_principal_open P hP
  have hflat (i : Fin 4) :
      Module.Flat (DualNumber ℂ) (CycleQ2FirstOrderChartReduction.FirstOrderCurveChart t i) :=
    curveChart_flat_of_refined t i (fun p => refinedCurveChart_flat t i p (hfirst i p))
  let e := firstOrderCurveSeedFiberIso t
  obtain ⟨x⟩ := seed_specializedCurve_nonempty t
  refine ⟨t, htP, ht, firstOrderCurveToBase_flat_of_affineCharts t hflat,
    firstOrderCurveToBase_proper t, ⟨e⟩, ⟨x⟩, ⟨e.hom x⟩, hfirst, ?_⟩
  intro i p
  exact ⟨hlinkage i p,
    sectionIdealEquiv (refinedFactorData i p) (refinedVector t i p)
      p.1 (hlinkage i p), fun x => rfl⟩

end CycleQ2SeedSectionDensity

end

/-!
## Injectivity of the actual global section evaluation

The actual twisted kernel restricts to the original ideal on every chart.
For the original regular section vector, evaluation of that ideal is
injective on every section module. Sheaf separatedness on the original
three-chart cover therefore proves that the global evaluation is a
monomorphism. No replacement source or supplied global injectivity is
used.

The final endpoint chooses this same vector inside any prescribed
nonempty principal parameter open and retains the original proper flat
nonempty first-order curve and its literal seed-fiber isomorphism.

Prepared for fqlx with OpenAI ChatGPT assistance. See solution.md
for attribution and the separate remaining residue-exactness theorem.
-/

section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace CycleQ2SeedSectionSheafGlobalMono

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open CycleQ2SeedProjectiveImageCocycle CycleQ2SeedSectionSheaf
  CycleQ2SeedSectionSheafSections CycleQ2SeedSectionSheafGlobal
  CycleQ2SeedSectionSheafLocal CycleQ2SeedSectionAffineInjective

/-- On a chart, the actual global map is the original injective
functional composed with the original source projection. -/
theorem globalEvaluation_app_injective_on_patch (t : Fin 3 → ℂ)
    (i : Fin 3) (hreg : ChartRegular t i) (V : Surface.Opens)
    (hi : V ≤ Patch i) : Function.Injective ((globalEvaluation t).app V) := by
  letI : CommRing Γ(patchStructure (Patch i), V) :=
    CycleQ2SeedSectionSheafSections.patchSectionsCommRing (Patch i) V
  intro s r h
  apply chartProjection_app_injective i V hi
  apply patchEvaluation_app_injective t i hreg V
  apply (patchSectionsEquiv (Patch i) V hi).injective
  change evaluatedCoordinate t i V hi s = evaluatedCoordinate t i V hi r
  simpa only [globalEvaluation_on_patch t i V hi] using h

/-- The actual structure-sheaf-valued evaluation is injective on every
open, by the original cover and separatedness of its source sheaf. -/
theorem globalEvaluation_app_injective (t : Fin 3 → ℂ)
    (hreg : ∀ i : Fin 3, ChartRegular t i) (V : Surface.Opens) :
    Function.Injective ((globalEvaluation t).app V) := by
  intro s r h
  let S : TopCat.Sheaf Ab Surface := ⟨twistedIdeal.presheaf, twistedIdeal.isSheaf⟩
  apply S.eq_of_locally_eq' (fun i : Fin 3 => V ⊓ Patch i) V
    (fun _ => homOfLE inf_le_left) (cover_on V) s r
  intro i
  change moduleRes twistedIdeal (show V ⊓ Patch i ≤ V from inf_le_left) s =
    moduleRes twistedIdeal inf_le_left r
  apply globalEvaluation_app_injective_on_patch t i (hreg i)
    (V ⊓ Patch i) inf_le_right
  rw [← moduleRes_app, ← moduleRes_app, h]

/-- A genuine categorical monomorphism into the original structure module. -/
theorem globalEvaluation_mono (t : Fin 3 → ℂ)
    (hreg : ∀ i : Fin 3, ChartRegular t i) : Mono (globalEvaluation t) where
  right_cancellation {M} f g h := by
    apply Scheme.Modules.hom_ext
    intro V
    apply ConcreteCategory.hom_ext
    intro s
    apply globalEvaluation_app_injective t hreg V
    exact congrArg (fun k : M ⟶ structureModule Surface => k.app V s) h

open CycleQ2FirstOrderCurve CycleQ2FirstOrderCurveSeedFiber
  CycleQ2FirstOrderCurveChartFlat CycleQ2SpecializedProjectiveCurve
  CycleQ2IncidencePolynomialJacobianBinding CycleQ2SeedSectionIdealComparison

attribute [local instance] CycleQ2IncidenceFirstOrder.firstOrderAlgebra

/-- CLOSED SOURCE-LEVEL ENDPOINT: the same original vector gives the
proper flat nonempty first-order curve and the genuine global ideal
monomorphism, while avoiding any prescribed polynomial zero set. -/
theorem exists_flat_curve_and_global_monomorphism_in_principal_open
    (P : MvPolynomial (Fin 3) ℂ) (hP : P ≠ 0) :
    ∃ t : Fin 3 → ℂ, MvPolynomial.eval t P ≠ 0 ∧ t ≠ 0 ∧
      AlgebraicGeometry.Flat (firstOrderCurveToBase t) ∧
      AlgebraicGeometry.IsProper (firstOrderCurveToBase t) ∧
      Nonempty (specializedCurve
        (seedPoint (57 : ℂ) Complex.I) t ≅ FirstOrderCurveSeedFiber t) ∧
      Nonempty (specializedCurve (seedPoint (57 : ℂ) Complex.I) t) ∧
      Nonempty (FirstOrderCurveSeedFiber t) ∧
      (∀ (i : Fin 4) (p : Pivot),
        IsSMulRegular (SeedRefinement i p) (seedRefinedEquation t i p)) ∧
      (∀ i : Fin 3, ChartRegular t i) ∧ Mono (globalEvaluation t) := by
  obtain ⟨t, htP, ht, hflat, hproper, hiso, hseed, hfiber, hfirst, hlocal⟩ :=
    CycleQ2SeedSectionDensity.exists_nonempty_flat_curve_in_principal_open P hP
  have hreg : ∀ i : Fin 3, ChartRegular t i := fun i p => (hlocal i p).1
  exact ⟨t, htP, ht, hflat, hproper, hiso, hseed, hfiber, hfirst,
    hreg, globalEvaluation_mono t hreg⟩

end CycleQ2SeedSectionSheafGlobalMono

end

end

/-!
## The original evaluation factors through the actual curve ideal

The chart kernel comparison uses the existing specialized curve and its
original closed immersion. Its three original row sections vanish on that
curve. Restriction gives their vanishing on every chart subopen, and the
actual pushed-forward structure sheaf is separated on the original cover.
Consequently the already constructed global evaluation factors through
the native categorical kernel ideal of this particular curve morphism.

For the same regular vector the factor map is a monomorphism. On each
whole original coordinate chart it is surjective on sections, hence gives
an actual linear equivalence there. Upgrading those chart section
equivalences to a sheaf isomorphism also requires the affine comparison;
it is not inferred from global sections of arbitrary sheaves.
-/

section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace CycleQ2SeedSectionSheafKernel

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open CycleQ2SeedProjectiveImageCocycle CycleQ2SeedSectionSheaf
  CycleQ2SeedSectionSheafEvaluation CycleQ2SeedSectionSheafLocal
  CycleQ2SeedSectionSheafGlobal CycleQ2SeedSectionSheafImage
  CycleQ2SeedSectionSheafCurveBinding CycleQ2SeedSectionAffineInjective
  CycleQ2SeedSectionSheafGlobalMono CycleQ2GeometricIntrinsicNormal

/-- The native kernel ideal of the unchanged specialized curve morphism. -/
def curveIdeal (t : Fin 3 → ℂ) : Surface.Modules :=
  kernelIdealSheaf (curveToSurface t)

/-- The actual structure map of that curve, in the native module category. -/
def curveStructureMap (t : Fin 3 → ℂ) :
    structureModule Surface ⟶
      (show Surface.Modules from imageStructureModule (curveToSurface t)) :=
  schemeStructureMap (curveToSurface t)

theorem sectionRows_restrict (t : Fin 3 → ℂ) (i : Fin 3)
    (V W : Surface.Opens) (hWV : W ≤ V) (hi : V ≤ Patch i) (a : Fin 3) :
    Surface.presheaf.map (homOfLE hWV).op (sectionRows t i V hi a) =
      sectionRows t i W (hWV.trans hi) a :=
  chartSectionMap_restrict i V W hWV hi _

/-- The original row section vanishes under the actual curve structure
map on every original chart subopen. -/
theorem sectionRows_curve_zero (t : Fin 3 → ℂ) (i : Fin 3)
    (V : Surface.Opens) (hi : V ≤ Patch i) (a : Fin 3) :
    (curveStructureMap t).app V (sectionRows t i V hi a) = 0 := by
  have htop : (curveStructureMap t).app (Patch i)
      (sectionRows t i (Patch i) le_rfl a) = 0 := by
    change sectionRows t i (Patch i) le_rfl a ∈
      RingHom.ker ((curveToSurface t).app (Patch i)).hom
    rw [curve_section_kernel]
    exact Ideal.subset_span ⟨a, rfl⟩
  have h := congrArg
    (moduleRes (show Surface.Modules from imageStructureModule (curveToSurface t)) hi) htop
  rw [moduleRes_app, map_zero] at h
  change (curveStructureMap t).app V
    (Surface.presheaf.map (homOfLE hi).op
      (sectionRows t i (Patch i) le_rfl a)) = 0 at h
  rw [sectionRows_restrict] at h
  exact h

theorem evaluation_curve_zero_on_patch (t : Fin 3 → ℂ) (i : Fin 3)
    (V : Surface.Opens) (hi : V ≤ Patch i) (s : Γ(twistedIdeal, V)) :
    (curveStructureMap t).app V ((globalEvaluation t).app V s) = 0 := by
  have himage : globalEvaluationLinear t V s ∈
      Ideal.span (Set.range (sectionRows t i V hi)) := by
    rw [← globalEvaluationLinear_range t i V hi]
    exact ⟨s, rfl⟩
  have hvanish : Ideal.span (Set.range (sectionRows t i V hi)) ≤
      RingHom.ker ((curveToSurface t).app V).hom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨a, rfl⟩
    exact sectionRows_curve_zero t i V hi a
  exact hvanish himage

/-- The vanishing is global because it is checked in the actual
pushed-forward structure sheaf on the unchanged three-chart cover. -/
theorem globalEvaluation_comp_curveStructureMap (t : Fin 3 → ℂ) :
    globalEvaluation t ≫ curveStructureMap t = 0 := by
  apply Scheme.Modules.hom_ext
  intro V
  apply ConcreteCategory.hom_ext
  intro s
  let N : Surface.Modules := imageStructureModule (curveToSurface t)
  let S : TopCat.Sheaf Ab Surface := ⟨N.presheaf, N.isSheaf⟩
  change (curveStructureMap t).app V ((globalEvaluation t).app V s) = 0
  apply S.eq_of_locally_eq' (fun i : Fin 3 => V ⊓ Patch i) V
    (fun _ => homOfLE inf_le_left) (cover_on V)
  intro i
  change moduleRes N (show V ⊓ Patch i ≤ V from inf_le_left)
      ((curveStructureMap t).app V ((globalEvaluation t).app V s)) =
    moduleRes N inf_le_left 0
  rw [map_zero, moduleRes_app, moduleRes_app]
  exact evaluation_curve_zero_on_patch t i (V ⊓ Patch i) inf_le_right _

/-- The canonical factorization through the existing curve's actual kernel. -/
def evaluationToCurveIdeal (t : Fin 3 → ℂ) : twistedIdeal ⟶ curveIdeal t :=
  kernel.lift (curveStructureMap t) (globalEvaluation t)
    (globalEvaluation_comp_curveStructureMap t)

theorem evaluationToCurveIdeal_ι (t : Fin 3 → ℂ) :
    evaluationToCurveIdeal t ≫ kernel.ι (curveStructureMap t) = globalEvaluation t :=
  kernel.lift_ι _ _ _

/-- This factorization has the original functional values in the
original ring of sections; the kernel has not been replaced by an image. -/
theorem evaluationToCurveIdeal_coordinate (t : Fin 3 → ℂ) (V : Surface.Opens)
    (s : Γ(twistedIdeal, V)) :
    (kernelIdealSectionEquiv (curveToSurface t) V
      ((evaluationToCurveIdeal t).app V s) : Γ(Surface, V)) =
      globalEvaluationLinear t V s := by
  rw [kernelIdealSectionEquiv_coe]
  exact congrArg (fun f : twistedIdeal ⟶ structureModule Surface => f.app V s)
    (evaluationToCurveIdeal_ι t)

theorem evaluationToCurveIdeal_app_injective (t : Fin 3 → ℂ)
    (hreg : ∀ i : Fin 3, ChartRegular t i) (V : Surface.Opens) :
    Function.Injective ((evaluationToCurveIdeal t).app V) := by
  intro s r h
  apply globalEvaluation_app_injective t hreg V
  change globalEvaluationLinear t V s = globalEvaluationLinear t V r
  have hc := congrArg
    (fun a => (kernelIdealSectionEquiv (curveToSurface t) V a : Γ(Surface, V))) h
  simpa only [evaluationToCurveIdeal_coordinate] using hc

theorem evaluationToCurveIdeal_mono (t : Fin 3 → ℂ)
    (hreg : ∀ i : Fin 3, ChartRegular t i) : Mono (evaluationToCurveIdeal t) where
  right_cancellation {M} f g h := by
    apply Scheme.Modules.hom_ext
    intro V
    apply ConcreteCategory.hom_ext
    intro s
    apply evaluationToCurveIdeal_app_injective t hreg V
    exact congrArg (fun k : M ⟶ curveIdeal t => k.app V s) h

/-- On each whole original affine patch, every section of the actual
curve ideal has a preimage under the original evaluation. -/
theorem evaluationToCurveIdeal_app_surjective_patch (t : Fin 3 → ℂ) (i : Fin 3) :
    Function.Surjective ((evaluationToCurveIdeal t).app (Patch i)) := by
  intro y
  let a := kernelIdealSectionEquiv (curveToSurface t) (Patch i) y
  have ha : (a : Γ(Surface, Patch i)) ∈
      LinearMap.range (globalEvaluationLinear t (Patch i)) := by
    rw [globalEvaluation_range_eq_curve_kernel]
    exact a.property
  obtain ⟨s, hs⟩ := ha
  refine ⟨s, ?_⟩
  apply (kernelIdealSectionEquiv (curveToSurface t) (Patch i)).injective
  apply Subtype.ext
  rw [evaluationToCurveIdeal_coordinate]
  exact hs

theorem evaluationToCurveIdeal_app_bijective_patch (t : Fin 3 → ℂ)
    (hreg : ∀ i : Fin 3, ChartRegular t i) (i : Fin 3) :
    Function.Bijective ((evaluationToCurveIdeal t).app (Patch i)) :=
  ⟨evaluationToCurveIdeal_app_injective t hreg (Patch i),
    evaluationToCurveIdeal_app_surjective_patch t i⟩

/-- A genuine equivalence of the original whole-patch section modules. -/
def curveIdealPatchSectionsEquiv (t : Fin 3 → ℂ)
    (hreg : ∀ i : Fin 3, ChartRegular t i) (i : Fin 3) :
    Γ(twistedIdeal, Patch i) ≃ₗ[Γ(Surface, Patch i)] Γ(curveIdeal t, Patch i) :=
  LinearEquiv.ofBijective (((evaluationToCurveIdeal t).val.app (op (Patch i))).hom)
    (evaluationToCurveIdeal_app_bijective_patch t hreg i)

end CycleQ2SeedSectionSheafKernel

end

end

/-!
## The original twisted ideal is the actual specialized curve ideal

The whole-patch bijections of the canonical kernel factor are upgraded
on the actual affine charts. Both affine module sheaves are recovered by
their native tilde--Gamma counits. For the source this follows from the
proved restriction isomorphism to the original chart ideal. For the
target it follows from open base change for the actual curve morphism.
The affine ring map is literally its map on the original patch sections.

The original regular vector therefore makes the existing kernel factor
an isomorphism on every chart subopen. Unique source lifts glue on the
original three-chart cover, giving an isomorphism of actual global
structure-module sheaves, with hom equal to the original evaluation
factor. No replacement curve or separately chosen ideal is introduced.
-/

section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace CycleQ2SeedSectionSheafIso

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open CycleQ2SeedProjectiveImageCocycle CycleQ2SeedSectionSheaf
  CycleQ2SeedSectionSheafLocal CycleQ2SeedSectionSheafGlobal
  CycleQ2SeedSectionSheafCurveBinding CycleQ2SeedSectionSheafKernel
  CycleQ2SeedSectionAffineInjective CycleQ2GeometricIntrinsicNormal

/-! ## The exact original affine square -/

theorem patch_isAffineOpen (i : Fin 3) : IsAffineOpen (Patch i) :=
  Proj.isAffineOpen_basicOpen
    (CycleQ2CartierSurfaceGrading.surfaceGrade 57 1)
    (CycleQ2GeometricSurfaceOverlap.coordinateDen 57 1 i.succ)
    (CycleQ2GeometricSurfaceDehomogenizedCharts.coordinate_mem_grade 57 1 i.succ)
    (by decide)

theorem curvePreimage_isAffineOpen (t : Fin 3 → ℂ) (i : Fin 3) :
    IsAffineOpen (curveToSurface t ⁻¹ᵁ Patch i) := by
  rw [curveToSurface_preimage_patch]
  exact CycleQ2SpecializedCurveCoordinateChart.specializedCoordinatePatch_isAffineOpen
    CycleQ2SeedSectionCurveRows.seed t i.succ

/-- The canonical affine chart over the actual original patch section ring. -/
abbrev patchAffineMap (i : Fin 3) : Spec Γ(Surface, Patch i) ⟶ Surface :=
  (patch_isAffineOpen i).fromSpec

/-- The canonical affine chart of the actual curve preimage, not a new
scheme defined from an unrelated row quotient. -/
abbrev curveAffineMap (t : Fin 3 → ℂ) (i : Fin 3) :
    Spec Γ(CycleQ2SpecializedProjectiveCurve.specializedCurve
      CycleQ2SeedSectionCurveRows.seed t, curveToSurface t ⁻¹ᵁ Patch i) ⟶
      CycleQ2SpecializedProjectiveCurve.specializedCurve
        CycleQ2SeedSectionCurveRows.seed t :=
  (curvePreimage_isAffineOpen t i).fromSpec

theorem curveAffineSquare (t : Fin 3 → ℂ) (i : Fin 3) :
    IsPullback (Spec.map ((curveToSurface t).app (Patch i)))
      (curveAffineMap t i) (patchAffineMap i) (curveToSurface t) := by
  apply IsOpenImmersion.isPullback
  · simpa only [Scheme.Hom.appLE_eq_app] using
      (IsAffineOpen.SpecMap_appLE_fromSpec (curveToSurface t)
        (patch_isAffineOpen i) (curvePreimage_isAffineOpen t i) le_rfl).symm
  · rw [IsAffineOpen.opensRange_fromSpec, IsAffineOpen.opensRange_fromSpec]

/-! ## Native affine reconstruction for both endpoints -/

instance chartIdeal_isQuasicoherent (i : Fin 3) :
    (chartIdeal i).IsQuasicoherent := by
  dsimp only [chartIdeal, affineIdeal]
  infer_instance

/-- Restrict the proved original chart identification to its canonical
affine scheme; the right side is still the original tilde ideal. -/
def twistedIdealAffineIso (i : Fin 3) :
    twistedIdeal.restrict (patchAffineMap i) ≅
      (chartIdeal i).restrict (patch_isAffineOpen i).isoSpec.inv :=
  (Scheme.Modules.restrictFunctorComp (patch_isAffineOpen i).isoSpec.inv
    (Patch i).ι).app twistedIdeal ≪≫
      (Scheme.Modules.restrictFunctor (patch_isAffineOpen i).isoSpec.inv).mapIso
        (chartRestrictionIso i)

instance twistedIdealAffine_isQuasicoherent (i : Fin 3) :
    (twistedIdeal.restrict (patchAffineMap i)).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent (Spec Γ(Surface, Patch i)).ringCatSheaf).prop_of_iso
    (twistedIdealAffineIso i).symm inferInstance

instance twistedIdealAffine_fromTildeΓ_isIso (i : Fin 3) :
    IsIso (Scheme.Modules.fromTildeΓ (R := Γ(Surface, Patch i))
      (twistedIdeal.restrict (patchAffineMap i))) :=
  Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (R := Γ(Surface, Patch i))
    (twistedIdeal.restrict (patchAffineMap i))

/-- The native kernel ideal on this affine chart is the kernel of the
literal original curve structure map on the original patch sections. -/
def curveIdealAffineIso (t : Fin 3 → ℂ) (i : Fin 3) :
    (curveIdeal t).restrict (patchAffineMap i) ≅
      (show (Spec Γ(Surface, Patch i)).Modules from
        kernelIdealSheaf (Spec.map ((curveToSurface t).app (Patch i)))) :=
  kernelIdealOpenBaseChangeIso (curveToSurface t) (patchAffineMap i)
    (curveAffineMap t i) (Spec.map ((curveToSurface t).app (Patch i)))
    (curveAffineSquare t i)

instance curveIdealAffine_fromTildeΓ_isIso (t : Fin 3 → ℂ) (i : Fin 3) :
    IsIso (Scheme.Modules.fromTildeΓ (R := Γ(Surface, Patch i))
      ((curveIdeal t).restrict (patchAffineMap i))) :=
  (isIso_fromTildeΓ_iff_isLocalizing (R := Γ(Surface, Patch i)) _).mpr
    (isLocalizing_of_iso
      ((modulesSpecToSheaf (R := Γ(Surface, Patch i))).mapIso (curveIdealAffineIso t i).symm)
      (affineIdeal_isLocalizing ((curveToSurface t).app (Patch i))))

/-- This is the restriction of the already defined canonical factor. -/
def affineEvaluationToCurveIdeal (t : Fin 3 → ℂ) (i : Fin 3) :
    twistedIdeal.restrict (patchAffineMap i) ⟶
      (curveIdeal t).restrict (patchAffineMap i) :=
  (Scheme.Modules.restrictFunctor (patchAffineMap i)).map (evaluationToCurveIdeal t)

theorem affineEvaluationToCurveIdeal_top_bijective (t : Fin 3 → ℂ)
    (hreg : ∀ i : Fin 3, ChartRegular t i) (i : Fin 3) :
    Function.Bijective ((affineEvaluationToCurveIdeal t i).app ⊤) := by
  change Function.Bijective
    ((evaluationToCurveIdeal t).app (patchAffineMap i ''ᵁ ⊤))
  have htop : patchAffineMap i ''ᵁ ⊤ = Patch i := by
    rw [Scheme.Hom.image_top_eq_opensRange, IsAffineOpen.opensRange_fromSpec]
  rw [htop]
  exact evaluationToCurveIdeal_app_bijective_patch t hreg i

/-- The whole-patch section bijection determines an isomorphism because
both exact affine sheaves have proved native reconstruction counits. -/
theorem affineEvaluationToCurveIdeal_isIso (t : Fin 3 → ℂ)
    (hreg : ∀ i : Fin 3, ChartRegular t i) (i : Fin 3) :
    IsIso (affineEvaluationToCurveIdeal t i) := by
  rw [← isIso_iff_of_reflects_iso _ (modulesSpecToSheaf (R := Γ(Surface, Patch i)))]
  apply isLocalizing_of_isIso_app_top
  · apply (ConcreteCategory.isIso_iff_bijective _).mpr
    exact affineEvaluationToCurveIdeal_top_bijective t hreg i
  · exact (isIso_fromTildeΓ_iff_isLocalizing (R := Γ(Surface, Patch i))
      (twistedIdeal.restrict (patchAffineMap i))).mp inferInstance
  · exact (isIso_fromTildeΓ_iff_isLocalizing (R := Γ(Surface, Patch i))
      ((curveIdeal t).restrict (patchAffineMap i))).mp inferInstance

/-! ## Actual chart subopens and global source gluing -/

theorem evaluationToCurveIdeal_app_bijective_on_patch (t : Fin 3 → ℂ)
    (hreg : ∀ i : Fin 3, ChartRegular t i) (i : Fin 3)
    (V : Surface.Opens) (hi : V ≤ Patch i) :
    Function.Bijective ((evaluationToCurveIdeal t).app V) := by
  letI := affineEvaluationToCurveIdeal_isIso t hreg i
  have h := ConcreteCategory.bijective_of_isIso
    ((affineEvaluationToCurveIdeal t i).app (patchAffineMap i ⁻¹ᵁ V))
  change Function.Bijective ((evaluationToCurveIdeal t).app
    (patchAffineMap i ''ᵁ (patchAffineMap i ⁻¹ᵁ V))) at h
  have hV : patchAffineMap i ''ᵁ (patchAffineMap i ⁻¹ᵁ V) = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf,
      IsAffineOpen.opensRange_fromSpec, inf_eq_right.mpr hi]
  exact Eq.mp (congrArg (fun U : Surface.Opens =>
    Function.Bijective ((evaluationToCurveIdeal t).app U)) hV) h

/-- Every actual kernel section lifts globally: its unique lifts on
the original chart intersections agree by the proved injectivity. -/
theorem evaluationToCurveIdeal_app_surjective (t : Fin 3 → ℂ)
    (hreg : ∀ i : Fin 3, ChartRegular t i) (V : Surface.Opens) :
    Function.Surjective ((evaluationToCurveIdeal t).app V) := by
  intro y
  choose s hs using fun i : Fin 3 =>
    (evaluationToCurveIdeal_app_bijective_on_patch t hreg i (V ⊓ Patch i)
      inf_le_right).surjective
        (moduleRes (curveIdeal t) (show V ⊓ Patch i ≤ V from inf_le_left) y)
  have hcompat (i j : Fin 3) :
      moduleRes twistedIdeal
        (show (V ⊓ Patch i) ⊓ (V ⊓ Patch j) ≤ V ⊓ Patch i from inf_le_left) (s i) =
      moduleRes twistedIdeal inf_le_right (s j) := by
    apply evaluationToCurveIdeal_app_injective t hreg _
    rw [← moduleRes_app, ← moduleRes_app, hs i, hs j,
      moduleRes_comp, moduleRes_comp]
  let S : TopCat.Sheaf Ab Surface := ⟨twistedIdeal.presheaf, twistedIdeal.isSheaf⟩
  obtain ⟨x, hx, _⟩ := S.existsUnique_gluing' (fun i : Fin 3 => V ⊓ Patch i) V
    (fun _ => homOfLE inf_le_left) (cover_on V) s hcompat
  refine ⟨x, ?_⟩
  let T : TopCat.Sheaf Ab Surface := ⟨(curveIdeal t).presheaf, (curveIdeal t).isSheaf⟩
  apply T.eq_of_locally_eq' (fun i : Fin 3 => V ⊓ Patch i) V
    (fun _ => homOfLE inf_le_left) (cover_on V)
  intro i
  change moduleRes (curveIdeal t) (show V ⊓ Patch i ≤ V from inf_le_left)
      ((evaluationToCurveIdeal t).app V x) = moduleRes (curveIdeal t) inf_le_left y
  rw [moduleRes_app]
  have hx' : moduleRes twistedIdeal (show V ⊓ Patch i ≤ V from inf_le_left) x = s i :=
    hx i
  rw [hx']
  exact hs i

theorem evaluationToCurveIdeal_isIso (t : Fin 3 → ℂ)
    (hreg : ∀ i : Fin 3, ChartRegular t i) : IsIso (evaluationToCurveIdeal t) :=
  Scheme.Modules.Hom.isIso_iff_isIso_app.mpr fun V =>
    (ConcreteCategory.isIso_iff_bijective _).mpr
      ⟨evaluationToCurveIdeal_app_injective t hreg V,
        evaluationToCurveIdeal_app_surjective t hreg V⟩

/-- CLOSED SOURCE-LEVEL ENDPOINT: the independently defined original
negative-fourth twist is isomorphic to the actual existing curve ideal.
The isomorphism is exactly the original evaluation factored into that
native kernel, for the same original regular parameter vector. -/
def twistedIdealCurveIso (t : Fin 3 → ℂ)
    (hreg : ∀ i : Fin 3, ChartRegular t i) : twistedIdeal ≅ curveIdeal t := by
  letI := evaluationToCurveIdeal_isIso t hreg
  exact asIso (evaluationToCurveIdeal t)

theorem twistedIdealCurveIso_hom (t : Fin 3 → ℂ)
    (hreg : ∀ i : Fin 3, ChartRegular t i) :
    (twistedIdealCurveIso t hreg).hom = evaluationToCurveIdeal t := rfl

theorem twistedIdealCurveIso_hom_ι (t : Fin 3 → ℂ)
    (hreg : ∀ i : Fin 3, ChartRegular t i) :
    (twistedIdealCurveIso t hreg).hom ≫ kernel.ι (curveStructureMap t) =
      globalEvaluation t :=
  evaluationToCurveIdeal_ι t

open CycleQ2FirstOrderCurve CycleQ2FirstOrderCurveSeedFiber
  CycleQ2FirstOrderCurveChartFlat CycleQ2SpecializedProjectiveCurve
  CycleQ2IncidencePolynomialJacobianBinding CycleQ2SeedSectionIdealComparison

attribute [local instance] CycleQ2IncidenceFirstOrder.firstOrderAlgebra

/-- The same original parameter vector simultaneously retains the actual
proper flat nonempty first-order curve, every original regularity witness,
and the genuine global identification with its actual kernel ideal. -/
theorem exists_flat_curve_and_global_ideal_iso_in_principal_open
    (P : MvPolynomial (Fin 3) ℂ) (hP : P ≠ 0) :
    ∃ t : Fin 3 → ℂ, MvPolynomial.eval t P ≠ 0 ∧ t ≠ 0 ∧
      AlgebraicGeometry.Flat (firstOrderCurveToBase t) ∧
      AlgebraicGeometry.IsProper (firstOrderCurveToBase t) ∧
      Nonempty (specializedCurve
        (seedPoint (57 : ℂ) Complex.I) t ≅ FirstOrderCurveSeedFiber t) ∧
      Nonempty (specializedCurve (seedPoint (57 : ℂ) Complex.I) t) ∧
      Nonempty (FirstOrderCurveSeedFiber t) ∧
      (∀ (i : Fin 4) (p : Pivot),
        IsSMulRegular (SeedRefinement i p) (seedRefinedEquation t i p)) ∧
      (∀ i : Fin 3, ChartRegular t i) ∧ Mono (globalEvaluation t) ∧
      Nonempty (twistedIdeal ≅ curveIdeal t) := by
  obtain ⟨t, htP, ht, hflat, hproper, hiso, hseed, hfiber, hfirst, hreg, hmono⟩ :=
    CycleQ2SeedSectionSheafGlobalMono.exists_flat_curve_and_global_monomorphism_in_principal_open
      P hP
  exact ⟨t, htP, ht, hflat, hproper, hiso, hseed, hfiber, hfirst,
    hreg, hmono, ⟨twistedIdealCurveIso t hreg⟩⟩

end CycleQ2SeedSectionSheafIso

end

end

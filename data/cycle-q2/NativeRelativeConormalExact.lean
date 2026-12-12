import Proposal.GenericOrdinaryExteriorPullback
import Proposal.GenericRelativeSectionAlgebra
import Proposal.GeometricHodgeCotangentEulerExact
import Proposal.GeometricHodgeCotangentEulerChart
import Proposal.GeometricHodgeCotangentEulerTransition
import Proposal.GeometricHodgeCotangentLocalization
import Proposal.GeometricWeightedChartSectionAlgebra

/-!
# The relative conormal sequence on principal chart opens

Prepared for `fqlx` with OpenAI ChatGPT and Codex assistance.
-/

set_option autoImplicit false

/-!
## The actual Euler kernel and ordinary relative one-forms over any field

The published Euler sheaf and conormal map already work over any coefficient
ring.  The published section-frame binding was specialized to ℂ.  This file
binds those same actual sheaf sections to Ω[Γ/K] using the structural K action.
The formula is independent of anchor and commutes with genuine restrictions,
so it applies directly to the ordinary native Čech complex.
-/

noncomputable section

namespace CycleQ2NativeRelativeCotangentFrames

open AlgebraicGeometry CategoryTheory Limits Opposite
open scoped KaehlerDifferential
open CycleQ2GeometricHodgeThreefold
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2HodgeThreefoldTwist CycleQ2HodgeTwistRatios
open CycleQ2HodgeCotangentEulerSheaf
open CycleQ2HodgeCotangentEulerChart (radialRow radialRow_apply radialEquiv)
open CycleQ2SeedSectionSheafLimits
open CycleQ2SeedSectionSheafLocal (moduleRes moduleRes_app)
open CycleQ2SmoothRelativeFrames (sectionCoefficients)
open CycleQ2RelativeAffineOverlap (restrict)
open CycleQ2ExactFrameThreeDeRham (onePullback onePullback_d)

variable {K : Type} [Field K] (φ : CoeffRing →+* K)

@[instance_reducible] def sectionsAlgebra (V : (threefold φ).Opens) :
    Algebra K Γ(threefold φ,V) := (sectionCoefficients (toBase φ) V).toAlgebra

attribute [local instance] sectionsAlgebra

abbrev Form (V : (threefold φ).Opens) := Ω[Γ(threefold φ,V)⁄K]

abbrev coordinate (i : Fin 4) (V : (threefold φ).Opens)
    (hi : V ≤ U φ i) (j : Fin 5) :=
  normalized φ i (coord φ j) (coord_mem_grade φ j) V hi

theorem coefficient_add (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i)
    (a b : Γ(ambient φ,V)) (j : Fin 5) :
    coefficient φ i V hi (a + b) j =
      coefficient φ i V hi a j + coefficient φ i V hi b j := by
  unfold CycleQ2HodgeCotangentEulerSheaf.coefficient
  rw [map_add, map_add]

theorem coefficient_smul (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i)
    (c : Γ(threefold φ,V)) (a : Γ(ambient φ,V)) (j : Fin 5) :
    coefficient φ i V hi (c • a) j = c * coefficient φ i V hi a j := by
  unfold CycleQ2HodgeCotangentEulerSheaf.coefficient
  rw [Scheme.Modules.Hom.app_smul, map_smul]
  rfl

theorem coefficient_restrict (i : Fin 4) {V W : (threefold φ).Opens}
    (hi : V ≤ U φ i) (hW : W ≤ V) (a : Γ(ambient φ,V)) (j : Fin 5) :
    coefficient φ i W (hW.trans hi) (moduleRes (ambient φ) hW a) j =
      (threefold φ).presheaf.map (homOfLE hW).op (coefficient φ i V hi a j) := by
  unfold CycleQ2HodgeCotangentEulerSheaf.coefficient
  rw [← moduleRes_app]
  exact CycleQ2HodgeAtlasLine.coordinate_restrict
    (cocycle φ (-(geometricWeight j : ℤ))) i hi hW _

def nativeForm (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i)
    (a : Γ(ambient φ,V)) : Form φ V :=
  ∑ j : Fin 5, coefficient φ i V hi a j •
    KaehlerDifferential.D K Γ(threefold φ,V) (coordinate φ i V hi j)

theorem transition_reverse (i k : Fin 4) (V : (threefold φ).Opens)
    (hi : V ≤ U φ i) (hk : V ≤ U φ k) :
    transition φ i k V hi hk = (transition φ k i V hk hi)⁻¹ :=
  eq_inv_of_mul_eq_one_left
    ((transition_comp φ i k i V hi hk hi).trans (transition_self φ i V hi))

theorem coordinate_change (i k : Fin 4) (V : (threefold φ).Opens)
    (hi : V ≤ U φ i) (hk : V ≤ U φ k) (j : Fin 5) :
    coordinate φ i V hi j =
      ((↑((transition φ k i V hk hi)⁻¹) : Γ(threefold φ,V)) ^ geometricWeight j) *
        coordinate φ k V hk j := by
  have hc := normalized_change φ i k (coord φ j) (coord_mem_grade φ j) V hi hk
  change coordinate φ i V hi j =
    (transition φ i k V hi hk : Γ(threefold φ,V)) ^ geometricWeight j *
      coordinate φ k V hk j at hc
  rw [transition_reverse] at hc
  exact hc

theorem coefficient_change (i k : Fin 4) (V : (threefold φ).Opens)
    (hi : V ≤ U φ i) (hk : V ≤ U φ k) (a : Γ(ambient φ,V)) (j : Fin 5) :
    coefficient φ i V hi a j =
      (transition φ k i V hk hi : Γ(threefold φ,V)) ^ geometricWeight j *
        coefficient φ k V hk a j := by
  have hc := chartFrame_transition φ (-(geometricWeight j : ℤ)) i k V hi hk
    ((pieceMap φ j).app V a)
  change coefficient φ i V hi a j =
    (transition φ i k V hi hk ^ (-(geometricWeight j : ℤ)) : Γ(threefold φ,V)ˣ).val *
      coefficient φ k V hk a j at hc
  rw [transition_reverse] at hc
  simpa only [inv_zpow, zpow_neg, zpow_natCast, inv_pow, inv_inv,
    Units.val_pow_eq_pow_val] using hc

/-- The actual ordinary differential agrees in every weight-one anchor. -/
theorem nativeForm_change (i k : Fin 4) (V : (threefold φ).Opens)
    (hi : V ≤ U φ i) (hk : V ≤ U φ k) (a : Γ(ambient φ,V)) :
    nativeForm φ i V hi a = nativeForm φ k V hk a := by
  have hz : (∑ j : Fin 5, (geometricWeight j : Γ(threefold φ,V)) *
      coefficient φ k V hk a j * coordinate φ k V hk j) = 0 := by
    calc
      _ = ∑ j : Fin 5, (geometricWeight j : Γ(threefold φ,V)) *
          coordinate φ k V hk j * coefficient φ k V hk a j := by
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = 0 := coefficient_radial_zero φ k V hk a
  have he := CycleQ2HodgeCotangentEulerTransition.original_weights
    (KaehlerDifferential.D K Γ(threefold φ,V)) (transition φ k i V hk hi)
    (coordinate φ k V hk) (coefficient φ k V hk a) hz
  unfold nativeForm
  simp_rw [coordinate_change φ i k V hi hk, coefficient_change φ i k V hi hk]
  exact he

theorem nativeForm_add (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i)
    (a b : Γ(ambient φ,V)) :
    nativeForm φ i V hi (a + b) = nativeForm φ i V hi a + nativeForm φ i V hi b := by
  unfold nativeForm
  simp only [coefficient_add, add_smul, Finset.sum_add_distrib]

theorem nativeForm_smul (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i)
    (c : Γ(threefold φ,V)) (a : Γ(ambient φ,V)) :
    nativeForm φ i V hi (c • a) = c • nativeForm φ i V hi a := by
  unfold nativeForm
  simp only [coefficient_smul, mul_smul, Finset.smul_sum]

def nativeLinear (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i) :
    Γ(ambient φ,V) →ₗ[Γ(threefold φ,V)] Form φ V where
  toFun := nativeForm φ i V hi
  map_add' := nativeForm_add φ i V hi
  map_smul' := nativeForm_smul φ i V hi

/-- This is the actual ordinary differential pullback used by the relative
Čech complex, before invoking any sheaf-cohomology comparison. -/
theorem nativeForm_restrict (i : Fin 4) {V W : (threefold φ).Opens}
    (hi : V ≤ U φ i) (hW : W ≤ V) (a : Γ(ambient φ,V)) :
    onePullback (restrict (toBase φ) hW) (nativeForm φ i V hi a) =
      nativeForm φ i W (hW.trans hi) (moduleRes (ambient φ) hW a) := by
  unfold nativeForm
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_smulₛₗ, onePullback_d]
  change (threefold φ).presheaf.map (homOfLE hW).op (coefficient φ i V hi a j) •
      KaehlerDifferential.D K Γ(threefold φ,W)
        ((threefold φ).presheaf.map (homOfLE hW).op (coordinate φ i V hi j)) = _
  rw [← coefficient_restrict]
  exact congrArg (fun z => coefficient φ i W (hW.trans hi)
      (moduleRes (ambient φ) hW a) j • KaehlerDifferential.D K Γ(threefold φ,W) z)
    (normalized_restrict φ i (coord φ j) (coord_mem_grade φ j) hi hW)

abbrev radial (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i)
    (j : Fin 5) : Γ(threefold φ,V) :=
  (geometricWeight j : Γ(threefold φ,V)) * coordinate φ i V hi j

def coefficients (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i) :
    Γ(ambient φ,V) →ₗ[Γ(threefold φ,V)] (Fin 5 → Γ(threefold φ,V)) where
  toFun a := coefficient φ i V hi a
  map_add' a b := funext fun j => coefficient_add φ i V hi a b j
  map_smul' c a := funext fun j => coefficient_smul φ i V hi c a j

/-- Actual Euler-kernel sections are exactly the radial-zero native
coefficient tuples, over the same section ring. -/
def ambientEquiv (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i) :
    Γ(ambient φ,V) ≃ₗ[Γ(threefold φ,V)] (radialRow (radial φ i V hi)).ker := by
  let m := (coefficients φ i V hi).codRestrict (radialRow (radial φ i V hi)).ker (by
    intro a
    rw [LinearMap.mem_ker, radialRow_apply]
    exact coefficient_radial_zero φ i V hi a)
  apply LinearEquiv.ofBijective m
  constructor
  · intro a b hab
    apply (sectionKernelEquiv (eulerMap φ) V).injective
    apply Subtype.ext
    rw [sectionKernelEquiv_val, sectionKernelEquiv_val]
    apply (sectionProductEquiv (pieces φ) V).injective
    funext j
    rw [sectionProductEquiv_apply, sectionProductEquiv_apply]
    apply (chartFrame φ (-(geometricWeight j : ℤ)) i V hi).injective
    exact congrFun (congrArg Subtype.val hab) j
  · intro w
    let t := (sectionProductEquiv (pieces φ) V).symm
      (fun j => (chartFrame φ (-(geometricWeight j : ℤ)) i V hi).symm (w.val j))
    have ht : (eulerMap φ).app V t = 0 := by
      apply (chartFrame φ 0 i V hi).injective
      rw [euler_frame, map_zero]
      simp only [t, sectionProductEquiv_symm_apply, LinearEquiv.apply_symm_apply]
      exact (radialRow_apply _ _).symm.trans w.property
    refine ⟨(sectionKernelEquiv (eulerMap φ) V).symm ⟨t, ht⟩, Subtype.ext ?_⟩
    funext j
    change chartFrame φ (-(geometricWeight j : ℤ)) i V hi ((Pi.π (pieces φ) j).app V
      ((kernel.ι (eulerMap φ)).app V
        ((sectionKernelEquiv (eulerMap φ) V).symm ⟨t, ht⟩))) = w.val j
    rw [sectionKernelEquiv_symm_val]
    simp only [t, sectionProductEquiv_symm_apply, LinearEquiv.apply_symm_apply]

def drop (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i) :
    Γ(ambient φ,V) ≃ₗ[Γ(threefold φ,V)] (Fin 4 → Γ(threefold φ,V)) :=
  (ambientEquiv φ i V hi).trans
    (radialEquiv i.castSucc (radial φ i V hi)
      (CycleQ2HodgeCotangentEulerExact.normalized_radial_self φ i V hi))

theorem drop_apply (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i)
    (a : Γ(ambient φ,V)) (j : Fin 4) :
    drop φ i V hi a j = coefficient φ i V hi a (i.castSucc.succAbove j) := rfl

theorem coefficient_conormal (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i)
    (s : Γ(twist φ (-6),V)) (j : Fin 5) :
    coefficient φ i V hi ((conormalMap φ).app V s) j =
      normalized φ i (CycleQ2HodgeEulerSheaf.partialValue φ j)
        (CycleQ2HodgeEulerSheaf.partial_mem φ j) V hi * chartFrame φ (-6) i V hi s := by
  have hm : conormalMap φ ≫ pieceMap φ j = normalComponent φ j := by
    rw [pieceMap, ← Category.assoc, conormalMap_ι, normalRaw, Pi.lift_comp_π]
  change chartFrame φ _ i V hi ((conormalMap φ ≫ pieceMap φ j).app V s) = _
  rw [hm]
  exact multiply_frame φ (CycleQ2HodgeEulerSheaf.partialValue φ j)
    (CycleQ2HodgeEulerSheaf.partial_mem φ j) _ _ _ i V hi s

end CycleQ2NativeRelativeCotangentFrames
end

/-!
## Actual relative conormal exactness on native principal chart subopens

The map goes from sections of the original Euler-kernel sheaf to ordinary
Ω[Γ/K], the one-form module in the actual native relative Čech complex.
Its kernel is the image of the original O(-6) conormal map.  Localization
on a principal chart subopen is proved for the actual chart-section map;
it is not a hypothesis of the final principal exactness declarations.

Assembly into the full ordered Čech short exact sequence and its long exact
cohomology sequence remains a separate step.
-/

noncomputable section

namespace CycleQ2NativeRelativeConormalExact

open AlgebraicGeometry CategoryTheory Limits Opposite MvPolynomial
open scoped KaehlerDifferential
open CycleQ2GeometricHodgeThreefold
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2HodgeThreefoldTwist CycleQ2HodgeTwistRatios
open CycleQ2HodgeCotangentEulerSheaf (ambient conormalMap)
open CycleQ2HodgeEulerSheaf (sectionMap sectionMap_coordinate sectionMap_gradient
  partialValue partial_mem)
open CycleQ2HodgeEulerChartBinding (chartEquiv)
open CycleQ2NativeRelativeCotangentFrames
open CycleQ2GeometricProjectiveCurve.Twisted (res res_self)

variable {K : Type} [Field K] (φ : CoeffRing →+* K)

attribute [local instance] CycleQ2NativeRelativeCotangentFrames.sectionsAlgebra

/-- The original normalized affine coordinate map, with its actual structural
field compatibility proved from the published constant-section formulas. -/
def affineMap (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i) :
    CycleQ2HodgeEuler.chart φ i →ₐ[K] Γ(threefold φ,V) where
  toRingHom := (sectionMap φ i V hi).comp (chartEquiv φ i).symm.toRingHom
  commutes' c := by
    change sectionMap φ i V hi ((chartEquiv φ i).symm
      (algebraMap K (CycleQ2HodgeEuler.chart φ i) c)) =
        CycleQ2SmoothRelativeFrames.sectionCoefficients (toBase φ) V c
    rw [AlgEquiv.commutes]
    exact (CycleQ2WeightedChartTransition.evaluate_C φ i V hi c).symm.trans
      (CycleQ2WeightedChartTransition.evaluate_C_sec φ i V hi c)

theorem affineMap_original (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i)
    (a : CycleQ2HodgeEuler.chart φ i) :
    affineMap φ i V hi a = sectionMap φ i V hi ((chartEquiv φ i).symm a) := rfl

theorem affineMap_coordinate (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i)
    (j : Fin 5) :
    affineMap φ i V hi (CycleQ2HodgeEuler.coordinate φ i j) = coordinate φ i V hi j := by
  rw [affineMap_original]
  unfold CycleQ2HodgeEuler.coordinate
  rw [← CycleQ2HodgeEulerChartBinding.chartEquiv_ratio, AlgEquiv.symm_apply_apply]
  exact sectionMap_coordinate φ i V hi j

theorem affineMap_partial (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i)
    (j : Fin 5) :
    affineMap φ i V hi (CycleQ2HodgeEuler.conePartial φ i j) =
      normalized φ i (partialValue φ j) (partial_mem φ j) V hi := by
  rw [affineMap_original,
    ← CycleQ2HodgeEulerChartBinding.chartEquiv_gradientRatio, AlgEquiv.symm_apply_apply]
  exact sectionMap_gradient φ i V hi j

theorem drop_conormal (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i)
    (s : Γ(twist φ (-6),V)) (j : Fin 4) :
    drop φ i V hi ((conormalMap φ).app V s) j =
      affineMap φ i V hi
        (CycleQ2HodgeEuler.chartMap φ i (pderiv j (CycleQ2HodgeEuler.F φ i))) *
          chartFrame φ (-6) i V hi s := by
  rw [drop_apply, coefficient_conormal, ← affineMap_partial,
    CycleQ2HodgeEuler.partial_succAbove]

def ordinaryMap (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i) :
    (Fin 4 → Γ(threefold φ,V)) →ₗ[Γ(threefold φ,V)] Form φ V :=
  ∑ j : Fin 4, (LinearMap.proj j).smulRight
    (KaehlerDifferential.D K Γ(threefold φ,V)
      (affineMap φ i V hi (CycleQ2HodgeEuler.chartMap φ i (X j))))

theorem ordinaryMap_apply (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i)
    (v : Fin 4 → Γ(threefold φ,V)) :
    ordinaryMap φ i V hi v = ∑ j : Fin 4, v j •
      KaehlerDifferential.D K Γ(threefold φ,V)
        (affineMap φ i V hi (CycleQ2HodgeEuler.chartMap φ i (X j))) := by
  simp [ordinaryMap]

theorem nativeForm_eq (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i)
    (a : Γ(ambient φ,V)) :
    nativeForm φ i V hi a = ordinaryMap φ i V hi (drop φ i V hi a) := by
  have hp : coordinate φ i V hi i.castSucc = 1 := by
    rw [← affineMap_coordinate]
    simp [CycleQ2HodgeEuler.coordinate]
  unfold nativeForm
  rw [Fin.sum_univ_succAbove _ i.castSucc, hp, Derivation.map_one_eq_zero,
    smul_zero, zero_add, ordinaryMap_apply]
  apply Finset.sum_congr rfl
  intro j hj
  rw [drop_apply, ← affineMap_coordinate, CycleQ2HodgeEuler.coordinate,
    CycleQ2HodgeEuler.dehom_X_succAbove]

@[instance_reducible] def chartAlgebra (i : Fin 4) (V : (threefold φ).Opens)
    (hi : V ≤ U φ i) : Algebra (CycleQ2HodgeEuler.chart φ i) Γ(threefold φ,V) :=
  (affineMap φ i V hi).toRingHom.toAlgebra

theorem chartTower (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i) :
    letI := chartAlgebra φ i V hi
    IsScalarTower K (CycleQ2HodgeEuler.chart φ i) Γ(threefold φ,V) :=
  IsScalarTower.of_algHom (affineMap φ i V hi)

theorem ordinaryMap_exact (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i)
    (S : Submonoid (CycleQ2HodgeEuler.chart φ i))
    (hS : letI := chartAlgebra φ i V hi
      IsLocalization S Γ(threefold φ,V)) (v : Fin 4 → Γ(threefold φ,V)) :
    ordinaryMap φ i V hi v = 0 ↔ ∃ c : Γ(threefold φ,V), ∀ j : Fin 4,
      c * affineMap φ i V hi
        (CycleQ2HodgeEuler.chartMap φ i (pderiv j (CycleQ2HodgeEuler.F φ i))) = v j := by
  letI := chartAlgebra φ i V hi
  letI := chartTower φ i V hi
  letI := hS
  have he := CycleQ2HodgeCotangentLocalization.exact
    (CycleQ2HodgeEuler.F φ i) Γ(threefold φ,V) S v
  change ordinaryMap φ i V hi v = 0 ↔ ∃ c : Γ(threefold φ,V),
    (fun j => c * affineMap φ i V hi
      (CycleQ2HodgeEuler.chartMap φ i (pderiv j (CycleQ2HodgeEuler.F φ i)))) = v at he
  simpa only [funext_iff] using he

theorem ordinaryMap_surjective (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i)
    (S : Submonoid (CycleQ2HodgeEuler.chart φ i))
    (hS : letI := chartAlgebra φ i V hi
      IsLocalization S Γ(threefold φ,V)) : Function.Surjective (ordinaryMap φ i V hi) := by
  letI := chartAlgebra φ i V hi
  letI := chartTower φ i V hi
  letI := hS
  exact CycleQ2HodgeCotangentLocalization.surjective
    (CycleQ2HodgeEuler.F φ i) Γ(threefold φ,V) S

theorem nativeForm_exact (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i)
    (S : Submonoid (CycleQ2HodgeEuler.chart φ i))
    (hS : letI := chartAlgebra φ i V hi
      IsLocalization S Γ(threefold φ,V)) :
    Function.Exact ((conormalMap φ).app V) (nativeForm φ i V hi) := by
  intro a
  rw [nativeForm_eq, ordinaryMap_exact φ i V hi S hS]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨(chartFrame φ (-6) i V hi).symm c, (drop φ i V hi).injective ?_⟩
    funext j
    rw [drop_conormal, LinearEquiv.apply_symm_apply, mul_comm]
    exact hc j
  · rintro ⟨s, rfl⟩
    refine ⟨chartFrame φ (-6) i V hi s, ?_⟩
    intro j
    rw [drop_conormal, mul_comm]

theorem nativeForm_surjective (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i)
    (S : Submonoid (CycleQ2HodgeEuler.chart φ i))
    (hS : letI := chartAlgebra φ i V hi
      IsLocalization S Γ(threefold φ,V)) : Function.Surjective (nativeForm φ i V hi) := by
  intro ω
  obtain ⟨v, hv⟩ := ordinaryMap_surjective φ i V hi S hS ω
  refine ⟨(drop φ i V hi).symm v, ?_⟩
  rw [nativeForm_eq, LinearEquiv.apply_symm_apply, hv]

def functions (i : Fin 4) :
    CycleQ2HodgeEuler.chart φ i ≃+* Γ(threefold φ,coordinateOpen φ i) :=
  (chartEquiv φ i).symm.toRingEquiv.trans
    (Proj.basicOpenIsoAway (grade φ) (coord φ i.castSucc)
      (weightOne_mem_grade φ i) (by decide)).commRingCatIsoToRingEquiv

theorem functions_apply (i : Fin 4) (a : CycleQ2HodgeEuler.chart φ i) :
    functions φ i a = affineMap φ i (coordinateOpen φ i) le_rfl a := by
  rw [affineMap_original]
  change (Proj.awayToSection (grade φ) (coord φ i.castSucc)) _ = res _ le_rfl _
  exact (res_self (threefold φ).sheaf (coordinateOpen φ i)
    ((Proj.awayToSection (grade φ) (coord φ i.castSucc))
      ((chartEquiv φ i).symm a))).symm

theorem chart_isAffine (i : Fin 4) : IsAffineOpen (coordinateOpen φ i) :=
  IsAffine.of_isIso (coordinateChart φ i).hom

abbrev principal (i : Fin 4) (r : Γ(threefold φ,coordinateOpen φ i)) :
    (threefold φ).Opens := (threefold φ).basicOpen r

theorem principal_le (i : Fin 4) (r : Γ(threefold φ,coordinateOpen φ i)) :
    principal φ i r ≤ coordinateOpen φ i := (threefold φ).basicOpen_le r

theorem principal_localization (i : Fin 4) (r : Γ(threefold φ,coordinateOpen φ i)) :
    letI := chartAlgebra φ i (principal φ i r) (principal_le φ i r)
    IsLocalization.Away ((functions φ i).symm r) Γ(threefold φ,principal φ i r) := by
  letI := chartAlgebra φ i (principal φ i r) (principal_le φ i r)
  letI := (chart_isAffine φ i).isLocalization_basicOpen r
  apply IsLocalization.of_ringEquiv_left (functions φ i)
    (M₁ := Submonoid.powers r) (M₂ := Submonoid.powers ((functions φ i).symm r))
  · rw [Submonoid.map_powers, RingEquiv.apply_symm_apply]
  · intro a
    change affineMap φ i (principal φ i r) (principal_le φ i r) a =
      res _ (principal_le φ i r) (functions φ i a)
    rw [functions_apply, affineMap_original, affineMap_original]
    change res (threefold φ).sheaf (principal_le φ i r)
      ((Proj.awayToSection (grade φ) (coord φ i.castSucc)) ((chartEquiv φ i).symm a)) =
      res (threefold φ).sheaf (principal_le φ i r)
        (res (threefold φ).sheaf le_rfl
          ((Proj.awayToSection (grade φ) (coord φ i.castSucc)) ((chartEquiv φ i).symm a)))
    exact congrArg (res (threefold φ).sheaf (principal_le φ i r))
      (res_self (threefold φ).sheaf (coordinateOpen φ i)
        ((Proj.awayToSection (grade φ) (coord φ i.castSucc))
          ((chartEquiv φ i).symm a))).symm

/-- Unconditional exactness on every actual principal subopen of an original
weight-one chart, over the actual base field K. -/
theorem principal_exact (i : Fin 4) (r : Γ(threefold φ,coordinateOpen φ i)) :
    Function.Exact ((conormalMap φ).app (principal φ i r))
      (nativeForm φ i (principal φ i r) (principal_le φ i r)) :=
  nativeForm_exact φ i _ (principal_le φ i r)
    (Submonoid.powers ((functions φ i).symm r)) (principal_localization φ i r)

theorem principal_surjective (i : Fin 4) (r : Γ(threefold φ,coordinateOpen φ i)) :
    Function.Surjective (nativeForm φ i (principal φ i r) (principal_le φ i r)) :=
  nativeForm_surjective φ i _ (principal_le φ i r)
    (Submonoid.powers ((functions φ i).symm r)) (principal_localization φ i r)

private theorem gradient_scalar_injective {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (g : Fin 4 → A) (hg : Ideal.span (Set.range g) = ⊤) :
    Function.Injective (fun c : B => c • (fun j : Fin 4 => f (g j))) := by
  have h1 : (1 : A) ∈ Ideal.span (Set.range g) := by rw [hg]; trivial
  obtain ⟨u, hu⟩ := Ideal.mem_span_range_iff_exists_fun.mp h1
  have hf : (∑ j : Fin 4, f (u j) * f (g j)) = 1 := by
    simpa only [map_sum, map_mul, map_one] using congrArg f hu
  have hc (c : B) : (∑ j : Fin 4, f (u j) * (c * f (g j))) = c := by
    calc
      _ = c * (∑ j : Fin 4, f (u j) * f (g j)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = c := by rw [hf, mul_one]
  intro c d h
  have he := congrArg (fun v : Fin 4 → B => ∑ j : Fin 4, f (u j) * v j) h
  change (∑ j : Fin 4, f (u j) * (c * f (g j))) =
    (∑ j : Fin 4, f (u j) * (d * f (g j))) at he
  rwa [hc, hc] at he

/-- The actual conormal map is injective on every chart subopen whenever
the original four chart derivatives generate the unit ideal. -/
theorem conormal_section_injective (i : Fin 4) (V : (threefold φ).Opens)
    (hi : V ≤ U φ i)
    (hg : Ideal.span (Set.range (fun j : Fin 4 =>
      CycleQ2HodgeEuler.chartMap φ i (pderiv j (CycleQ2HodgeEuler.F φ i)))) = ⊤) :
    Function.Injective ((conormalMap φ).app V) := by
  intro s t hst
  apply (chartFrame φ (-6) i V hi).injective
  apply gradient_scalar_injective (affineMap φ i V hi).toRingHom _ hg
  funext j
  have he := congrFun (congrArg (drop φ i V hi) hst) j
  rw [drop_conormal, drop_conormal] at he
  change chartFrame φ (-6) i V hi s * affineMap φ i V hi _ =
    chartFrame φ (-6) i V hi t * affineMap φ i V hi _
  simpa only [mul_comm] using he

end CycleQ2NativeRelativeConormalExact
end

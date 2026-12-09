import Proposal.GenericOrdinaryExteriorPullback
import Proposal.GenericRelativeSectionAlgebra
import Proposal.GeometricHodgeCotangentEulerExact
import Proposal.GeometricHodgeCotangentEulerChart
import Proposal.GeometricHodgeCotangentEulerTransition

/-!
# The actual Euler kernel and ordinary relative one-forms over any field

SOURCE-ONLY: not yet elaborated or kernel checked.

The published Euler sheaf and conormal map already work over any coefficient
ring.  The published section-frame binding was specialized to ℂ.  This file
binds those same actual sheaf sections to Ω[Γ/K] using the structural K action.
The formula is independent of anchor and commutes with genuine restrictions,
so it applies directly to the ordinary native Čech complex.
-/

set_option autoImplicit false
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

import Proposal.NativeRelativeConormalExact
import Proposal.NativeModuleCech

/-!
# Actual positive Euler and normal section maps over the structural field

SOURCE-ONLY: elaboration and independent kernel replay are pending.

The original positive twists are retained. Their original normal map is
surjective on every anchor subopen whenever the four original affine
partials generate the unit ideal. The radial map is injective there and
lifts to the original kernel of the normal map. The tangent-to-Ω² comparison
and the induced positive cohomology map are separate later constructions.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2NativePositiveNormalExact

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold coordinateOpen)
open CycleQ2GeometricIncidenceProj (geometricWeight)
open CycleQ2HodgeThreefoldTwist (twist chartFrame)
open CycleQ2HodgeTwistRatios (U normalized)
open CycleQ2HodgeEulerSheaf
  (pieces raw normalMap normal_frame radialMap radialComponent radial_normal
    partialValue partial_mem)
open CycleQ2SeedSectionSheafLimits
open CycleQ2NativeRelativeConormalExact (affineMap affineMap_partial)

attribute [local instance] CycleQ2NativeRelativeCotangentFrames.sectionsAlgebra
attribute [local instance] CycleQ2SharedNativeConormalFaces.structuralModule

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)

def coefficient (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i)
    (v : Γ(raw φ,V)) (j : Fin 5) : Γ(threefold φ,V) :=
  chartFrame φ (geometricWeight j) i V hi ((Pi.π (pieces φ) j).app V v)

/-- The five actual positive-twist coefficients in the original anchor frame. -/
def rawEquiv (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i) :
    Γ(raw φ,V) ≃ₗ[Γ(threefold φ,V)] (Fin 5 → Γ(threefold φ,V)) := by
  let f : Γ(raw φ,V) →ₗ[Γ(threefold φ,V)] (Fin 5 → Γ(threefold φ,V)) :=
    { toFun := fun v => coefficient φ i V hi v
      map_add' := by
        intro a b
        funext j
        unfold coefficient
        rw [map_add, map_add]
        rfl
      map_smul' := by
        intro c a
        funext j
        unfold coefficient
        rw [Scheme.Modules.Hom.app_smul, map_smul]
        rfl }
  apply LinearEquiv.ofBijective f
  constructor
  · intro a b hab
    apply (sectionProductEquiv (pieces φ) V).injective
    funext j
    rw [sectionProductEquiv_apply, sectionProductEquiv_apply]
    exact (chartFrame φ (geometricWeight j) i V hi).injective (congrFun hab j)
  · intro v
    refine ⟨(sectionProductEquiv (pieces φ) V).symm
      (fun j => (chartFrame φ (geometricWeight j) i V hi).symm (v j)), ?_⟩
    funext j
    change chartFrame φ (geometricWeight j) i V hi _ = v j
    rw [sectionProductEquiv_symm_apply, LinearEquiv.apply_symm_apply]

theorem rawEquiv_apply (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i)
    (v : Γ(raw φ,V)) (j : Fin 5) : rawEquiv φ i V hi v j = coefficient φ i V hi v j := rfl

def slotLift (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i)
    (v : Fin 4 → Γ(threefold φ,V)) : Γ(raw φ,V) :=
  (rawEquiv φ i V hi).symm (i.castSucc.insertNth (α := fun _ => Γ(threefold φ,V)) 0 v)

theorem slotLift_coefficient (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i)
    (v : Fin 4 → Γ(threefold φ,V)) (j : Fin 5) :
    coefficient φ i V hi (slotLift φ i V hi v) j =
      i.castSucc.insertNth (α := fun _ => Γ(threefold φ,V)) 0 v j :=
  congrFun ((rawEquiv φ i V hi).apply_symm_apply
    (i.castSucc.insertNth (α := fun _ => Γ(threefold φ,V)) 0 v)) j

/-- Removing the original radial anchor leaves precisely the four affine partials. -/
theorem normal_slotLift (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i)
    (v : Fin 4 → Γ(threefold φ,V)) :
    chartFrame φ 6 i V hi ((normalMap φ).app V (slotLift φ i V hi v)) =
      ∑ j : Fin 4, affineMap φ i V hi
        (CycleQ2HodgeEuler.chartMap φ i (pderiv j (CycleQ2HodgeEuler.F φ i))) * v j := by
  rw [normal_frame]
  change (∑ j : Fin 5,
    normalized φ i (partialValue φ j) (partial_mem φ j) V hi *
      coefficient φ i V hi (slotLift φ i V hi v) j) = _
  simp only [slotLift_coefficient]
  rw [Fin.sum_univ_succAbove _ i.castSucc]
  simp only [Fin.insertNth_apply_same, mul_zero, zero_add, Fin.insertNth_apply_succAbove]
  apply Finset.sum_congr rfl
  intro j _
  rw [← affineMap_partial, CycleQ2HodgeEuler.partial_succAbove]

/-- Actual sections of O(6) lift through the original normal map on every
anchor subopen. The sole smoothness condition is the original gradient ideal. -/
theorem normal_section_surjective (i : Fin 4) (V : (threefold φ).Opens)
    (hi : V ≤ U φ i)
    (hg : Ideal.span (Set.range (fun j : Fin 4 =>
      CycleQ2HodgeEuler.chartMap φ i (pderiv j (CycleQ2HodgeEuler.F φ i)))) = ⊤) :
    Function.Surjective ((normalMap φ).app V) := by
  have h1 : (1 : CycleQ2HodgeEuler.chart φ i) ∈ Ideal.span (Set.range (fun j : Fin 4 =>
      CycleQ2HodgeEuler.chartMap φ i (pderiv j (CycleQ2HodgeEuler.F φ i)))) := by
    rw [hg]
    trivial
  obtain ⟨u, hu⟩ := Ideal.mem_span_range_iff_exists_fun.mp h1
  have hsum : (∑ j : Fin 4, affineMap φ i V hi
      (CycleQ2HodgeEuler.chartMap φ i (pderiv j (CycleQ2HodgeEuler.F φ i))) *
        affineMap φ i V hi (u j)) = 1 := by
    calc
      _ = affineMap φ i V hi (∑ j : Fin 4, u j *
          CycleQ2HodgeEuler.chartMap φ i (pderiv j (CycleQ2HodgeEuler.F φ i))) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [map_mul, mul_comm]
      _ = 1 := by rw [hu, map_one]
  intro s
  refine ⟨slotLift φ i V hi
    (fun j => affineMap φ i V hi (u j) * chartFrame φ 6 i V hi s),
    (chartFrame φ 6 i V hi).injective ?_⟩
  rw [normal_slotLift]
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, hsum, one_mul]

private def evaluateHom {M N : (threefold φ).Modules} (V : (threefold φ).Opens)
    (s : Γ(M,V)) : (M ⟶ N) →+ Γ(N,V) where
  toFun f := f.app V s
  map_zero' := rfl
  map_add' _ _ := rfl

theorem radial_frame (i : Fin 4) (V : (threefold φ).Opens) (hi : V ≤ U φ i)
    (s : Γ(twist φ 0,V)) (j : Fin 5) :
    coefficient φ i V hi ((radialMap φ).app V s) j =
      (geometricWeight j : Γ(threefold φ,V)) *
        normalized φ i (CycleQ2GeometricHodgeThreefold.coord φ j)
          (CycleQ2GeometricHodgeThreefold.coord_mem_grade φ j) V hi *
        chartFrame φ 0 i V hi s := by
  change chartFrame φ (geometricWeight j) i V hi
    ((radialMap φ ≫ Pi.π (pieces φ) j).app V s) = _
  rw [radialMap, Pi.lift_comp_π, radialComponent]
  change chartFrame φ (geometricWeight j) i V hi
    (evaluateHom φ V s (geometricWeight j • _)) = _
  rw [map_nsmul, map_nsmul]
  change geometricWeight j • chartFrame φ (geometricWeight j) i V hi
    ((CycleQ2HodgeThreefoldTwist.multiply φ
      (CycleQ2GeometricHodgeThreefold.coord φ j)
      (CycleQ2GeometricHodgeThreefold.coord_mem_grade φ j)
      0 (geometricWeight j) (by omega)).app V s) = _
  rw [CycleQ2HodgeThreefoldTwist.multiply_frame, nsmul_eq_mul]
  exact (mul_assoc _ _ _).symm

theorem radial_section_injective (i : Fin 4) (V : (threefold φ).Opens)
    (hi : V ≤ U φ i) : Function.Injective ((radialMap φ).app V) := by
  intro s t hst
  apply (chartFrame φ 0 i V hi).injective
  have he := congrArg (fun v => coefficient φ i V hi v i.castSucc) hst
  rw [radial_frame, radial_frame,
    CycleQ2HodgeCotangentEulerExact.normalized_radial_self,
    one_mul, one_mul] at he
  exact he

abbrev normalKernel := kernel (normalMap φ)

def radialToKernel : twist φ 0 ⟶ normalKernel φ :=
  kernel.lift (normalMap φ) (radialMap φ) (radial_normal φ)

theorem radialToKernel_inclusion :
    radialToKernel φ ≫ kernel.ι (normalMap φ) = radialMap φ :=
  kernel.lift_ι _ _ _

end CycleQ2NativePositiveNormalExact

#print axioms CycleQ2NativePositiveNormalExact.normal_section_surjective
#print axioms CycleQ2NativePositiveNormalExact.radial_section_injective
#print axioms CycleQ2NativePositiveNormalExact.radialToKernel_inclusion

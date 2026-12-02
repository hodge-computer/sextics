import HodgeComputer.Constructions.CechDeRham.KunnethPushforward
import HodgeComputer.Constructions.CechDeRham.Support

/-!
# A supported correspondence gives a nonzero frame kernel

Use the cup trace to detect the (1,3) Künneth component on the product of
the parameter curve and the threefold. Restrict to the complement of the
correspondence and extract a nonzero vector in the weighted residue frame.
-/

set_option autoImplicit false

noncomputable section

namespace CycleQ2SupportedFrame

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HodgeComputer.CechDeRham
open scoped TensorProduct

/-- Use the same finite affine cover interface on the proper parameter curve and
the proper generic threefold. -/
theorem hasFiniteAffineCover (X : Scheme) [CompactSpace X] : Nonempty (FinAffineCover X) := by
  classical
  let U := X.affineCover.finiteSubcover
  let e := (Fintype.equivFin U.I₀).symm
  refine ⟨⟨_, fun i => (U.f (e i)).opensRange, fun i => ?_, ?_⟩⟩
  · have : IsAffine (U.X (e i)) := by
      change IsAffine (X.affineCover.X _)
      infer_instance
    exact isAffineOpen_opensRange _
  · exact e.iSup_comp.trans U.iSup_opensRange

variable {K : Type} [Field K] {C T : Scheme} [C.IsSeparated] [T.IsSeparated]
    (c : C ⟶ Spec (CommRingCat.of K)) (s : T ⟶ Spec (CommRingCat.of K))
    (U : T.Opens) (hC : Nonempty (FinAffineCover C)) (hT : Nonempty (FinAffineCover T))
    (hU : IsAffineOpen U)

local notation "D" => KProdData.ofPullback c s
local notation "j" => KProdHom.ofRestrictRight D U
local notation "sP" => pullback.fst c s ≫ c
local notation "covU" => Nonempty.intro (FinAffineCover.ofIsAffineOpen hU)
local notation "covP" => Nonempty.intro (KProdData.cover D (Classical.choice hC) (Classical.choice hT))
local notation "covPU" => Nonempty.intro (KProdData.cover (KProdData.restrictRight D U)
    (Classical.choice hC) (FinAffineCover.ofIsAffineOpen hU))
local notation "res" => H_dR_pullback (KProdHom.hY j) covU hT 3

variable {E R : Type} [AddCommGroup E] [Module K E] [AddCommGroup R] [Module K R]
    (realize : E →ₗ[K] R)

/-- Geometric input on the fixed product. A global class supported away
from the open is detected by a cup trace. Only its (1,3) component needs
to lift to the weighted frame. -/
structure DetectedClass where
  supported : H_dR_support (j).hP covP covPU 4
  test : H_dR s hT 3
  trace : H_dR s hT 6 →ₗ[K] K
  detected : kunnethPushforward D hC hT covP 1 6 trace
    (H_dR_cup sP covP 4 3 (H_dR_support_to_H_dR (j).hP covP covPU 4 supported)
      (H_dR_pullback (D).h₂ covP hT 3 test)) ≠ 0
  frame : E →ₗ[K] H_dR s hT 3
  component_mem : HdRTensor.proj c hC s hT 1 3 rfl
    ((H_dR_kunnethEquiv D hC hT covP 4).symm
      (H_dR_support_to_H_dR (j).hP covP covPU 4 supported)) ∈
    LinearMap.range (TensorProduct.map (LinearMap.id : H_dR c hC 1 →ₗ[K] _) frame)
  compareOpen : H_dR (U.ι ≫ s) covU 3 →ₗ[K] R
  realizes : compareOpen ∘ₗ (res ∘ₗ frame) = realize

variable {c s U hC hT hU realize}

/-- The trace detects a nonzero frame tensor. Product naturality and support
give its zero restriction on the (1,3) summand, also when even cohomology
of the threefold has invariants. -/
theorem DetectedClass.ker_ne_bot (G : DetectedClass c s U hC hT hU realize) :
    LinearMap.ker realize ≠ ⊥ := by
  let z := H_dR_support_to_H_dR (j).hP covP covPU 4 G.supported
  let t := (H_dR_kunnethEquiv D hC hT covP 4).symm z
  have hz : H_dR_kunnethMap D hC hT covP 4 t = z :=
    (H_dR_kunnethEquiv D hC hT covP 4).apply_symm_apply z
  have hne := HdRTensor_proj_ne_zero_of_kunnethPushforward_cup_pullback_ne_zero
    D hC hT covP 1 3 3 6 rfl G.trace z G.test G.detected
  obtain ⟨v, hv⟩ := G.component_mem
  have hv_ne : v ≠ 0 := by
    rintro rfl
    exact hne (hv.symm.trans (map_zero _))
  have hnat := H_dR_kunnethMap_natural_apply j hC covU covPU hC hT covP 4 t
  have hoff : H_dR_pullback (j).hP covPU covP 4 z = 0 :=
    H_dR_pullback_support_to_H_dR (j).hP covP covPU 4 G.supported
  rw [hz] at hnat
  let restricted : HdRTensor c hC (U.ι ≫ s) covU 4 := fun p q h =>
    TensorProduct.map (H_dR_pullback (j).hX hC hC (Int.ofNat p))
      (H_dR_pullback (j).hY covU hT (Int.ofNat q)) (t p q h)
  have hzero : restricted = 0 := by
    apply (H_dR_kunnethMap_bijective ((D).restrictRight U) hC covU covPU 4).1
    rw [map_zero]
    exact hnat.symm.trans hoff
  have h13 := congrArg (HdRTensor.proj c hC (U.ι ≫ s) covU 1 3 rfl) hzero
  change TensorProduct.map (H_dR_pullback (Category.id_comp c) hC hC 1) res
    (HdRTensor.proj c hC s hT 1 3 rfl t) = 0 at h13
  change TensorProduct.map LinearMap.id G.frame v = HdRTensor.proj c hC s hT 1 3 rfl t at hv
  rw [H_dR_pullback_id, ← hv, TensorProduct.map_map, LinearMap.id_comp] at h13
  obtain ⟨w, hn, hw⟩ := exists_ker_ne_zero_of_tensor_vanish (res ∘ₗ G.frame) v hv_ne h13
  refine (Submodule.ne_bot_iff _).mpr ⟨w, ?_, hn⟩
  change realize w = 0
  rw [← G.realizes]
  exact (congrArg G.compareOpen hw).trans G.compareOpen.map_zero

#print axioms DetectedClass.ker_ne_bot

end CycleQ2SupportedFrame

end

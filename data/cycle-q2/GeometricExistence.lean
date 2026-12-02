import HodgeComputer.Constructions.CechDeRham.KunnethPushforward
import HodgeComputer.Constructions.CechDeRham.Support
import Proposal.GeometricDeRham
import Proposal.GeometricLeray
import Proposal.GeometricRegularDeRham

/-!
# Geometric support and affine comparison for the residue frame

`CycleQ2SupportedFrame.DetectedClass.ker_ne_bot` uses finite-cover Čech–de Rham
support, the cup trace, and Künneth naturality on the curve times the threefold.
Its affine comparison identifies the restricted frame with the native patch
classes used in the certificate.

The earlier Leray and Betti comparison criteria in
`CycleQ2GeometricExistence` remain available for the fourfold.
-/

set_option autoImplicit false

noncomputable section

namespace CycleQ2GeometricExistence

open CycleQ2AffineExterior

variable {Regular Betti H : Type*}
variable [AddCommGroup Regular] [Module ℂ Regular]
variable [AddCommGroup Betti] [Module ℂ Betti]
variable [AddCommGroup H] [Module ℂ H]

/-- The two distinct maps required in Part IV.6. `Regular` is to be
realized as the algebraic de Rham cohomology of the chosen affine open;
`Betti` as its complex cohomology. This structure records the necessary
data, and does not assert that such geometric data have been constructed. -/
structure AffineComparison (Regular Betti : Type*)
    [AddCommGroup Regular] [Module ℂ Regular]
    [AddCommGroup Betti] [Module ℂ Betti] where
  comparison : Regular →ₗ[ℂ] Betti
  comparison_injective : Function.Injective comparison
  toGeneric : Regular →ₗ[ℂ] CycleQ2GeometricDeRham.complex.homology 4

/-- Vanishing on the chosen affine open gives the exact rational primitive.
The class representing the protected source must be bound to both the
Betti restriction and the actual generic-point residue class. -/
theorem exact_of_affine_comparison
    (C : AffineComparison Regular Betti) (a : Regular)
    (hcomparison : C.comparison a = 0)
    (hsource : C.toGeneric a = CycleQ2GeometricDeRham.residueClass) :
    ∃ η : Form 3, exteriorD3 η =
      CycleQ2AffineExactness.residueSourceForm CycleQ2AffineClearing.affineA := by
  have ha : a = 0 := C.comparison_injective (by
    simpa only [map_zero] using hcomparison)
  apply CycleQ2GeometricDeRham.residueClass_eq_zero_iff.mp
  rw [← hsource, ha, map_zero]

/-- The full source-exactness conclusion of Parts IV.4--6 once the actual
geometric realizations have been supplied. The support conclusion is
derived from the edge splitting and the vanishing next filtration piece;
it is not an assumed zero class of the protected rational form.

There is no closed application of this theorem to the protected variety
yet. Its comparison, invariant submodule, edge map, hyperplane lift,
correspondence and restriction maps must all be constructed geometrically. -/
theorem exact_of_leray_and_affine_comparison
    (edge : H →ₗ[ℂ] ℂ) (hyperplane : H)
    (hedge : edge hyperplane = 1)
    (invariants next : Submodule ℂ H)
    (hhyperplane_invariant : hyperplane ∈ invariants)
    (hnext : next = ⊥)
    (restriction : H →ₗ[ℂ] Betti) (projector : Module.End ℂ H)
    (hgraded : ∀ x ∈ invariants ⊓ LinearMap.ker edge,
      next.mkQ (projector x) = next.mkQ x)
    (hsupport : restriction.comp projector = 0)
    (hhyperplane_support : restriction hyperplane = 0)
    (x : H) (hinvariant : x ∈ invariants)
    (C : AffineComparison Regular Betti) (a : Regular)
    (hcomparison : C.comparison a = restriction x)
    (hsource : C.toGeneric a = CycleQ2GeometricDeRham.residueClass) :
    ∃ η : Form 3, exteriorD3 η =
      CycleQ2AffineExactness.residueSourceForm CycleQ2AffineClearing.affineA := by
  have hzero : restriction x = 0 :=
    CycleQ2GeometricLeray.invariant_class_restriction_eq_zero
      edge hyperplane hedge invariants next hhyperplane_invariant hnext
      restriction projector hgraded hsupport hhyperplane_support hinvariant
  exact exact_of_affine_comparison C a (hcomparison.trans hzero) hsource

/-- The existing algebraic certificate constructor composes with the
geometric assembly, retaining every geometric hypothesis. -/
theorem certificate_of_leray_and_affine_comparison
    (edge : H →ₗ[ℂ] ℂ) (hyperplane : H)
    (hedge : edge hyperplane = 1)
    (invariants next : Submodule ℂ H)
    (hhyperplane_invariant : hyperplane ∈ invariants)
    (hnext : next = ⊥)
    (restriction : H →ₗ[ℂ] Betti) (projector : Module.End ℂ H)
    (hgraded : ∀ x ∈ invariants ⊓ LinearMap.ker edge,
      next.mkQ (projector x) = next.mkQ x)
    (hsupport : restriction.comp projector = 0)
    (hhyperplane_support : restriction hyperplane = 0)
    (x : H) (hinvariant : x ∈ invariants)
    (C : AffineComparison Regular Betti) (a : Regular)
    (hcomparison : C.comparison a = restriction x)
    (hsource : C.toGeneric a = CycleQ2GeometricDeRham.residueClass) :
    HodgeComputer.HasCertificate
      HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A :=
  CycleQ2AffineExactness.protected_certificate_of_exact_residueSourceForm
    (exact_of_leray_and_affine_comparison
      edge hyperplane hedge invariants next hhyperplane_invariant hnext
      restriction projector hgraded hsupport hhyperplane_support x hinvariant
      C a hcomparison hsource)

/-- Specialization to the genuine regular de Rham quotient of a constructed
affine open. The protected regular residue and its map to the original
function-field class are fixed by the preceding construction.

The remaining comparison must be the geometric comparison on this same
open. Its injectivity and the zero comparison class are still hypotheses;
this theorem does not construct them. -/
theorem exact_of_regular_open_comparison
    (s : CycleQ2GeometricRegularDeRham.OpenRing) (hs : s ≠ 0)
    (comparison : CycleQ2GeometricRegularDeRham.TopDeRham s →ₗ[ℂ] Betti)
    (hinjective : Function.Injective comparison)
    (hzero : comparison (CycleQ2GeometricRegularDeRham.residueClass s) = 0) :
    ∃ η : Form 3, exteriorD3 η =
      CycleQ2AffineExactness.residueSourceForm CycleQ2AffineClearing.affineA := by
  have hregular : CycleQ2GeometricRegularDeRham.residueClass s = 0 :=
    hinjective (by simpa only [map_zero] using hzero)
  have hgeneric := congrArg (CycleQ2GeometricRegularDeRham.toGeneric s hs) hregular
  apply (CycleQ2AffineTopCohomology.residueClass_eq_zero_iff
    CycleQ2AffineClearing.affineA).mp
  simpa only [CycleQ2GeometricRegularDeRham.toGeneric_residueClass, map_zero]
    using hgeneric

/-- The Leray/support argument now assembles with a specific regular
residue class on any further nonempty principal open. No arbitrary
regular class, generic-point map, or residue-binding premise is supplied.
The actual geometric comparison, class, correspondence and support
properties still need construction. -/
theorem exact_of_regular_open_leray
    (s : CycleQ2GeometricRegularDeRham.OpenRing) (hs : s ≠ 0)
    (comparison : CycleQ2GeometricRegularDeRham.TopDeRham s →ₗ[ℂ] Betti)
    (hinjective : Function.Injective comparison)
    (edge : H →ₗ[ℂ] ℂ) (hyperplane : H)
    (hedge : edge hyperplane = 1)
    (invariants next : Submodule ℂ H)
    (hhyperplane_invariant : hyperplane ∈ invariants)
    (hnext : next = ⊥)
    (restriction : H →ₗ[ℂ] Betti) (projector : Module.End ℂ H)
    (hgraded : ∀ x ∈ invariants ⊓ LinearMap.ker edge,
      next.mkQ (projector x) = next.mkQ x)
    (hsupport : restriction.comp projector = 0)
    (hhyperplane_support : restriction hyperplane = 0)
    (x : H) (hinvariant : x ∈ invariants)
    (hcomparison : comparison (CycleQ2GeometricRegularDeRham.residueClass s) =
      restriction x) :
    ∃ η : Form 3, exteriorD3 η =
      CycleQ2AffineExactness.residueSourceForm CycleQ2AffineClearing.affineA := by
  apply exact_of_regular_open_comparison s hs comparison hinjective
  rw [hcomparison]
  exact CycleQ2GeometricLeray.invariant_class_restriction_eq_zero
    edge hyperplane hedge invariants next hhyperplane_invariant hnext
    restriction projector hgraded hsupport hhyperplane_support hinvariant

theorem certificate_of_regular_open_comparison
    (s : CycleQ2GeometricRegularDeRham.OpenRing) (hs : s ≠ 0)
    (comparison : CycleQ2GeometricRegularDeRham.TopDeRham s →ₗ[ℂ] Betti)
    (hinjective : Function.Injective comparison)
    (hzero : comparison (CycleQ2GeometricRegularDeRham.residueClass s) = 0) :
    HodgeComputer.HasCertificate
      HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A :=
  CycleQ2AffineExactness.protected_certificate_of_exact_residueSourceForm
    (exact_of_regular_open_comparison s hs comparison hinjective hzero)

end CycleQ2GeometricExistence

end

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

import Proposal.GeometricHodgeCotangentEulerCohomology

/-!
# Additive H-two vanishing of the original negative Euler kernel

SOURCE-ONLY: elaboration and independent kernel replay are pending.

This uses the actual Euler short exact sequence on the original monic
threefold, over its given coefficient ring. The two vanishing inputs are
the published ordinary cohomology vanishing of the actual twists.

The conclusion is additive sheaf cohomology. It does not itself identify
that group with the structural-field-linear column of the shared native
Čech-de Rham bicomplex. It is the ambient vanishing input to injectivity
of the prospective generic conormal H-two connecting map.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2NativeEulerAmbientVanishing

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold vertexCoefficient)
open CycleQ2HodgeThreefoldTwist (twist)
open CycleQ2HodgeCotangentEulerSheaf (ambient pieces raw)
open CycleQ2HodgeCotangentEulerCohomology (Add H addEuler_shortExact rawHEquiv)
open CycleQ2InjectiveCech (AbSheaf freeOpen)

local instance (X : TopCat.{0}) : HasExt.{1} (AbSheaf X) := HasExt.standard _
local instance (Y : Scheme.{0}) :
    HasExt.{1} (Sheaf (TopologicalSpace.Opens.grothendieckTopology Y) AddCommGrpCat.{0}) :=
  HasExt.standard _

variable {R : Type} [CommRing R] [Nontrivial R] (φ : CoeffRing →+* R)
    (h : IsUnit (φ vertexCoefficient))

theorem zeroTwist_hOne : Subsingleton (H φ (twist φ 0) 1) := by
  letI := (CycleQ2HodgeTwistTorusChart.ordinary_vanishing φ h 0).1
  exact (CycleQ2GeometricSheafCohomologyRestriction.terminalCohomologyEquiv _
    (Add φ (twist φ 0)) ⊤ isTerminalTop 1).injective.subsingleton

theorem piece_hTwo (j : Fin 5) : Subsingleton (H φ (pieces φ j) 2) := by
  letI := (CycleQ2HodgeTwistTorusChart.ordinary_vanishing φ h
    (-(CycleQ2GeometricIncidenceProj.geometricWeight j : ℤ))).2
  exact (CycleQ2GeometricSheafCohomologyRestriction.terminalCohomologyEquiv _
    (Add φ (pieces φ j)) ⊤ isTerminalTop 2).injective.subsingleton

theorem raw_hTwo : Subsingleton (H φ (raw φ) 2) := by
  letI (j : Fin 5) : Subsingleton (H φ (pieces φ j) 2) := piece_hTwo φ h j
  exact (rawHEquiv φ 2).injective.subsingleton

/-- Vanishing of H¹(O) and H² of the actual five negative twists kills
H² of their original Euler kernel. No cohomology comparison is assumed. -/
theorem ambient_hTwo : Subsingleton (H φ (ambient φ) 2) := by
  apply subsingleton_of_forall_eq 0
  intro c
  have hr := raw_hTwo φ h
  have hzero := zeroTwist_hOne φ h
  obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₁
    (freeOpen (⊤ : (threefold φ).Opens)) (addEuler_shortExact φ h) c
    (hr.elim _ _) (n₀ := 1) rfl
  have hb0 : b = 0 := hzero.elim _ _
  rw [hb0, Ext.zero_comp] at hb
  exact hb.symm

end CycleQ2NativeEulerAmbientVanishing

#print axioms CycleQ2NativeEulerAmbientVanishing.ambient_hTwo

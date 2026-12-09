import Proposal.NativeTwistCechVanishing
import Proposal.NativeConormalCechConnecting

/-!
# Injectivity of the actual ordered conormal connecting map

SOURCE-ONLY: elaboration and independent kernel replay are pending.

Explicit Laurent primitives kill H¹(O) and H² of the five negative twists
on their original ordered Čech rows. Actual Euler section lifts and the
actual sheaf kernel then give a primitive for every ambient-row two-cocycle.
The exact conormal connecting map is therefore injective. No Ext comparison
or vanishing of a replacement cohomology group is an input.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2NativeEulerCechVanishing

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (threefold coordinateOpen vertexCoefficient)
open CycleQ2HodgeThreefoldTwist (twist)
open CycleQ2HodgeCotangentEulerSheaf (ambient raw pieces eulerMap)
open CycleQ2SeedSectionSheafLimits
open CycleQ2NativeConormalCech

attribute [local instance] CycleQ2SharedNativeConormalFaces.structuralModule

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)

private def inclusion (q : ℕ) :
    moduleCochains φ (ambient φ) q →ₗ[K] moduleCochains φ (raw φ) q :=
  moduleHomCochain φ (kernel.ι (eulerMap φ)) q

private def euler (q : ℕ) :
    moduleCochains φ (raw φ) q →ₗ[K] moduleCochains φ (twist φ 0) q :=
  moduleHomCochain φ (eulerMap φ) q

omit [CharZero K] in
theorem inclusion_injective (q : ℕ) : Function.Injective (inclusion φ q) := by
  intro a b hab
  funext α
  apply (sectionKernelEquiv (eulerMap φ) (opensInter (coordinateOpen φ) α)).injective
  apply Subtype.ext
  exact (sectionKernelEquiv_val (eulerMap φ) (opensInter (coordinateOpen φ) α) (a α)).trans
    ((congrFun hab α).trans
      (sectionKernelEquiv_val (eulerMap φ) (opensInter (coordinateOpen φ) α) (b α)).symm)

omit [CharZero K] in
theorem euler_inclusion (q : ℕ) (a : moduleCochains φ (ambient φ) q) :
    euler φ q (inclusion φ q a) = 0 := by
  funext α
  change (kernel.ι (eulerMap φ) ≫ eulerMap φ).app
    (opensInter (coordinateOpen φ) α) (a α) = 0
  rw [kernel.condition]
  rfl

omit [CharZero K] in
theorem euler_surjective (q : ℕ) : Function.Surjective (euler φ q) := by
  intro c
  have hs (α : Fin (q + 1) → Fin 4) :
      ∃ b : Γ(raw φ,opensInter (coordinateOpen φ) α),
        (eulerMap φ).app (opensInter (coordinateOpen φ) α) b = c α :=
    CycleQ2HodgeCotangentEulerExact.euler_section_surjective φ (α 0)
      (opensInter (coordinateOpen φ) α) (opensInter_le (coordinateOpen φ) α 0) (c α)
  choose b hb using hs
  refine ⟨b, ?_⟩
  funext α
  exact hb α

omit [CharZero K] in
theorem inclusion_lift (q : ℕ) (b : moduleCochains φ (raw φ) q)
    (hb : euler φ q b = 0) :
    ∃ a : moduleCochains φ (ambient φ) q, inclusion φ q a = b := by
  let a : moduleCochains φ (ambient φ) q := fun α =>
    (sectionKernelEquiv (eulerMap φ) (opensInter (coordinateOpen φ) α)).symm
      ⟨b α, congrFun hb α⟩
  refine ⟨a, ?_⟩
  funext α
  exact sectionKernelEquiv_symm_val (eulerMap φ)
    (opensInter (coordinateOpen φ) α) ⟨b α, congrFun hb α⟩

variable (h : IsUnit (φ vertexCoefficient))

include h

/-- H² of the original product of negative twists has actual ordered primitives. -/
theorem raw_two_primitive (c : moduleCochains φ (raw φ) 2)
    (hc : moduleDiff φ (raw φ) 2 c = 0) :
    ∃ b : moduleCochains φ (raw φ) 1, moduleDiff φ (raw φ) 1 b = c := by
  let cj (j : Fin 5) := moduleHomCochain φ (Pi.π (pieces φ) j) 2 c
  have hcj (j : Fin 5) : moduleDiff φ (pieces φ j) 2 (cj j) = 0 := by
    change moduleDiff φ (pieces φ j) 2
      (moduleHomCochain φ (Pi.π (pieces φ) j) 2 c) = 0
    rw [moduleHomCochain_comm, hc, map_zero]
  choose b hb using fun j : Fin 5 =>
    CycleQ2NativeTwistCechVanishing.two_primitive φ h
      (-(CycleQ2GeometricIncidenceProj.geometricWeight j : ℤ)) (cj j) (hcj j)
  let B : moduleCochains φ (raw φ) 1 := fun α =>
    (sectionProductEquiv (pieces φ) (opensInter (coordinateOpen φ) α)).symm
      (fun j => b j α)
  have hB (j : Fin 5) : moduleHomCochain φ (Pi.π (pieces φ) j) 1 B = b j := by
    funext α
    exact sectionProductEquiv_symm_apply (pieces φ)
      (opensInter (coordinateOpen φ) α) (fun j => b j α) j
  refine ⟨B, ?_⟩
  funext α
  apply (sectionProductEquiv (pieces φ) (opensInter (coordinateOpen φ) α)).injective
  funext j
  have he := moduleHomCochain_comm φ (Pi.π (pieces φ) j) 1 B
  rw [hB j, hb j] at he
  exact (sectionProductEquiv_apply (pieces φ) (opensInter (coordinateOpen φ) α)
    (moduleDiff φ (raw φ) 1 B α) j).trans
    ((congrFun he.symm α).trans
      (sectionProductEquiv_apply (pieces φ) (opensInter (coordinateOpen φ) α) (c α) j).symm)

/-- The actual Euler kernel has a primitive for every ordered two-cocycle. -/
theorem ambient_two_primitive (c : moduleCochains φ (ambient φ) 2)
    (hc : moduleDiff φ (ambient φ) 2 c = 0) :
    ∃ a : moduleCochains φ (ambient φ) 1, moduleDiff φ (ambient φ) 1 a = c := by
  have hic : moduleDiff φ (raw φ) 2 (inclusion φ 2 c) = 0 := by
    change moduleDiff φ (raw φ) 2 (moduleHomCochain φ (kernel.ι (eulerMap φ)) 2 c) = 0
    rw [moduleHomCochain_comm, hc, map_zero]
  obtain ⟨b, hb⟩ := raw_two_primitive φ h (inclusion φ 2 c) hic
  have hgb : moduleDiff φ (twist φ 0) 1 (euler φ 1 b) = 0 := by
    change moduleDiff φ (twist φ 0) 1 (moduleHomCochain φ (eulerMap φ) 1 b) = 0
    rw [moduleHomCochain_comm, hb]
    exact euler_inclusion φ 2 c
  obtain ⟨v, hv⟩ := CycleQ2NativeTwistCechVanishing.one_primitive φ h 0
    (euler φ 1 b) hgb
  obtain ⟨w, hw⟩ := euler_surjective φ 0 v
  let b' := b - moduleDiff φ (raw φ) 0 w
  have hb' : euler φ 1 b' = 0 := by
    change moduleHomCochain φ (eulerMap φ) 1 (b - moduleDiff φ (raw φ) 0 w) = 0
    rw [map_sub, ← moduleHomCochain_comm]
    change euler φ 1 b - moduleDiff φ (twist φ 0) 0 (euler φ 0 w) = 0
    rw [hw, hv, sub_self]
  have hdb' : moduleDiff φ (raw φ) 1 b' = inclusion φ 2 c := by
    dsimp only [b']
    rw [map_sub, moduleDiff_comp, hb, sub_zero]
  obtain ⟨a, ha⟩ := inclusion_lift φ 1 b' hb'
  refine ⟨a, inclusion_injective φ 2 ?_⟩
  change moduleHomCochain φ (kernel.ι (eulerMap φ)) 2 (moduleDiff φ (ambient φ) 1 a) = _
  rw [← moduleHomCochain_comm]
  change moduleDiff φ (raw φ) 1 (inclusion φ 1 a) = inclusion φ 2 c
  rw [ha, hdb']

theorem ambient_hTwo : Subsingleton ((ambientComplex φ).H 2) := by
  apply subsingleton_of_forall_eq 0
  intro x
  induction x using Submodule.Quotient.induction_on with
  | H c =>
    have hc : moduleDiff φ (ambient φ) 2 c.val = 0 := c.property
    change (ambientComplex φ).mkH 2 c.val hc = 0
    obtain ⟨a, ha⟩ := ambient_two_primitive φ h c.val hc
    exact ((ambientComplex φ).mkH_eq_zero_iff 2 c.val hc).mpr
      (((ambientComplex φ).mem_boundaries_succ_iff 1 c.val).mpr ⟨a,ha⟩)

end CycleQ2NativeEulerCechVanishing

namespace CycleQ2SmoothConormalCech

open HodgeComputer.CechDeRham
open CycleQ2GenericSexticGradient (CoeffRing)
open CycleQ2GeometricHodgeThreefold (vertexCoefficient)
open CycleQ2NativeConormalCech

variable {K : Type} [Field K] [CharZero K] (φ : CoeffRing →+* K)
    (hg : ∀ i : Fin 4, Ideal.span (Set.range (fun j : Fin 4 =>
      CycleQ2HodgeEuler.chartMap φ i
        (MvPolynomial.pderiv j (CycleQ2HodgeEuler.F φ i)))) = ⊤)

/-- The actual one-form column embeds by its original conormal connecting map. -/
theorem delta2_injective (h : IsUnit (φ vertexCoefficient)) :
    Function.Injective (delta2 φ hg) := by
  letI := CycleQ2NativeEulerCechVanishing.ambient_hTwo φ h
  exact CycleQ2KComplexShortExactConnecting.connecting_injective
    (conormalChain φ) (toOneChain φ)
    (conormalChain_injective φ hg) (toOneChain_surjective φ hg) (chain_exact φ hg)


end CycleQ2SmoothConormalCech

#print axioms CycleQ2NativeEulerCechVanishing.ambient_two_primitive
#print axioms CycleQ2NativeEulerCechVanishing.ambient_hTwo
#print axioms CycleQ2SmoothConormalCech.delta2_injective
